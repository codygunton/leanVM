module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Glue
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump
public import ProverX64V3Clmul.Execute.SegWalk.Put.Model
import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): the leaves, generic in the cuts

Each copy of `put` has its own cuts and walks; its leaves are these, over any cuts of the kit's
convention (`PutKit.Setup`). A copy states its cuts (`Shape`: the regions, RSP `R`, the aligned
frame words `os`), proves its walks' checks (`edgeOk2`, `callOk2`, the leaves' values) by
`decide +kernel`, and dispatches each walk's leaves to these lemmas:

- after `ensure`: `ens_leaf` (from the leaf that stores `used`);
- the own test: `pg_leaf` (an own cell's page slot), `pgCell_leafA`, `pgCell_leaf` (the slot's
  cell, with or without the cut's aliases), `cell_move` (the cell carried over), `over_leaf`
  (`Segment::over`, any other cell), over any machine `b` with the entry's own ranges (`s0 X` after
  `ensure` in a `put`, the entry's in an `observe`);
- the store's tests: `store_leaf`, `conflict_leaf`, `same_leaf` (`same_leaf0` when the walk
  rewrites nothing);
- the event: `own_leaf`, `room_leaf`, `grow_leaf` (`grow_one<Event>`), `gret_leaf`, `evSlot_leaf`,
  `push_leaf`;
- `spread`: `spread_leaf`; `put` done: `keep_leaf`.

The own test's conditions from the kit's ghosts: `own_evals`.

The values a copy's walks compute from the cell: `trunc_eval`, `idxT_eval`, `pageLtT_eval`,
`offT_eval`; the word's lanes as the code writes them: `LaneSym`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt ult_ofNat)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (load_word state_eval stateReg_eval inLim_range
  lane_eval eq64_eval word_eq_iff same_of_nil at2_nextO mapped_sub noWrap_sub apart_sub inRange_add
  inRange_sub linked_eval limCall climSeg limAb below_eval atLeast_eval inRange_eval u32v)
open ProverX64V3Clmul.Execute.SegWalk.Arith (slot_own slot_over_eq)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

/-! ## The cell's values -/

public section

variable [Kraken.Labels] {env : Env}

/-- `u32` truncation of a value below `2^32`. -/
theorem trunc_eval {e : Sym} {a : Nat} (h : e.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.un .trunc .W32 e).eval env = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  show (((e.eval env).setWidth 32).setWidth 64).toNat = _
  rw [h]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **The page's index** `t >> 16` from `t`'s `u32`. -/
theorem idxT_eval {c : Nat} (h : env.vars 33 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    (Sym.bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)).eval env =
      BitVec.ofNat 64 (c / 65536) := by
  have ht := trunc_eval (e := .var 33) (env := env) h hc
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W32 ((Sym.un .trunc .W32 (.var 33)).eval env)
    (BitVec.ofNat 64 16)).toNat = _
  have h16 : shiftCount .W32 (BitVec.ofNat 64 16) = 16 := rfl
  rw [ht]
  simp only [BinOp.apply, h16, low, ext, Width.bits, BitVec.toNat_setWidth]
  have hu : ∀ x : BitVec 32, (x.ushiftRight 16).toNat = x.toNat / 65536 := fun x ↦ by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hu, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hc,
    toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The page table's bound** `t >> 16 < n`. -/
theorem pageLtT_eval {c n : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (h46 : env.vars 46 = BitVec.ofNat 64 n) (hc : c < 2 ^ 32) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)) (.var 46)).eval
      env = decide (c / 65536 < n) := by
  show CmpOp.apply .ult .W64 ((Sym.bin .shr .W32 _ _).eval env) (env.vars 46) = _
  rw [idxT_eval h33 hc, h46, ult_ofNat (by omega) hn]

/-- **The cell's offset in its page** `32 (c mod 2^16)` from any `e` of value `c`. -/
theorem offE_eval {e : Sym} {c : Nat} (ht : e.eval env = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    (Sym.bin .shl .W32 (.un (.zext .W16) .W32 e) (.lit 5)).eval env =
      BitVec.ofNat 64 (32 * (c % 65536)) := by
  have h5 : shiftCount .W32 (BitVec.ofNat 64 5) = 5 := rfl
  have hm := Nat.mod_lt c (show 0 < 65536 by decide)
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (e.eval env))
    (BitVec.ofNat 64 5)).toNat = _
  rw [ht]
  simp only [BinOp.apply, UnOp.apply, h5, low, ext, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, Nat.shiftLeft_eq]
  rw [toNat_ofNat_lt (show 32 * (c % 65536) < 2 ^ 64 by omega), toNat_ofNat_lt (by omega)]
  omega

/-- **The cell's offset in its page** `32 (t mod 2^16)` from `t`'s `u32`. -/
theorem offT_eval {c : Nat} (h : env.vars 33 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    (Sym.bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var 33))) (.lit 5)).eval env =
      BitVec.ofNat 64 (32 * (c % 65536)) :=
  offE_eval (trunc_eval h hc) hc

/-- **The cell's offset in its page** `32 (t mod 2^16)` from `t` itself (a copy whose `t` is a
`u32` register). -/
theorem offV_eval {c : Nat} (h : env.vars 33 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    (Sym.bin .shl .W32 (.un (.zext .W16) .W32 (.var 33)) (.lit 5)).eval env =
      BitVec.ofNat 64 (32 * (c % 65536)) :=
  offE_eval h hc

end

/-! ## A copy's facts and cuts -/

@[expose] public section

/-- **A copy's facts**: the handler's frame at the piece's entry, the copy's own ghosts, the cell
below `2^28`; the frame ranges `fr` the copy writes lie in the frame; its cuts' aligned frame words
`os` are each `8` past a multiple of `16`. -/
structure LPre [Kraken.Labels] (X : PCtx) (fr : List (Nat × Nat)) (os : List Nat) : Prop
    extends HFrame X.d where
  ex : ExOk X
  tlt : X.t < 2 ^ 28
  frIn : FrIn X fr
  osOk : ∀ o ∈ os, 8 ≤ o ∧ (o - 8) % 16 = 0

/-- **A cut of a copy**: its regions the frame, the segment, then `rest`; RSP `R`; its bounds the
aligned frame words `os`. -/
structure Shape (B : Cut2) (rest : List (Nat × Nat)) (os : List Nat) : Prop where
  rs : B.rs = rs ++ rest
  rsp : B.S.reg .rsp = some (.ptr 0 8)
  bounds : B.bounds = aligned os

/-- **A word's lane as the code writes it**: `l`'s low 8 bytes are `x`, under any ghosts the kit
keeps. -/
def LaneSym [Kraken.Labels] (X : PCtx) (x : UInt64) (l : Sym) : Prop :=
  ∀ env : Env, Gh X env.vars → (l.eval env).toNat % 256 ^ 8 = x.toNat

/-- The word's three lanes (ghosts `30`, `31`, `32`) in the frame from `vo` (region 0 from
`R - 8`). -/
def valAt (vo : Nat) : List Write :=
  [⟨0, vo + 8, 8, .var 30⟩, ⟨0, vo + 16, 8, .var 31⟩, ⟨0, vo + 24, 8, .var 32⟩]

/-- The new ghosts at the page's slot: its address (from the page's index `a37`), the not-own flag
`a34`, the cell's offset in its page `a36`, the page's index. -/
def σPg (a34 a36 a37 : Sym) : List (Nat × Sym) :=
  [(21, mkAdd64 (.var 45) (mkBin .mul .W64 a37 (.lit 8))), (34, a34), (36, a36), (37, a37)]

end

public section

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat}

/-! ## The word's lanes -/

theorem LaneSym.var {j : Nat} {x : UInt64} (h : ∀ g, Gh X g → g j = x.toBitVec) :
    LaneSym X x (.var j) := fun env hg ↦ by
  show (env.vars j).toNat % 2 ^ 64 = x.toBitVec.toNat
  rw [h _ hg]
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

/-- The word's lanes in their ghosts. -/
theorem LaneSym.v0 : LaneSym X X.v.c0.lane (.var 30) := .var fun _ hg ↦ hg.v0
theorem LaneSym.v1 : LaneSym X X.v.c1.lane (.var 31) := .var fun _ hg ↦ hg.v1
theorem LaneSym.v2 : LaneSym X X.v.c2.lane (.var 32) := .var fun _ hg ↦ hg.v2

/-- A zero lane: the code's literal `0`. -/
theorem LaneSym.zero {x : UInt64} (hx : x.toNat = 0) : LaneSym X x (.lit 0) := fun _ _ ↦ by
  rw [hx]; rfl

/-! ## The own test -/

/-- **The own test's conditions** as every copy's walk computes them from the kit's ghosts (`R1`,
`R2` the copy's scratch registers of the second range's `setbe`/`setb`): below the first range,
at or past its end, outside the second range, the page past the page table. -/
theorem own_evals (H : LPre X fr os) {env : Env} (hg : Gh X env.vars) (R1 R2 : Sym) :
    ((SBool.cmp .ult .W32 (u32v 40) (.var 33)).not.and
        (SBool.cmp .eq .W32 (u32v 40) (.var 33)).not).eval env =
      decide (X.t < X.d.s.seg.own.1.1) ∧
    (SBool.cmp .ult .W32 (.var 33) (u32v 41)).not.eval env = decide (X.d.s.seg.own.1.2 ≤ X.t) ∧
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 R1 (.ite ((SBool.cmp .ult .W32 (u32v 42)
      (.var 33)).or (SBool.cmp .eq .W32 (u32v 42) (.var 33))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 R2 (.ite (SBool.cmp .ult .W32 (.var 33) (u32v 43)) (.lit 1) (.lit 0))))
      (.lit 0)).eval env = decide (¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2)) ∧
    (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)) (.var 46)).not.eval
      env = decide (¬ X.t / 65536 < X.d.n) := by
  have hc : X.t < 2 ^ 28 := H.tlt
  obtain ⟨ho0, ho1, ho2, ho3⟩ := own_lt H.toHFrame
  have hn : X.d.n < 2 ^ 64 := by
    have e : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
    exact e ▸ FrameAddress.wordAt_lt H.on.held.full.pages.2
  have h33 : env.vars 33 = BitVec.ofNat 64 X.t := hg.t
  refine ⟨below_eval h33 hg.own0 (by omega) ho0, atLeast_eval h33 hg.own1 (by omega) ho1, ?_, ?_⟩
  · rw [inRange_eval R1 R2 h33 hg.own2 hg.own3 (by omega) ho2 ho3]
    by_cases h1 : X.d.s.seg.own.2.1 ≤ X.t <;> by_cases h2 : X.t < X.d.s.seg.own.2.2 <;>
      simp [h1, h2]
  · show (!(SBool.cmp .ult .W64 _ (.var 46)).eval env) = _
    rw [pageLtT_eval h33 hg.n (by omega) hn]
    by_cases h : X.t / 65536 < X.d.n <;> simp [h]

/-! ## The cuts -/

/-- **A cut's bounds**: the aligned frame words. -/
theorem Shape.bd (H : LPre X fr os) {B : Cut2} {rest : List (Nat × Nat)} (SB : Shape B rest os)
    {g : Nat → BitVec 64} (hg : Gh X g) {d : MachineData} :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2 := fun q hq ↦
  bounds_ok H.align (by rw [(base_rs (k := k) SB.rs).1]; exact hg.base) H.osOk q
    (by rw [SB.bounds] at hq; exact hq)

omit [Host] in
/-- A cut over the frame and the segment alone has no new region. -/
theorem Shape.fresh {B : Cut2} (SB : Shape B [] os) {m0 d : MachineData} {O : BitVec 64 → Prop}
    {g : Nat → BitVec 64} : Fresh2 m0 d O B g 2 :=
  fresh2_none (by rw [SB.rs]; decide)

/-- **RSP at a copy's cut**: `R`. -/
theorem Shape.rsp_at {A : Cut2} {rest : List (Nat × Nat)} (SA : Shape A rest os)
    {P : (Nat → BitVec 64) → MachineData → Prop} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) Hh A P g st)
    (hg : Gh X g) : rspOf st.data = X.d.R :=
  cut_rsp SA.rs SA.rsp hA hg

/-! ## After `ensure` -/

/-- **`ensure(t)` done**: a leaf from `A` (any cut over the frame, the segment and regions `rest`
it only reads, RSP `R`, stepped to the handler's machine) at `B`, the cut after `ensure` (`used`, ghost 47, at `248` of
the segment). The walk wrote `used` and frame ranges
`limF` of the copy's `fr`; its new ghosts keep the kit's (`hg'`), `used` the new one. -/
theorem ens_leaf (H : LPre X fr os) {A B : Cut2} {rest : List (Nat × Nat)} (hArs : A.rs = rs ++ rest)
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) (SB : Shape B [] os)
    (hBa : B.aliases = []) (hBu : (⟨1, 248, 8, .var 47⟩ : Write) ∈ B.words)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {Q : SegHdrs → Prop}
    (hP : P g st.data → PF X fr X.d.s Q g st.data) {S : SState} {σ : List (Nat × Sym)}
    {limF : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 2 S (limF ++ [(1, 248, 256)]) = true)
    (hcov : (A.dirty ++ (limF ++ [(1, 248, 256)])).all (covered σ [] A B) = true)
    (hlimF : ∀ q ∈ limF, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    (hg' : Gh X (gOf σ (A.envAt k g st.data)))
    (h47 : gOf σ (A.envAt k g st.data) 47 = BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)))
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PN X fr) st' := by
  obtain ⟨hg, hdf, hst⟩ := hP hA.p
  have hc : X.t < 2 ^ 28 := H.tlt
  have hreg := regions_eq (k := k) (B := A) (rest := rest) hArs hg (d := st.data)
  have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  have hcv : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ (limF ++ [(1, 248, 256)])) a ∨
      NoH g a → InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a ∨
        NoH (gOf σ (A.envAt k g st.data)) a := fun a ha ↦
    .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov (ha.elim id False.elim))
  have hused : WordAt st'.data.dmem (X.d.sa + 248#64) 8 (max X.d.s.seg.used (X.t + 1)) := by
    have hB := hA.next (B := B) (P' := fun _ _ ↦ True) (H' := NoH) hm hpc hok SB.fresh
      (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg') hcv trivial
    have hx : ((Sym.var 47).eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat =
        max X.d.s.seg.used (X.t + 1) := by
      rw [Sym.eval, show (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).vars 47 =
        gOf σ (A.envAt k g st.data) 47 from rfl, h47]
      exact toNat_ofNat_lt (by omega)
    have := cut_word hB hBu hx (by show _ < 2 ^ (8 * 8); omega)
    rwa [(base_rs (k := k) SB.rs).2, hg'.sa] at this
  -- The walk wrote `used` and the copy's frame ranges.
  have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok)
  have hY : ∀ p, InLim (A.envAt k g st.data) (limF ++ [(1, 248, 256)]) p →
      ((InRange (X.d.sa + 248#64) 8 p ∧ InRange X.d.sa segBytes p) ∨
        InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p) ∧
        (InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → WP X fr p) := by
    rintro p ⟨⟨r, lo, hi⟩, hq, b, sz, hb, h1, h2⟩
    rw [hreg] at hb
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨hq0, hlo, hhi, hfq⟩ := hlimF _ hq
      dsimp only at hq0 hlo hhi hfq h1 h2 hb
      subst hq0
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨hr, hf⟩ := lim0_in H.toHFrame hlo hhi h1 h2
      exact ⟨.inr hf, fun _ ↦ .inr (.inr ⟨_, hfq, hr⟩)⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl, rfl⟩ := hq
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      obtain ⟨hr, hs⟩ := lim1_in H.toHFrame (lo := 248) (hi := 256) (by decide) h1 h2
      refine ⟨.inl ⟨hr, hs⟩, fun hf ↦ absurd hs ?_⟩
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.frame.noWrap
        (H.on.held.disj.1 _ List.mem_cons_self) (H.frame.seg _ List.mem_cons_self) hf
  have hstep : Stepped X fr (s0 X) (fun _ ↦ True) st'.data := by
    refine stepped_write H.toHFrame hst
      (cut_rsp (B := A) (rest := rest) hArs hArsp hA hg)
      (hm.kept_ro hA.wf) hW
      (fun p hp ↦ ?_) (fun σ2 h2 tb2 hs _ ↦ ⟨?_, trivial⟩) rfl rfl
    · obtain ⟨h1, h2⟩ := hY p hp
      exact ⟨h1.imp_left (·.2), h2⟩
    · refine hs.held.ensure (hm.kept_ro hA.wf) (fun p hf hn ↦ hW p fun hy ↦ ?_) hused
      rcases (hY p hy).1 with h | h
      · exact hn h.1
      · exact frame_not_foot H.toHFrame hs h hf
  exact ⟨_, hA.next (B := B) (P' := PN X fr) (H' := NoH) hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg') hcv ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-! ## The own test and the slot -/

/-- **To the page's slot, writing the frame**: a leaf from `A` (after `ensure`) at `B` (region 2
the page's slot, ghost 21), an own cell, its page one of the `n`; the leaf's new ghosts `σPg`;
the walk writes the frame ranges `limF` of the piece's `fr` (a copy whose own test stores a
local). -/
theorem pg_leafW (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os)
    (SB : Shape B [(21, 8)] os)
    (hBa : B.aliases = [(mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8)), 2, 0)])
    (hBb : B.born = []) {g : Nat → BitVec 64} {st : MachineState}
    {b : SegMem GPow} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PF X fr b fun _ ↦ True) g st)
    (hbo : b.seg.own = X.d.s.seg.own) {S : SState} {a34 a36 a37 : Sym}
    {limF : List (Nat × Nat × Nat)}
    (hok : edgeOk2 (σPg a34 a36 a37) A B 2 S limF = true)
    (hcov : (A.dirty ++ limF).all (covered (σPg a34 a36 a37) [] A B) = true)
    (hlimF : ∀ q ∈ limF, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    (h36 : a36.eval (A.envAt k g st.data) = BitVec.ofNat 64 (32 * (X.t % 65536)))
    (h37 : a37.eval (A.envAt k g st.data) = BitVec.ofNat 64 (X.t / 65536))
    (hfl : (a34.eval (A.envAt k g st.data)).setWidth 8 = 0#8)
    (hown : X.d.s.own X.t = true) (hidx : X.t / 65536 < X.d.n)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PPb X fr b) st' := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hg' : Gh X (gOf (σPg a34 a36 a37) (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [21, 34, 36, 37]) rfl (by decide))
  have hmul : BinOp.apply .mul .W64 (BitVec.ofNat 64 (X.t / 65536)) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (8 * (X.t / 65536)) := by
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [Nat.mul_comm, BitVec.ofNat_mul]
  have h37' : gOf (σPg a34 a36 a37) (A.envAt k g st.data) 37 = BitVec.ofNat 64 (X.t / 65536) :=
    h37
  have h36' : gOf (σPg a34 a36 a37) (A.envAt k g st.data) 36 =
      BitVec.ofNat 64 (32 * (X.t % 65536)) := h36
  have h21 : gOf (σPg a34 a36 a37) (A.envAt k g st.data) 21 =
      X.d.pgt + BitVec.ofNat 64 (8 * (X.t / 65536)) := by
    show (mkAdd64 (.var 45) (mkBin .mul .W64 a37 (.lit 8))).eval _ = _
    rw [eval_mkAdd64, eval_mkBin, h37]
    show g 45 + BinOp.apply .mul .W64 (BitVec.ofNat 64 (X.t / 65536)) (BitVec.ofNat 64 8) = _
    rw [hg.pgt, hmul]
  have hmemP : (X.d.pgt, 8 * X.d.n) ∈
      segRegions X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg X.d.h X.d.gh X.d.s.mem.g := by
    simp [segRegions]
  have hnwP : NoWrap X.d.pgt (8 * X.d.n) := H.on.held.disj.1 _ hmemP
  have hoff : 8 * (X.t / 65536) + 8 ≤ 8 * X.d.n := by omega
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept X.d.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hmapP : Mapped X.d.m0.dmem X.d.pgt (8 * X.d.n) :=
    H.on.held.mapped (X.d.pgt, 8 * X.d.n) (by simp)
  have hfr : Fresh2 X.d.m0 st'.data (Out X.d) B
      (gOf (σPg a34 a36 a37) (A.envAt k g st.data)) 2 := by
    refine fresh3 (B := B) (j := 21) (n := 8) SB.rs hg' ?_ ?_ ?_ ?_ ?_
      (fun h ↦ by rw [hBb] at h; cases h)
    all_goals rw [h21]
    · exact fun i hi ↦ hk0 _ (mapped_sub hmapP hoff i hi)
    · exact noWrap_sub hnwP hoff (by decide)
    · exact apart_sub hnwP hoff (by decide) (apart_symm (H.frame.seg _ hmemP))
    · exact apart_sub hnwP hoff (by decide)
        (apart_symm ((List.pairwise_cons.1 H.on.held.disj.2).1 (X.d.pgt, 8 * X.d.n) (by simp)))
    · intro _ i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact out_pgt H.toHFrame _ (by omega)
  have hreg := regions_eq (k := k) (B := A) (rest := []) SA.rs hg (d := st.data)
  have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok)
  have hY : ∀ q, InLim (A.envAt k g st.data) limF q →
      InRange (frameReg X.d.R).1 (frameReg X.d.R).2 q ∧ WP X fr q := by
    rintro q ⟨⟨r, lo, hi⟩, hq, b, sz, hb, h1, h2⟩
    obtain ⟨hq0, hlo, hhi, hfq⟩ := hlimF _ hq
    dsimp only at hq0 hlo hhi hfq h1 h2 hb
    subst hq0
    rw [hreg] at hb
    simp only [List.map_nil, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨hr, hf⟩ := lim0_in H.toHFrame hlo hhi h1 h2
    exact ⟨hf, .inr (.inr ⟨_, hfq, hr⟩)⟩
  have hstep : Stepped X fr b (fun _ ↦ X.d.s.own X.t = true ∧ X.t / pageCells < X.d.n ∧
      gOf (σPg a34 a36 a37) (A.envAt k g st.data) 21 =
        X.d.pgt + BitVec.ofNat 64 (8 * (X.t / pageCells)) ∧
      gOf (σPg a34 a36 a37) (A.envAt k g st.data) 36 =
        BitVec.ofNat 64 (cellBytes * (X.t % pageCells)) ∧
      gOf (σPg a34 a36 a37) (A.envAt k g st.data) 37 = BitVec.ofNat 64 (X.t / pageCells) ∧
      Flag X (gOf (σPg a34 a36 a37) (A.envAt k g st.data))) st'.data :=
    stepped_withQ (stepped_frame H.toHFrame hst (SA.rsp_at hA hg) hk hW hY hbo)
      fun _ _ ↦ ⟨hown, hidx, h21, h36', h37',
        by unfold Flag; simp only [hown, ↓reduceIte]; exact hfl⟩
  refine ⟨_, hA.next (B := B) (P' := PPb X fr b) (H' := NoH) hm hpc hok hfr ?_ (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := σPg a34 a36 a37) (ex := []) (fun _ _ ↦ rfl) hcov
      (ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩
  intro q hq'
  rw [hBa, List.mem_singleton] at hq'
  subst hq'
  show (mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))).eval _ = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := B) (j := 21) (n := 8) SB.rs, h21,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, eval_mkAdd64, eval_mkBin]
  show gOf (σPg a34 a36 a37) (A.envAt k g st.data) 45 +
    BinOp.apply .mul .W64 (gOf (σPg a34 a36 a37) (A.envAt k g st.data) 37) (BitVec.ofNat 64 8) = _
  rw [hg'.pgt, h37', hmul]

/-- **To the page's slot**: a leaf from `A` (after `ensure`) at `B` (region 2 the page's slot,
ghost 21), an own cell, its page one of the `n`; the leaf's new ghosts `σPg` (`pg_leafW`, the walk
writing nothing). -/
theorem pg_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os)
    (SB : Shape B [(21, 8)] os)
    (hBa : B.aliases = [(mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8)), 2, 0)])
    (hBb : B.born = []) {g : Nat → BitVec 64} {st : MachineState}
    {b : SegMem GPow} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PF X fr b fun _ ↦ True) g st)
    (hbo : b.seg.own = X.d.s.seg.own) {S : SState} {a34 a36 a37 : Sym}
    (hok : edgeOk2 (σPg a34 a36 a37) A B 2 S [] = true)
    (hcov : A.dirty.all (covered (σPg a34 a36 a37) [] A B) = true)
    (h36 : a36.eval (A.envAt k g st.data) = BitVec.ofNat 64 (32 * (X.t % 65536)))
    (h37 : a37.eval (A.envAt k g st.data) = BitVec.ofNat 64 (X.t / 65536))
    (hfl : (a34.eval (A.envAt k g st.data)).setWidth 8 = 0#8)
    (hown : X.d.s.own X.t = true) (hidx : X.t / 65536 < X.d.n)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PPb X fr b) st' :=
  pg_leafW H SA SB hBa hBb hA hbo hok (by rwa [List.append_nil]) (fun _ h ↦ by cases h) h36 h37
    hfl hown hidx hm hpc

/-- **An own cell's place**: a leaf from `A` (the page's slot) at `B` (region 2 the slot's cell,
ghost 22, born), the cell's address `a22` the page's base plus the cell's offset; the leaf's other
new ghosts `σx` none of the kept ones nor the not-own flag (ghost 34; an `observe` keeps the page's
pointer). `B`'s aliases name the cell's place, as the code addresses it (`hBa`). -/
theorem pgCell_leafA (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(21, 8)] os)
    (SB : Shape B [(22, 32)] os) (hBb : B.born = [2])
    {g : Nat → BitVec 64} {st : MachineState} {b : SegMem GPow}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PPb X fr b) g st) (hbo : b.seg.own = X.d.s.seg.own)
    {S : SState} {a22 : Sym} {σx : List (Nat × Sym)}
    (hok : edgeOk2 ((22, a22) :: σx) A B 2 S [] = true)
    (hcov : A.dirty.all (covered ((22, a22) :: σx) [] A B) = true)
    (h22 : a22.eval (A.envAt k g st.data) =
      BinOp.apply .add .W64 ((A.envAt k g st.data).load 2 0 8) (g 36))
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hBa : ∀ q ∈ B.aliases, q.2.1 = 2 ∧ q.2.2 = 0 ∧
      q.1.eval (B.envAt k (gOf ((22, a22) :: σx) (A.envAt k g st.data)) st'.data) =
        a22.eval (A.envAt k g st.data))
    (hσx : ∀ j ∈ σx.map Prod.fst, j ∉ keptGh ∧ j < 50 ∧ j ≠ 34 := by decide) :
    AtP k X B (PCb X fr b) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hidx, h21, h36, -, hflag⟩ := hA.p
  have hown0 : b.own X.t = true := by unfold SegMem.own; rw [hbo]; exact hown
  obtain ⟨hpgW, hcellA, hs1⟩ := slot_own hs.held hown0 hidx
  have hlt : X.t < pageCells * X.d.n := by
    have := hidx
    rw [Nat.div_lt_iff_lt_mul (by decide)] at this
    rwa [Nat.mul_comm]
  have hg' : Gh X (gOf ((22, a22) :: σx) (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := 22 :: σx.map Prod.fst) rfl fun j hj ↦ by
      rcases List.mem_cons.1 hj with rfl | hj
      · decide
      · exact ⟨(hσx j hj).1, (hσx j hj).2.1⟩)
  have h34 : ((22, a22) :: σx).lookup 34 = none := by
    have : ∀ σ : List (Nat × Sym), (∀ j ∈ σ.map Prod.fst, j ≠ 34) → σ.lookup 34 = none := by
      intro σ hσ
      induction σ with
      | nil => rfl
      | cons q σ ih =>
        have hq : (34 == q.1) = false := by
          rw [beq_eq_false_iff_ne]; exact (hσ q.1 List.mem_cons_self).symm
        simp only [List.lookup, hq]
        exact ih fun j hj ↦ hσ j (List.mem_cons_of_mem _ hj)
    exact this _ fun j hj ↦ by
      rcases List.mem_cons.1 hj with rfl | hj
      · exact (by decide : (22 : Nat) ≠ 34)
      · exact (hσx j hj).2.2
  have hflag' : Flag X (gOf ((22, a22) :: σx) (A.envAt k g st.data)) :=
    hflag.of_eq (by simp only [gOf, sv, h34, Option.getD_none]; rfl)
  have h22' : gOf ((22, a22) :: σx) (A.envAt k g st.data) 22 = cellAddr X.d.pg X.t := by
    show a22.eval _ = _
    rw [h22]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, base2 (k := k) (B := A) (j := 21) (n := 8) SA.rs,
      h21, h36, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    show BitVec.ofNat 64 (wordOf st.data.dmem _ 8) + _ = _
    rw [hpgW.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept X.d.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hsame := same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)
  have hj : X.t / pageCells < X.d.n := hidx
  have hmemP := page_mem (pg := X.d.pg) (sa := X.d.sa) (ga := X.d.ga) (pgt := X.d.pgt)
    (h := X.d.h) (gh := X.d.gh) hj X.d.s.mem.g
  have hnwP := H.on.held.disj.1 _ hmemP
  have hoff : cellBytes * (X.t % pageCells) + 32 ≤ cellBytes * pageCells := by
    show 32 * (X.t % 65536) + 32 ≤ 32 * 65536
    have := Nat.mod_lt X.t (show 0 < 65536 by decide)
    omega
  have hpR : (X.d.pg (X.t / pageCells), cellBytes * pageCells) ∈ pageRegs X.d.pg X.d.n :=
    List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
  have hmapP : Mapped X.d.m0.dmem (X.d.pg (X.t / pageCells)) (cellBytes * pageCells) :=
    H.on.held.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hpR)))
  have hfr : Fresh2 X.d.m0 st'.data (Out X.d) B
      (gOf ((22, a22) :: σx) (A.envAt k g st.data)) 2 := by
    refine fresh3 (B := B) (j := 22) (n := 32) SB.rs hg' ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by rw [hBb]; exact List.mem_singleton_self 2) h) ?_
    all_goals rw [h22']
    · exact fun i hi ↦ hk0 _ (mapped_sub hmapP hoff i hi)
    · exact noWrap_sub hnwP hoff (by decide)
    · exact apart_sub hnwP hoff (by decide) (apart_symm (H.frame.seg _ hmemP))
    · exact apart_sub hnwP hoff (by decide)
        (apart_symm ((List.pairwise_cons.1 H.on.held.disj.2).1 _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hpR))))))
    · exact fun _ i hi ↦ .inl (.inr (.inr (.inr (.inl ⟨X.t, hlt, hown, inRange_add hi⟩))))
  have hcell' : CellAt st'.data.dmem (cellAddr X.d.pg X.t) (b.slot X.t).1 :=
    CellAt.agree hcellA fun i _ ↦ hsame _
  have hstep : Stepped X fr (b.slot X.t).2 (fun h2 ↦
      CellAt st'.data.dmem (gOf ((22, a22) :: σx) (A.envAt k g st.data) 22) (b.slot X.t).1 ∧
      SlotPlace X h2 (gOf ((22, a22) :: σx) (A.envAt k g st.data) 22) ∧
      Flag X (gOf ((22, a22) :: σx) (A.envAt k g st.data))) st'.data := by
    have e1 : (b.slot X.t).2 = b := hs1
    rw [e1]
    exact stepped_keep H.toHFrame (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (SA.rsp_at hA hg) hk hsame hbo
      fun _ _ ↦ ⟨by rw [h22']; exact hcell', .inl ⟨hown, h22', hlt⟩, hflag'⟩
  refine ⟨_, hA.next (B := B) (P' := PCb X fr b) (H' := NoH) hm hpc hok hfr ?_ (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := (22, a22) :: σx) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩
  rintro ⟨a, r, o⟩ hq
  obtain ⟨rfl, rfl, ha⟩ := hBa _ hq
  show a.eval _ = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := B) (j := 22) (n := 32) SB.rs, ha,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl

/-- **An own cell's place** (`pgCell_leafA`), `B` without aliases. -/
theorem pgCell_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(21, 8)] os)
    (SB : Shape B [(22, 32)] os) (hBa : B.aliases = []) (hBb : B.born = [2])
    {g : Nat → BitVec 64} {st : MachineState} {b : SegMem GPow}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PPb X fr b) g st) (hbo : b.seg.own = X.d.s.seg.own)
    {S : SState} {a22 : Sym} {σx : List (Nat × Sym)}
    (hok : edgeOk2 ((22, a22) :: σx) A B 2 S [] = true)
    (hcov : A.dirty.all (covered ((22, a22) :: σx) [] A B) = true)
    (h22 : a22.eval (A.envAt k g st.data) =
      BinOp.apply .add .W64 ((A.envAt k g st.data).load 2 0 8) (g 36))
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hσx : ∀ j ∈ σx.map Prod.fst, j ∉ keptGh ∧ j < 50 ∧ j ≠ 34 := by decide) :
    AtP k X B (PCb X fr b) st' :=
  pgCell_leafA H SA SB hBb hA hbo hok hcov h22 hm hpc (fun q hq ↦ by rw [hBa] at hq; cases hq) hσx

/-- **The slot's cell carried over**: a leaf from `A` (the slot's cell) at `B` (the same three
regions, region 2 the cell, born) that writes nothing and has no new ghost. -/
theorem cell_move (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(22, 32)] os)
    (SB : Shape B [(22, 32)] os) (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    {b : SegMem GPow} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PCb X fr b) g st)
    (hbo : b.seg.own = X.d.s.seg.own) {S : SState} (hok : edgeOk2 [] A B 3 S [] = true)
    (hcov : A.dirty.all (covered [] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PCb X fr b) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hcell, hplace, hflag⟩ := hA.p
  have e : ∀ j, gOf [] (A.envAt k g st.data) j = g j := fun j ↦ by
    simp only [gOf, sv, List.lookup, Option.getD_none]; rfl
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  have hsame := same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)
  have hbo' : (b.slot X.t).2.seg.own = X.d.s.seg.own :=
    (ProverAsm.Model.Segments.SegMem.slot_ownR b X.t).trans hbo
  have hst : Stepped X fr (b.slot X.t).2 (fun h2 ↦ CellAt st.data.dmem (g 22) (b.slot X.t).1 ∧
      SlotPlace X h2 (g 22) ∧ Flag X g) st.data := ⟨σ2, h2, tb2, hs, hcell, hplace, hflag⟩
  refine ⟨_, hA.next (B := B) (P' := PCb X fr b) (H' := NoH) hm hpc hok
    (fresh2_none (by rw [SB.rs]; rfl)) (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, stepped_keep H.toHFrame hst (SA.rsp_at hA hg) (hm.kept_ro hA.wf)
      hsame hbo' fun _ hq ↦
        ⟨by rw [e]; exact CellAt.agree hq.1 fun i _ ↦ hsame _, by rw [e]; exact hq.2.1,
          hq.2.2.of_eq (e 34)⟩⟩⟩

/-- **Through `Segment::over`**: a leaf from `A` (after `ensure`) at `over`'s call (RDI the segment,
ESI `t`), a cell not own, the not-own flag `a34`; `over`'s contract; at `B` (region 2 the overlay
bucket's cell, ghost 22 from RAX, born), or a stop entry in `over`; the walk to the call
also writes the frame ranges `limF` of the piece's `fr` (a copy whose own test stores a local), and
RSI is any value that is the cell `t` (a copy that passes it as a 64-bit word). -/
theorem over_leafG {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (hO : OverE E X.d.rt X.d.S) (H : LPre X fr os) {A B : Cut2}
    (SA : Shape A [] os) (hAb : A.born = []) (SB : Shape B [(22, 32)] os) (hBa : B.aliases = [])
    (hBb : B.born = [2]) {g : Nat → BitVec 64} {st : MachineState}
    {b : SegMem GPow} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PF X fr b fun _ ↦ True) g st)
    (hbo : b.seg.own = X.d.s.seg.own) (hbr : SegMem.SameRanges X.d.s b) (hown : X.d.s.own X.t = false)
    {S : SState} {a34 : Sym}
    {limF : List (Nat × Nat × Nat)}
    (hok : callOk2 [(34, a34)] [(.rax, 22)] [] A B 2 S (limCall ++ limF) climSeg [] = true)
    (hlim : writesWithin S (limCall ++ limF) = true)
    (hlimF : ∀ q ∈ limF, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    (hcov : (A.dirty ++ (limCall ++ limF) ++ climSeg).all
      (covered [(34, a34)] (exOf [(.rax, 22)] []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    {e : Sym} (hrsi : S.reg .rsi = some e)
    (he : e.eval (A.envAt k g st.data) = BitVec.ofNat 64 X.t)
    (hfl : (a34.eval (A.envAt k g st.data)).setWidth 8 = 1#8)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call overLabel B.i)) :
    Eventually E.tr (fun st' ↦ AtP k X B (PCb X fr b) st' ∨ E.Stp st') st1 := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hc : X.t < 2 ^ 28 := H.tlt
  have hwf := hA.wf
  have hreg := regions_eq (k := k) (B := A) (rest := []) SA.rs hg (d := st.data)
  have hb0 : (A.envAt k g st.data).base 0 = X.d.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hr0 : rspOf st.data = X.d.R := SA.rsp_at hA hg
  have hr1 : rspOf st1.data = X.d.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = X.d.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have hrsi1 : u32Arg st1.data .rsi = X.t := by
    show ((st1.data.regs.get64 .rsi).setWidth 32).toNat = _
    rw [hm.regs .rsi _ hrsi, he, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  have hk1 := hm.kept_ro hwf
  have hw1 : SameOutside st.data.dmem st1.data.dmem
      (fun p ↦ InRange (X.d.R - 8#64) 8 p ∨ InLim (A.envAt k g st.data) limF p) := fun p hp ↦
    hm.sameOutside_within hwf hlim p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      rcases List.mem_append.1 hq with hq | hq
      · simp only [limCall, List.mem_singleton] at hq
        subst hq
        rw [hreg] at hb
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1 h2
        unfold NoWrap at hnwF
        exact .inl ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).2 ⟨by omega, h2⟩)
      · exact .inr ⟨q, hq, b, sz, hb, h1, h2⟩)
  have hY : ∀ q, InLim (A.envAt k g st.data) limF q →
      InRange (frameReg X.d.R).1 (frameReg X.d.R).2 q ∧ WP X fr q := by
    rintro q ⟨⟨r, lo, hi⟩, hq, b, sz, hb, h1, h2⟩
    obtain ⟨hq0, hlo, hhi, hfq⟩ := hlimF _ hq
    dsimp only at hq0 hlo hhi hfq h1 h2 hb
    subst hq0
    rw [hreg] at hb
    simp only [List.map_nil, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨hr, hf⟩ := lim0_in H.toHFrame hlo hhi h1 h2
    exact ⟨hf, .inr (.inr ⟨_, hfq, hr⟩)⟩
  obtain ⟨σ0, h0, tb0, hs0, -⟩ := hst
  obtain ⟨σ2, h2, tb2, he0, hPc, hpost⟩ :=
    stepped_call hF hI (Q := fun h ↦ h = h0) H.toHFrame H.frIn ⟨σ0, h0, tb0, hs0, rfl⟩ hr0 hA.kept hdf hbo hr1 (hm.df.trans hdf) hk1 hw1
      fun p h ↦ h.elim (fun h ↦ ⟨slot_frame H.toHFrame h, .inr (.inl h)⟩) (hY p)
  have hownb : b.own X.t = false := by unfold SegMem.own; rw [hbo]; exact hown
  have e : b.slot X.t = b.over X.t := slot_over_eq (s := b) hownb
  have hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
    intro r b n hb i hi
    rw [hreg] at hb
    rcases r with _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.frame.mapped i hi
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.on.held.mapped _ List.mem_cons_self i hi
    · simp at hb
  have hS := hO σ2 h2 b X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2
  unfold RunCfg.SpecStop at hS
  have hPc' : SegCallPre X.d.rt X.d.S σ2 (reg st1.data .rdi) h2 b X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh tb2 st1.data := by rw [hrdi1]; exact hPc
  have hin : SegIn E X.d.S (reg st1.data .rdi) h2 b X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh st1.data := by
    rw [hrdi1, he0]
    exact hI.segIn hr1 hbo hbr.reads hs0.g hs0.empty
  refine (At2.callSR hA (Stp := E.Stp) (B := B) (σ := [(34, a34)]) (res := [(.rax, 22)]) (resM := [])
    (p := 2) (cp := []) (H' := NoH) (P' := PCb X fr b) (lim := limCall ++ limF) (clim := climSeg)
    (Rc := FrameAddress.RcIns (A.envAt k g st.data) X.d)
    (Pc := fun m ↦ SegCallPre X.d.rt X.d.S σ2 (reg m .rdi) h2 b X.d.pg X.d.pgt X.d.ga X.d.n
      X.d.gh tb2 m ∧ SegIn E X.d.S (reg m .rdi) h2 b X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh m)
    (Qc := fun m m' ↦ SegCallPost X.d.rt X.d.S σ2 (reg m .rdi) h2 b X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh tb2 (b.over (u32Arg m .rsi)).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) (b.over (u32Arg m .rsi)).1) m m')
    hm hpc hS ⟨hPc', hin⟩ rfl hok ?_).monoR
    fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  intro st2 hq
  have hq' : SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 b X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2
      (b.over X.t).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = X.t ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) (b.over X.t).1) st1.data st2.data := by
    have := hq
    simp only [hrsi1, hrdi1] at this
    exact this
  obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, i, hi, hfull, hkey, hrax, hcell⟩, hchg⟩ := hpost hq'
  have hg2 : Gh X (gC [(34, a34)] [(.rax, 22)] [] (A.envAt k g st.data) st2.data) :=
    hg.overC H.ex (lookup_none (ks := [34]) rfl (by decide))
      (fun q hq ↦ by
        simp only [List.mem_singleton] at hq
        subst hq
        intro h; rcases (show (22 : Nat) ∈ keptGh ∨ 50 ≤ 22 from h) with h | h
        · simp [keptGh] at h
        · omega)
  have g22 : gC [(34, a34)] [(.rax, 22)] [] (A.envAt k g st.data) st2.data 22 =
      reg st2.data .rax := rfl
  obtain ⟨b, hb, o, ho32, hbo⟩ := hs3.held.overCell_at hi hfull
  have hnwb : NoWrap b.1 b.2 := hs3.held.disj.1 _ (mem_segRegions hb)
  have hcellA : reg st2.data .rax = b.1 + BitVec.ofNat 64 o := hrax.trans hbo
  have hF3 := (FrameOk.of_step H.on H.frame H.lookupsOff hs3).1
  have hfr : Fresh2 X.d.m0 st2.data (Out X.d) B
      (gC [(34, a34)] [(.rax, 22)] [] (A.envAt k g st.data) st2.data) 2 := by
    refine fresh3 (B := B) (j := 22) (n := 32) SB.rs hg2 ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by rw [hBb]; exact List.mem_singleton_self 2) h) ?_
    all_goals rw [g22, hcellA]
    · exact mapped_sub (hs3.held.live b hb).2.1 ho32
    · exact noWrap_sub hnwb ho32 (by decide)
    · exact apart_sub hnwb ho32 (by decide) (apart_symm (hF3.seg b (mem_segRegions hb)))
    · exact apart_sub hnwb ho32 (by decide)
        (apart_symm ((List.pairwise_cons.1 hs3.held.disj.2).1 b (by simp [hb])))
    · intro _ j hj
      exact (blocks_out hs3 ⟨b, hb, inRange_sub hnwb ho32 (inRange_add hj)⟩).imp_right
        Option.isNone_iff_eq_none.mp
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (A.envAt k g st.data) climSeg a ∨ Out X.d a ∨ Unm X.d.m0 a := fun a hne ↦ by
    rcases hchg a hne with h | h | h
    · have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
      obtain ⟨h1, h2⟩ := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 h
      exact .inl (FrameAddress.inLim_of (b := X.d.sa) (sz := 272) (by rw [hreg]; rfl) (by omega)
        (by unfold segBytes at h2; omega))
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  refine ⟨⟨FrameAddress.rc_frame (c := X.d) hA hAb hmap0 chg, fun a h ↦ h.out,
    fun r b n hb i hi ↦ FrameAddress.RcIns.apart hb hi, hsv.2, fun r hr ↦ hsv.1 r hr⟩,
    (fun _ h ↦ by cases h), hfr, (fun q hq ↦ by rw [hBa] at hq; cases hq),
    SB.bd H hg2,
    fun a ha ↦ Or.inl (covered_all (gC_gok _ _ _ _ _) hcov (ha.elim id False.elim)),
    hg2, hdf2, σ3, h3, tb3, ?_, ?_⟩
  · rw [e]
    exact hs3
  · refine ⟨?_, .inr ⟨hown, i, hi, hfull, hkey, hrax⟩, ?_⟩
    · rw [e]
      exact hcell
    · unfold Flag
      simp only [hown, Bool.false_eq_true, ↓reduceIte]
      exact hfl

/-- As `over_leafG`, RSI `t`'s `u32`. -/
theorem over_leafW {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (hO : OverE E X.d.rt X.d.S) (H : LPre X fr os) {A B : Cut2}
    (SA : Shape A [] os) (hAb : A.born = []) (SB : Shape B [(22, 32)] os) (hBa : B.aliases = [])
    (hBb : B.born = [2]) {g : Nat → BitVec 64} {st : MachineState}
    {b : SegMem GPow} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PF X fr b fun _ ↦ True) g st)
    (hbo : b.seg.own = X.d.s.seg.own) (hbr : SegMem.SameRanges X.d.s b) (hown : X.d.s.own X.t = false)
    {S : SState} {a34 : Sym}
    {limF : List (Nat × Nat × Nat)}
    (hok : callOk2 [(34, a34)] [(.rax, 22)] [] A B 2 S (limCall ++ limF) climSeg [] = true)
    (hlim : writesWithin S (limCall ++ limF) = true)
    (hlimF : ∀ q ∈ limF, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    (hcov : (A.dirty ++ (limCall ++ limF) ++ climSeg).all
      (covered [(34, a34)] (exOf [(.rax, 22)] []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    (hrsi : S.reg .rsi = some (.un .trunc .W32 (.var 33)))
    (hfl : (a34.eval (A.envAt k g st.data)).setWidth 8 = 1#8)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call overLabel B.i)) :
    Eventually E.tr (fun st' ↦ AtP k X B (PCb X fr b) st' ∨ E.Stp st') st1 :=
  over_leafG hF hI hO H SA hAb SB hBa hBb hA hbo hbr hown hok hlim hlimF hcov hrsp hrdi hrsi
    (trunc_eval (e := .var 33) hA.p.1.t (by have := H.tlt; omega)) hfl hm hpc

/-- As `over_leafG`, the walk writing only the return slot. -/
theorem over_leafE {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (hO : OverE E X.d.rt X.d.S) (H : LPre X fr os) {A B : Cut2}
    (SA : Shape A [] os) (hAb : A.born = []) (SB : Shape B [(22, 32)] os) (hBa : B.aliases = [])
    (hBb : B.born = [2]) {g : Nat → BitVec 64} {st : MachineState}
    {b : SegMem GPow} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PF X fr b fun _ ↦ True) g st)
    (hbo : b.seg.own = X.d.s.seg.own) (hbr : SegMem.SameRanges X.d.s b) (hown : X.d.s.own X.t = false)
    {S : SState} {a34 : Sym}
    (hok : callOk2 [(34, a34)] [(.rax, 22)] [] A B 2 S limCall climSeg [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climSeg).all
      (covered [(34, a34)] (exOf [(.rax, 22)] []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    {e : Sym} (hrsi : S.reg .rsi = some e)
    (he : e.eval (A.envAt k g st.data) = BitVec.ofNat 64 X.t)
    (hfl : (a34.eval (A.envAt k g st.data)).setWidth 8 = 1#8)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call overLabel B.i)) :
    Eventually E.tr (fun st' ↦ AtP k X B (PCb X fr b) st' ∨ E.Stp st') st1 :=
  over_leafG hF hI hO H SA hAb SB hBa hBb hA hbo hbr hown (limF := []) (by rwa [List.append_nil])
    (by rwa [List.append_nil]) (fun _ h ↦ by cases h) (by rwa [List.append_nil]) hrsp hrdi hrsi he
    hfl hm hpc

/-- **Through `Segment::over`**: a leaf from `A` (after `ensure`) at `over`'s call (RDI the segment,
ESI `t`), a cell not own, the not-own flag `a34`; `over`'s contract; at `B` (region 2 the overlay
bucket's cell, ghost 22 from RAX, born), or a stop entry in `over` (`over_leafE`, RSI `t`'s
`u32`). -/
theorem over_leaf {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (hO : OverE E X.d.rt X.d.S) (H : LPre X fr os) {A B : Cut2}
    (SA : Shape A [] os) (hAb : A.born = []) (SB : Shape B [(22, 32)] os) (hBa : B.aliases = [])
    (hBb : B.born = [2]) {g : Nat → BitVec 64} {st : MachineState}
    {b : SegMem GPow} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PF X fr b fun _ ↦ True) g st)
    (hbo : b.seg.own = X.d.s.seg.own) (hbr : SegMem.SameRanges X.d.s b) (hown : X.d.s.own X.t = false)
    {S : SState} {a34 : Sym}
    (hok : callOk2 [(34, a34)] [(.rax, 22)] [] A B 2 S limCall climSeg [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climSeg).all
      (covered [(34, a34)] (exOf [(.rax, 22)] []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    (hrsi : S.reg .rsi = some (.un .trunc .W32 (.var 33)))
    (hfl : (a34.eval (A.envAt k g st.data)).setWidth 8 = 1#8)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call overLabel B.i)) :
    Eventually E.tr (fun st' ↦ AtP k X B (PCb X fr b) st' ∨ E.Stp st') st1 :=
  over_leafE hF hI hO H SA hAb SB hBa hBb hA hbo hbr hown hok hlim hcov hrsp hrdi hrsi
    (trunc_eval (e := .var 33) hA.p.1.t (by have := H.tlt; omega)) hfl hm hpc

/-! ## The store's tests -/

section Cell

variable {A : Cut2} (SA : Shape A [(22, 32)] os)
include SA

/-- The cell's region at a cut over the slot's cell. -/
theorem cell_regions {g : Nat → BitVec 64} (hg : Gh X g) {d : MachineData} :
    (A.envAt k g d).regions = [(X.d.R - 8#64, 2808), (X.d.sa, 272), (g 22, 32)] :=
  regions_eq (B := A) (rest := [(22, 32)]) SA.rs hg

/-- A byte of the cut's range `(2, 0, 32)`: the slot's cell. -/
theorem cell_lim {g : Nat → BitVec 64} (hg : Gh X g) {d : MachineData}
    (hnw : NoWrap (g 22) 32) {p : BitVec 64} (h : InLim (A.envAt k g d) [(2, 0, 32)] p) :
    InRange (g 22) 32 p := by
  have := inLim_range (r := 2) (lo := 0) (hi := 32) (sz := 32)
    (by rw [cell_regions SA hg]; rfl) hnw le_rfl h
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- A byte of the cut's range `(1, 264, 265)`: the flag `abandoned`. -/
theorem ab_lim {g : Nat → BitVec 64} (hg : Gh X g) (H : HFrame X.d) {d : MachineData}
    {p : BitVec 64} (h : InLim (A.envAt k g d) limAb p) : InRange (X.d.sa + 264#64) 1 p :=
  inLim_range (r := 1) (lo := 264) (hi := 265) (sz := 272)
    (by rw [cell_regions SA hg]; rfl) (H.on.held.disj.1 _ List.mem_cons_self) (by decide) h

/-- **The frame across a leaf from a cut over the slot's cell** (born): a byte of the cut's
dirty ranges or the leaf's writes is one of the target's dirty ranges (`L`), or the slot's cell,
outer memory or not data memory at the entry. -/
theorem cell_cov (hAb : A.born = [2]) {B : Cut2} {σ : List (Nat × Sym)}
    {L lim : List (Nat × Nat × Nat)} (hcL : L.all (covered σ [] A B) = true) {g : Nat → BitVec 64}
    {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {d' : MachineData}
    (hsplit : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a →
      InLim (A.envAt k g st.data) L a ∨ InLim (A.envAt k g st.data) [(2, 0, 32)] a) :
    ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ NoH g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) d') B.dirty a ∨
        NoH (gOf σ (A.envAt k g st.data)) a ∨ Out X.d a ∨ Unm X.d.m0 a := by
  rintro a (ha | ha)
  · rcases hsplit a ha with h | ⟨q, hq, b, sz, hb, h1, h2⟩
    · exact .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcL h)
    · simp only [List.mem_singleton] at hq
      subst hq
      have hb' := hb
      rw [regions_rs (k := k) (B := A) (rest := [(22, 32)]) SA.rs] at hb'
      simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨-, rfl⟩ := hb'
      exact .inr (.inr (born_out hA (r := 2) (by rw [hAb]; exact List.mem_singleton_self 2) hb
        (by omega) h2))
  · exact ha.elim

end Cell

/-- **Not written: the word stored**, a leaf from `A` (the slot's cell, born; its dirty ranges
`D`, then the cell) at `B`: the walk writes the word's lanes `l0`, `l1`, `l2` and the state
`written` at the cell, keeps its count; the old state's byte its new ghost 48. -/
theorem store_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(22, 32)] os)
    (hAb : A.born = [2]) {D : List (Nat × Nat × Nat)} (hAd : A.dirty = D ++ [(2, 0, 32)])
    (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PC X fr) g st) (hw : (cx X).state ≠ .written)
    {S : SState} {a48 l0 l1 l2 : Sym} (h48 : a48 = .un (.zext .W8) .W32 (.load 2 28 1))
    (hok : edgeOk2 [(48, a48)] A B 2 S [(2, 0, 32)] = true)
    (hcov : D.all (covered [(48, a48)] [] A B) = true)
    (hs0 : ∀ i < 8, findWrite 2 (0 + i) S.mem = some (l0, i))
    (hs1 : ∀ i < 8, findWrite 2 (8 + i) S.mem = some (l1, i))
    (hs2 : ∀ i < 8, findWrite 2 (16 + i) S.mem = some (l2, i))
    (hsw : ∀ i < 1, findWrite 2 (28 + i) S.mem = some (.lit 2, i))
    (hkc : ∀ i < 4, findWrite 2 (24 + i) S.mem = none)
    (hl0 : LaneSym X X.v.c0.lane l0) (hl1 : LaneSym X X.v.c1.lane l1)
    (hl2 : LaneSym X X.v.c2.lane l2)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PT X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hcell, hplace, hflag⟩ := hA.p
  have hreg := cell_regions (k := k) SA hg (d := st.data)
  have hb2 : (A.envAt k g st.data).regions[2]? = some (g 22, 32) := by rw [hreg]; rfl
  have hnw22 : NoWrap (g 22) 32 := hA.wf.noWrap 2 (g 22) 32 hb2
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hwY : SameOutside st.data.dmem st'.data.dmem (InRange (g 22) 32) := fun p hp ↦
    hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok) p fun h ↦
      hp (cell_lim SA hg hnw22 h)
  have hnc : CellAt st'.data.dmem (g 22) (newCell X) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := wordAt_of_write hm hb2 (o := 0) (n := 8) (by decide) hs0
        (hl0 (A.envAt k g st.data) hg)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · exact wordAt_of_write hm hb2 (o := 8) (n := 8) (by decide) hs1
        (hl1 (A.envAt k g st.data) hg)
    · exact wordAt_of_write hm hb2 (o := 16) (n := 8) (by decide) hs2
        (hl2 (A.envAt k g st.data) hg)
    · refine wAgree hcell.count fun i hi ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 2 (g 22) 32 hb2 (24 + i) (by omega)]
      unfold memByte
      rw [hkc i hi]
      rfl
    · exact wordAt_of_write hm hb2 (o := 28) (n := 1) (by decide) hsw rfl
  have hstep : Stepped X fr (s2 X) (fun _ ↦ (cx X).state ≠ .written ∧
      gOf [(48, a48)] (A.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
      Flag X (gOf [(48, a48)] (A.envAt k g st.data))) st'.data := by
    refine stepped_withQ (stepped_setSlot H.toHFrame (Q := fun h ↦ SlotPlace X h (g 22))
      ⟨σ2, h2, tb2, hs, hplace⟩ (SA.rsp_at hA hg) hk hwY
      hnc (fun _ h ↦ h) s1_seg_own) fun _ _ ↦ ⟨hw, ?_, hflag.of_eq rfl⟩
    show a48.eval _ = _
    rw [h48]
    exact stateReg_eval (Env.base_eq hb2) hcell
  have hg' : Gh X (gOf [(48, a48)] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [48]) rfl (by decide))
  exact ⟨_, at2_nextO (B := B) (P' := PT X fr) (H' := NoH) hA hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (cell_cov SA hAb (L := D) hcov hA fun a ha ↦ by
      rcases inLim_append.1 ha with h | h
      · rw [hAd] at h
        rcases inLim_append.1 h with h | h
        · exact .inl h
        · exact .inr h
      · exact .inr h)
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **Written, another word: the segment gives up**, a leaf from `A` (the slot's cell) at `B`,
`put` done: the walk sets the flag `abandoned`. -/
theorem conflict_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(22, 32)] os)
    (hAb : A.born = [2]) {D : List (Nat × Nat × Nat)} (hAd : A.dirty = D ++ [(2, 0, 32)])
    (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PC X fr) g st) (hw : (cx X).state = .written)
    (hne : (cx X).word ≠ X.v) {S : SState} (hok : edgeOk2 [] A B 2 S limAb = true)
    (hcov : (D ++ limAb).all (covered [] [] A B) = true)
    (hab : ∀ i < 1, findWrite 1 (264 + i) S.mem = some (.lit 1, i))
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PX X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -, -, -⟩ := hA.p
  have hreg := cell_regions (k := k) SA hg (d := st.data)
  have hb1 : (A.envAt k g st.data).regions[1]? = some (X.d.sa, 272) := by rw [hreg]; rfl
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hwY : SameOutside st.data.dmem st'.data.dmem (InRange (X.d.sa + 264#64) 1) := fun p hp ↦
    hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok) p fun h ↦
      hp (ab_lim SA hg H.toHFrame h)
  have h1 : st'.data.dmem.get? (X.d.sa + 264#64) = some 1 := by
    have h := hm.bytesAt_write hb1 (o := 264) (n := 1) (by decide) hab 0 (by simp)
    rw [BitVec.add_zero] at h
    rw [h]
    simp only [List.getElem_map, List.getElem_range, Sym.eval]
    decide
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hput : X.d.s.put X.t X.v = (s1 X).abandon :=
    ProverAsm.Model.Segments.SegMem.put_conflict X.d.s X.t X.v s1_slot hw hne
  have hstep : Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st'.data := by
    rw [hput]
    refine stepped_write H.toHFrame (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (SA.rsp_at hA hg) hk hwY
      (fun p hp ↦ ⟨.inl (inRange_of_off hnwS (o := 264) (k := 1) (by decide) hp), fun hf ↦
        absurd (inRange_of_off hnwS (o := 264) (k := 1) (by decide) hp)
          (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.frame.noWrap hnwS
            (H.frame.seg _ List.mem_cons_self) hf)⟩)
      (fun σ3 h3 tb3 hs3 _ ↦ ⟨hs3.held.abandon hk hwY h1, trivial⟩) rfl s1_seg_own
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  exact ⟨_, at2_nextO (B := B) (P' := PX X fr) (H' := NoH) hA hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (cell_cov SA hAb (L := D ++ limAb) hcov hA fun a ha ↦ by
      rcases inLim_append.1 ha with h | h
      · rw [hAd] at h
        rcases inLim_append.1 h with h | h
        · exact .inl (inLim_append.2 (.inl h))
        · exact .inr h
      · exact .inl (inLim_append.2 (.inr h)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **Written, the same word: the machine left**, a leaf from `A` (the slot's cell) at `B`, `put`
done; the walk rewrites the word's lanes 1 and 2 (`l1`, `l2`), the bytes they held. -/
theorem same_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(22, 32)] os)
    (hAb : A.born = [2]) {D : List (Nat × Nat × Nat)} (hAd : A.dirty = D ++ [(2, 0, 32)])
    (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PC X fr) g st) (hw : (cx X).state = .written)
    (heq : (cx X).word = X.v) {S : SState} {l1 l2 : Sym}
    (hok : edgeOk2 [] A B 2 S [(2, 8, 24)] = true) (hcov : D.all (covered [] [] A B) = true)
    (hs1 : ∀ i < 8, findWrite 2 (8 + i) S.mem = some (l1, i))
    (hs2 : ∀ i < 8, findWrite 2 (16 + i) S.mem = some (l2, i))
    (hl1 : LaneSym X X.v.c1.lane l1) (hl2 : LaneSym X X.v.c2.lane l2)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PX X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hcell, -, -⟩ := hA.p
  have hreg := cell_regions (k := k) SA hg (d := st.data)
  have hb2 : (A.envAt k g st.data).regions[2]? = some (g 22, 32) := by rw [hreg]; rfl
  have hnw22 : NoWrap (g 22) 32 := hA.wf.noWrap 2 (g 22) 32 hb2
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  -- The rewritten lanes hold what the cell's did: the word's.
  have hn1 : WordAt st'.data.dmem (g 22 + BitVec.ofNat 64 8) 8 (cx X).word.c1.lane.toNat := by
    rw [heq]
    exact wordAt_of_write hm hb2 (o := 8) (n := 8) (by decide) hs1 (hl1 (A.envAt k g st.data) hg)
  have hn2 : WordAt st'.data.dmem (g 22 + BitVec.ofNat 64 16) 8 (cx X).word.c2.lane.toNat := by
    rw [heq]
    exact wordAt_of_write hm hb2 (o := 16) (n := 8) (by decide) hs2
      (hl2 (A.envAt k g st.data) hg)
  have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := by
    intro p
    by_cases hp : InLim (A.envAt k g st.data) [(2, 8, 24)] p
    · have hin := inLim_range (r := 2) (lo := 8) (hi := 24) hb2 hnw22 (by decide) hp
      obtain ⟨hr1, hr2⟩ := (ProverX64V3Clmul.Runtime.inRange_iff
        (noWrap_sub hnw22 (o := 8) (n := 16) (by decide) (by decide))).1 hin
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 22 + BitVec.ofNat 64 8) (n := 16) (a := p)
        (by omega) (by omega)
      rcases Nat.lt_or_ge i 8 with h8 | h8
      · rw [get?_of_wordAt hn1 h8, get?_of_wordAt hcell.c1 h8]
        rfl
      · have e : g 22 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i =
            g 22 + BitVec.ofNat 64 16 + BitVec.ofNat 64 (i - 8) := by
          rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show 8 + i = 16 + (i - 8) by omega]
        rw [e, get?_of_wordAt hn2 (by omega), get?_of_wordAt hcell.c2 (by omega)]
        rfl
    · exact hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok) p hp
  have hput : X.d.s.put X.t X.v = s1 X :=
    ProverAsm.Model.Segments.SegMem.put_same' s1_slot hw heq
  have hstep : Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st'.data := by
    rw [hput]
    exact stepped_keep H.toHFrame (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (SA.rsp_at hA hg) hk hsame s1_seg_own fun _ _ ↦ trivial
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  exact ⟨_, at2_nextO (B := B) (P' := PX X fr) (H' := NoH) hA hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (cell_cov SA hAb (L := D) hcov hA fun a ha ↦ by
      rcases inLim_append.1 ha with h | h
      · rw [hAd] at h
        rcases inLim_append.1 h with h | h
        · exact .inl h
        · exact .inr h
      · exact .inr (by
          obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
          simp only [List.mem_singleton] at hq
          subst hq
          dsimp only at h1 h2
          exact ⟨(2, 0, 32), List.mem_singleton_self _, b, sz, hb, by dsimp only; omega,
            by dsimp only; omega⟩))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **Written, the same word, nothing written: the machine left**, as `same_leaf` for a copy whose
walk only compares the word's lanes. -/
theorem same_leaf0 (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(22, 32)] os)
    (hAb : A.born = [2]) {D : List (Nat × Nat × Nat)} (hAd : A.dirty = D ++ [(2, 0, 32)])
    (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PC X fr) g st) (hw : (cx X).state = .written)
    (heq : (cx X).word = X.v) {S : SState} (hok : edgeOk2 [] A B 2 S [] = true)
    (hcov : D.all (covered [] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PX X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -, -, -⟩ := hA.p
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hput : X.d.s.put X.t X.v = s1 X :=
    ProverAsm.Model.Segments.SegMem.put_same' s1_slot hw heq
  have hstep : Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st'.data := by
    rw [hput]
    exact stepped_keep H.toHFrame (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (SA.rsp_at hA hg) hk (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) s1_seg_own
      fun _ _ ↦ trivial
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  exact ⟨_, at2_nextO (B := B) (P' := PX X fr) (H' := NoH) hA hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (cell_cov SA hAb (L := D) hcov hA fun a ha ↦ by
      rcases inLim_append.1 ha with h | h
      · rw [hAd] at h
        rcases inLim_append.1 h with h | h
        · exact .inl h
        · exact .inr h
      · obtain ⟨q, hq, -⟩ := h
        cases hq)
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-! ## The event -/

omit [Host] in
/-- **The not-own test** (`testb` of the flag's byte, ghost 34): zero exactly for an own cell. -/
theorem flag_eval [Kraken.Labels] {env : Env} (h : Flag X env.vars) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var 34) (.var 34)) (.lit 0)).eval env = X.d.s.own X.t := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.vars 34) (env.vars 34)) (BitVec.ofNat 64 0) = _
  have hm : ∀ x y : BitVec 64, BinOp.apply .and .W8 x y = ext .W8 (low .W8 x &&& low .W8 y) :=
    fun _ _ ↦ rfl
  have hl : low .W8 (env.vars 34) = if X.d.s.own X.t then 0#8 else 1#8 := h
  rw [hm, hl]
  cases X.d.s.own X.t <;> decide

omit [Host] in
/-- The events' words: capacity, pointer, length. -/
theorem ev_words [Kraken.Labels] {σ : RtState} {d : DataMem} {h : SegHdrs} {s : SegMem GPow}
    {tb : Option GPowHdr} (H : SegHeld σ d X.d.sa h s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb)
    {env : Env} (hb : env.base 1 = X.d.sa) (hd : env.mem0 = d) :
    (Sym.load 1 0 8).eval env = BitVec.ofNat 64 h.x.events.cap.toNat ∧
      (Sym.load 1 8 8).eval env = h.x.events.ptr ∧
      (Sym.load 1 16 8).eval env = BitVec.ofNat 64 s.seg.events.size ∧
      s.seg.events.size ≤ h.x.events.cap.toNat := by
  have hv := H.full.seg.events
  subst hd
  refine ⟨load_word hb (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv.1),
    ?_, load_word hb hv.2.2.1, hv.2.2.2⟩
  rw [load_word hb hv.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **An own cell: no event**, a leaf from `A` (the cell stored) at `B` (the old state's test). -/
theorem own_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os) (SB : Shape B [] os)
    (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PT X fr) g st) (hown : X.d.s.own X.t = true)
    {S : SState} (hok : edgeOk2 [] A B 2 S [] = true)
    (hcov : A.dirty.all (covered [] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PL X fr) st' := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hs3 : s3 X = s2 X := by unfold s3; simp only [hown, ↓reduceIte]
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  have hstep : Stepped X fr (s3 X) (fun _ ↦ (cx X).state ≠ .written ∧
      gOf [] (A.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state)) st'.data := by
    rw [hs3]
    exact stepped_keep H.toHFrame hst (SA.rsp_at hA hg) (hm.kept_ro hA.wf)
      (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) s2_seg_own fun _ h ↦ ⟨h.1, h.2.1⟩
  exact ⟨_, hA.next (B := B) (P' := PL X fr) (H' := NoH) hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

omit [Host] in
/-- `PG`'s facts, at a step whose tables `h2` hold the stored machine, the length ghost `g 38`. -/
theorem pg_facts {g g' : Nat → BitVec 64} (hT : (cx X).state ≠ .written ∧
    g 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧ Flag X g)
    (hown : X.d.s.own X.t = false)
    (h48 : g' 48 = g 48) {h2 : SegHdrs} (h38 : g' 38 = BitVec.ofNat 64 (s2 X).seg.events.size)
    (hlt : (s2 X).seg.events.size < h2.x.events.cap.toNat) :
    X.d.s.own X.t = false ∧ (cx X).state ≠ .written ∧
      g' 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
      g' 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
      (s2 X).seg.events.size < h2.x.events.cap.toNat :=
  ⟨hown, hT.1, h48.trans hT.2.1, h38, hlt⟩

/-- **Room for the event**, a leaf from `A` (the cell stored) at `B` (the events' `Vec` with
room), the length (`.load 1 16 8`) its new ghost 38. -/
theorem room_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os) (SB : Shape B [] os)
    (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PT X fr) g st) (hown : X.d.s.own X.t = false)
    {S : SState} {a38 : Sym} (h38 : a38 = .load 1 16 8)
    (hok : edgeOk2 [(38, a38)] A B 2 S [] = true)
    (hcov : A.dirty.all (covered [(38, a38)] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hroom : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (A.envAt k g st.data))
      ((Sym.load 1 0 8).eval (A.envAt k g st.data)) = false)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PG X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hT⟩ := hA.p
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa :=
    Env.base_eq (by rw [regions_eq (B := A) (rest := []) SA.rs hg]; rfl)
  obtain ⟨ecap, -, elen, hle⟩ := ev_words hs.held hb1 rfl
  have hlt : (s2 X).seg.events.size < h2.x.events.cap.toNat := by
    rw [elen, ecap, eq64_eval, decide_eq_false_iff_not] at hroom
    refine Nat.lt_of_le_of_ne hle fun he ↦ hroom (by rw [he])
  have hg' : Gh X (gOf [(38, a38)] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [38]) rfl (by decide))
  have h38' : gOf [(38, a38)] (A.envAt k g st.data) 38 =
      BitVec.ofNat 64 (s2 X).seg.events.size := by
    show a38.eval _ = _
    rw [h38, elen]
  have hstep := stepped_keep H.toHFrame (Q := fun h ↦ h = h2) (Q' := fun h ↦
      X.d.s.own X.t = false ∧ (cx X).state ≠ .written ∧
      gOf [(38, a38)] (A.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state) ∧
      gOf [(38, a38)] (A.envAt k g st.data) 38 = BitVec.ofNat 64 (s2 X).seg.events.size ∧
      (s2 X).seg.events.size < h.x.events.cap.toNat) ⟨σ2, h2, tb2, hs, rfl⟩
    (SA.rsp_at hA hg) (hm.kept_ro hA.wf)
    (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) s2_seg_own
    fun _ e ↦ by
      subst e
      exact pg_facts (g' := gOf [(38, a38)] (A.envAt k g st.data)) hT hown rfl h38' hlt
  exact ⟨_, hA.next (B := B) (P' := PG X fr) (H' := NoH) hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := [(38, a38)]) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

omit [Host] in
/-- **The full list of events in the frame's machine**: the leaf's test (length = capacity) in the model's terms. -/
theorem ev_full [Kraken.Labels] {σ : RtState} {d : DataMem} {h : SegHdrs} {s : SegMem GPow} {tb : Option GPowHdr}
    (H : SegHeld σ d X.d.sa h s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb) {env : Env} (hb : env.base 1 = X.d.sa) (hd : env.mem0 = d)
    (hfull : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval env) ((Sym.load 1 0 8).eval env) = true) :
    h.x.events.cap.toNat = s.seg.events.size := by
  obtain ⟨ecap, -, elen, hle⟩ := ev_words H hb hd
  have hc := h.x.events.cap.isLt
  rw [elen, ecap, eq64_eval, decide_eq_true_iff] at hfull
  have e := congrArg BitVec.toNat hfull
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc] at e
  exact e.symm

omit [Host] in
/-- A leaf's test that failed in its negated form. -/
theorem full_of {x : Bool} (h : (!x) = false) : x = true := by simpa using h

omit [Host] in
/-- The stored cell pushes no event. -/
theorem s2_events : (s2 X).seg.events.size = X.d.s.seg.events.size :=
  congrArg Array.size (((ProverAsm.Model.Segments.SegMem.setSlot_rest (s1 X) X.t (newCell X)).2.2.2.1).trans (ProverAsm.Model.Segments.SegMem.slot_events (s0 X) X.t))

/-- **The events' `Vec` full: `grow_one<Event>`**, a leaf from `A` (the cell stored) at the call
(RDI the events' `Vec`), the length its new ghost 38; at `B` after the call, or a stop entry.
`hfull`: the leaf's test. -/
theorem grow_leaf {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (hG : GrowOneE E
      ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 X.d.rt X.d.S) (H : LPre X fr os)
    {A B : Cut2} (SA : Shape A [] os) (hAb : A.born = []) (SB : Shape B [] os)
    (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PT X fr) g st) (hown : X.d.s.own X.t = false)
    {S : SState} {a38 : Sym} (h38 : a38 = .load 1 16 8)
    (hok : callOk2 [(38, a38)] [] [] A B 2 S limCall climSeg [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climSeg).all (covered [(38, a38)] [] A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hfull : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (A.envAt k g st.data)) ((Sym.load 1 0 8).eval (A.envAt k g st.data)) = true)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call ProverAsm.Statement.RawVec.eventGrowOneSym B.i)) :
    Eventually E.tr (fun st' ↦ AtP k X B (PG X fr) st' ∨ E.Stp st') st1 := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  obtain ⟨σ0, h0, tb0, hs0, hT⟩ := hst
  have hreg := regions_eq (k := k) (B := A) (rest := []) SA.rs hg (d := st.data)
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hrdi1 : reg st1.data .rdi = X.d.sa + BitVec.ofNat 64 SegVec.events.off := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    rfl
  have hfit := hI.room.eventsFit (n := 0) s2_events (ev_full hs0.held hb1 rfl hfull)
  have hS := growVec_seg .events hG
  have hg' : Gh X (gC [(38, a38)] [] [] (A.envAt k g st.data) st1.data) :=
    hg.overC H.ex (lookup_none (ks := [38]) rfl (by decide)) (fun q hq ↦ by cases hq)
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  refine (seg_call hF hI (B := B) (rest := []) H.toHFrame H.frIn (by rw [SA.rs, List.append_nil]) hAb
    SB.rs hBa H.osOk SB.bounds hA hg hdf
    (Q := fun h ↦ h = h0 ∧ _) ⟨σ0, h0, tb0, hs0, rfl, hT⟩ (SA.rsp_at hA hg)
    s2_seg_own hm hpc rfl hok hlim hcov hrsp
    (Pc := fun σ2 h2 tb2 m ↦ (SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 (s2 X) X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh tb2 m ∧ reg m .rdi = X.d.sa + BitVec.ofNat 64 SegVec.events.off) ∧ GrowIn E σ2 X.d.S SegVec.events.size (SegVec.events.hdr h2.x) m)
    (Qc := fun σ2 h2 tb2 m m' ↦ SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 (s2 X) X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh tb2 (s2 X) (fun _ ↦ False) (fun h' _ ↦ GrownVec .events h2 (s2 X).seg h') m m')
    (P' := PG X fr)
    (fun σ2 h2 tb2 m hm' ↦ hS σ2 X.d.sa h2 (s2 X) X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 m hm')
    (fun σ2 h2 tb2 hq _ hpre hr ↦ ⟨⟨hpre, hrdi1⟩, hI.growIn hnwS hr .events hrdi1 hpre.toSegOn hs0.g (hq.1 ▸ hfit)⟩) ?_).monoR fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  rintro σ2 h2 tb2 d2 ⟨rfl, -⟩ hq
  refine ⟨s2 X, _, hq, fun σ3 h3 tb3 hs3 hret hdf2 ↦ ⟨hg', SB.fresh, hg', hdf2,
    σ3, h3, tb3, hs3, ?_⟩⟩
  obtain ⟨y, rfl, -, hlty⟩ := hret
  obtain ⟨-, -, elen, -⟩ := ev_words hs0.held hb1 rfl
  refine pg_facts (g' := gC [(38, a38)] [] [] (A.envAt k g st.data) d2)
    (h2 := SegVec.events.setHdr h2 y) hT hown rfl ?_ hlty
  show a38.eval _ = _
  rw [h38, elen]

/-- **Back from `grow_one`**: a leaf from `A` at `B`, nothing written. -/
theorem gret_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os) (SB : Shape B [] os)
    (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PG X fr) g st) {S : SState}
    (hok : edgeOk2 [] A B 2 S [] = true) (hcov : A.dirty.all (covered [] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PG X fr) st' := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  exact ⟨_, hA.next (B := B) (P' := PG X fr) (H' := NoH) hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, stepped_keep H.toHFrame hst (SA.rsp_at hA hg) (hm.kept_ro hA.wf)
      (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) s2_seg_own fun _ h ↦ h⟩⟩

/-- **The event's place**: a leaf from `A` (the events' `Vec` with room) at `B` (region 2 the new
event's 32 bytes in the events' block, ghost 23, born), the events' pointer (`.load 1 8 8`) its
new ghost 39. -/
theorem evSlot_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os)
    (SB : Shape B [(23, 32)] os)
    (hBa : B.aliases = [(mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5)), 2, 0)])
    (hBb : B.born = [2]) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PG X fr) g st) {S : SState} {a39 aof : Sym}
    (ha39 : a39 = .load 1 8 8) (haof : aof = .bin .shl .W64 (.var 38) (.lit 5))
    (hok : edgeOk2 [(23, mkAdd64 a39 aof), (39, a39)] A B 2 S [] = true)
    (hcov : A.dirty.all (covered [(23, mkAdd64 a39 aof), (39, a39)] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PV X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hw, h48, h38, hlt⟩ := hA.p
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa :=
    Env.base_eq (by rw [regions_eq (B := A) (rest := []) SA.rs hg]; rfl)
  obtain ⟨-, eptr, -, -⟩ := ev_words hs.held hb1 rfl
  have hblk := Arith.Put.events_block hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hs.held.disj.1 _ (mem_segRegions hblk)
  have hoff : 32 * (s2 X).seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hsz : 32 * (s2 X).seg.events.size < 2 ^ 64 := by
    unfold NoWrap at hnwB; omega
  have hshl : BinOp.apply .shl .W64 (g 38) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * (s2 X).seg.events.size) := by
    rw [h38]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_shiftLeft,
      shiftCount, shiftMask]
    rw [show (BitVec.setWidth 8 (BitVec.ofNat 64 5)).toNat &&& 63 = 5 from rfl,
      toNat_ofNat_lt (by omega), toNat_ofNat_lt hsz, Nat.shiftLeft_eq]
    omega
  have h39 : gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 39 =
      h2.x.events.ptr := by
    show a39.eval _ = _
    rw [ha39, eptr]
  have h23 : gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 23 =
      h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size) := by
    show (mkAdd64 a39 aof).eval _ = _
    rw [eval_mkAdd64, ha39, haof, eptr]
    show _ + BinOp.apply .shl .W64 (g 38) (BitVec.ofNat 64 5) = _
    rw [hshl]
  have hg' : Gh X (gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [23, 39]) rfl (by decide))
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hF := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
  have hfr : Fresh2 X.d.m0 st'.data (Out X.d) B
      (gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data)) 2 := by
    refine fresh3 (B := B) (j := 23) (n := 32) SB.rs hg' ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by rw [hBb]; exact List.mem_singleton_self 2) h) ?_
    all_goals rw [h23]
    · exact fun i hi ↦ hk _ (mapped_sub (hs.held.live _ hblk).2.1 hoff i hi)
    · exact noWrap_sub hnwB hoff (by decide)
    · exact apart_sub hnwB hoff (by decide) (apart_symm (hF.seg _ (mem_segRegions hblk)))
    · exact apart_sub hnwB hoff (by decide)
        (apart_symm ((List.pairwise_cons.1 hs.held.disj.2).1
          (h2.x.events.ptr, 32 * h2.x.events.cap.toNat) (by simp [hblk])))
    · intro _ i hi
      exact (blocks_out hs ⟨_, hblk, inRange_sub hnwB hoff (inRange_add hi)⟩).imp_right
        Option.isNone_iff_eq_none.mp
  have hstep := stepped_keep H.toHFrame (Q := fun h ↦ h = h2) (Q' := fun h ↦
      X.d.s.own X.t = false ∧ (cx X).state ≠ .written ∧
      gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 48 =
        BitVec.ofNat 64 (stateCode (cx X).state) ∧
      gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 38 =
        BitVec.ofNat 64 (s2 X).seg.events.size ∧
      (s2 X).seg.events.size < h.x.events.cap.toNat ∧
      gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 39 = h.x.events.ptr ∧
      gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 23 =
        h.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size))
    ⟨σ2, h2, tb2, hs, rfl⟩ (SA.rsp_at hA hg) hk
    (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) s2_seg_own
    fun _ e ↦ by subst e; exact ⟨hown, hw, h48, h38, hlt, h39, h23⟩
  refine ⟨_, hA.next (B := B) (P' := PV X fr) (H' := NoH) hm hpc hok hfr ?_ (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := [(23, mkAdd64 a39 aof), (39, a39)]) (ex := [])
      (fun _ _ ↦ rfl) hcov (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩
  intro q hq'
  rw [hBa, List.mem_singleton] at hq'
  subst hq'
  show (mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))).eval _ = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := B) (j := 23) (n := 32) SB.rs, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero, eval_mkAdd64]
  show gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 39 +
    BinOp.apply .shl .W64 (gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 38)
      (BitVec.ofNat 64 5) = _
  rw [h39, h23, show gOf [(23, mkAdd64 a39 aof), (39, a39)] (A.envAt k g st.data) 38 = g 38 from rfl,
    hshl]

/-- **The event pushed**: a leaf from `A` (the new event's slot, born) at `B` (the old state's
test): the walk writes the event `Put(t, v)` (its lanes `l0`, `l1`, `l2`) and the length plus
one. -/
theorem push_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(23, 32)] os)
    (hAb : A.born = [2]) (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PV X fr) g st) {S : SState}
    {l0 l1 l2 : Sym} (hok : edgeOk2 [] A B 2 S [(1, 16, 24), (2, 0, 32)] = true)
    (hcov : (A.dirty ++ [(1, 16, 24)]).all (covered [] [] A B) = true)
    (p0 : ∀ i < 8, findWrite 1 (16 + i) S.mem = some (.bin .add .W64 (.var 38) (.lit 1), i))
    (p1 : ∀ i < 4, findWrite 2 (0 + i) S.mem = some (.lit 0, i))
    (p2 : ∀ i < 4, findWrite 2 (4 + i) S.mem = some (.un .trunc .W32 (.var 33), i))
    (p3 : ∀ i < 8, findWrite 2 (8 + i) S.mem = some (l0, i))
    (p4 : ∀ i < 8, findWrite 2 (16 + i) S.mem = some (l1, i))
    (p5 : ∀ i < 8, findWrite 2 (24 + i) S.mem = some (l2, i))
    (hl0 : LaneSym X X.v.c0.lane l0) (hl1 : LaneSym X X.v.c1.lane l1)
    (hl2 : LaneSym X X.v.c2.lane l2)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PL X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hw, h48, h38, hlt, h39, h23⟩ := hA.p
  have hc : X.t < 2 ^ 28 := H.tlt
  have hreg := regions_eq (k := k) (B := A) (rest := [(23, 32)]) SA.rs hg (d := st.data)
  have hb1 : (A.envAt k g st.data).regions[1]? = some (X.d.sa, 272) := by rw [hreg]; rfl
  have hb2 : (A.envAt k g st.data).regions[2]? = some (g 23, 32) := by rw [hreg]; rfl
  have hblk := Arith.Put.events_block hlt
  have hnwB : NoWrap h2.x.events.ptr (32 * h2.x.events.cap.toNat) :=
    hs.held.disj.1 _ (mem_segRegions hblk)
  have hsz : 32 * (s2 X).seg.events.size + 32 ≤ 32 * h2.x.events.cap.toNat := by omega
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hnw23 : NoWrap (g 23) 32 := hA.wf.noWrap 2 (g 23) 32 hb2
  have hwY : SameOutside st.data.dmem st'.data.dmem (fun p ↦ InRange (X.d.sa + 16#64) 8 p ∨
      InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) 32 p) :=
    fun p hp ↦ hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok) p fun h ↦ hp (by
      obtain ⟨q, hq, b, sz, hb, h1, h2'⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl (inLim_range hb1 hnwS (by decide)
          ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2'⟩)
      · refine .inr ?_
        rw [← h23]
        have := inLim_range (r := 2) (lo := 0) (hi := 32) hb2 hnw23 le_rfl
          ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2'⟩
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
  have hlen : WordAt st'.data.dmem (X.d.sa + 16#64) 8 ((s2 X).seg.events.size + 1) := by
    refine wordAt_of_write hm hb1 (o := 16) (n := 8) (by decide) p0 ?_
    show (BinOp.apply .add .W64 (g 38) (BitVec.ofNat 64 1)).toNat % 2 ^ 64 = _
    have hl : (s2 X).seg.events.size + 1 < 2 ^ 64 := by unfold NoWrap at hnwB; omega
    rw [h38, Nat.mod_eq_of_lt (BitVec.isLt _)]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add]
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), Nat.mod_eq_of_lt hl]
  have he : EventAt st'.data.dmem
      (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) (.put X.t X.v) := by
    rw [← h23]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := wordAt_of_write hm hb2 (o := 0) (n := 4) (by decide) p1 (x := 0) rfl
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · refine wordAt_of_write hm hb2 (o := 4) (n := 4) (by decide) p2 ?_
      show (UnOp.apply .trunc .W32 (g 33)).toNat % 2 ^ 32 = X.t
      rw [hg.t]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
      rw [toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · exact wordAt_of_write hm hb2 (o := 8) (n := 8) (by decide) p3 (hl0 (A.envAt k g st.data) hg)
    · exact wordAt_of_write hm hb2 (o := 16) (n := 8) (by decide) p4
        (hl1 (A.envAt k g st.data) hg)
    · exact wordAt_of_write hm hb2 (o := 24) (n := 8) (by decide) p5
        (hl2 (A.envAt k g st.data) hg)
  have hs3 : s3 X = (s2 X).event (.put X.t X.v) := by
    unfold s3; rw [hown]; rfl
  have hY : ∀ p, (InRange (X.d.sa + 16#64) 8 p ∨
      InRange (h2.x.events.ptr + BitVec.ofNat 64 (32 * (s2 X).seg.events.size)) 32 p) →
      ∃ r ∈ segRegions X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg h2 X.d.gh (s2 X).mem.g,
        InRange r.1 r.2 p ∧ (InRange X.d.sa segBytes p ∨ InRegions h2.blocks p) := by
    rintro p (hp | hp)
    · have := inRange_of_off hnwS (o := 16) (k := 8) (by decide) hp
      exact ⟨_, List.mem_cons_self, this, .inl this⟩
    · have := inRange_sub hnwB hsz hp
      exact ⟨_, mem_segRegions hblk, this, .inr ⟨_, hblk, this⟩⟩
  have hstep : Stepped X fr (s3 X) (fun _ ↦ (cx X).state ≠ .written ∧
      gOf [] (A.envAt k g st.data) 48 = BitVec.ofNat 64 (stateCode (cx X).state)) st'.data := by
    rw [hs3]
    refine stepped_write' H.toHFrame (Q := fun h ↦ h = h2) ⟨σ2, h2, tb2, hs, rfl⟩
      (SA.rsp_at hA hg) hk hwY ?_ rfl s2_seg_own
      (fun p hp ↦ by
        obtain ⟨r, hr, hin, -⟩ := hY p hp; exact hs.held.isSome_of_regions ⟨r, hr, hin⟩)
    intro σ3 h3 tb3 hs3' e
    subst e
    refine ⟨fun p hp ↦ .inl ?_, fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_, h3, rfl, fun _ h ↦ h,
      hs3'.held.event hk hlt (fun p _ h1 h2' ↦ hwY p fun h ↦ h.elim h1 h2') hlen he, hw, h48⟩
    · obtain ⟨-, -, -, h⟩ := hY p hp
      exact h.elim (fun h ↦ .inl h) fun h ↦ .inr (.inl h)
    · obtain ⟨r, hr, hin, -⟩ := hY p hp
      exact hs3'.held.notOwned p ⟨r, hr, hin⟩
    · obtain ⟨r, hr, hin, -⟩ := hY _ hp
      exact hs3'.held.got r hr l hl i hi hin
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  refine ⟨_, at2_nextO (B := B) (P' := PL X fr) (H' := NoH) hA hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg') ?_
    ⟨hg', hm.df.trans hdf, hstep⟩⟩
  rintro a (ha | ha)
  · obtain ⟨q, hq, b, sz, hb, h1, h2'⟩ := ha
    have hq' : q ∈ A.dirty ++ [(1, 16, 24)] ∨ q = (2, 0, 32) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      tauto
    rcases hq' with hq' | rfl
    · exact .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
        ⟨q, hq', b, sz, hb, h1, h2'⟩)
    · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (.inr (born_out hA (r := 2) (by rw [hAb]; exact List.mem_singleton_self 2) hb2
        (by omega) h2'))
  · exact ha.elim

/-! ## `spread` and `put` done -/

/-- **Room after the store and its event.** -/
theorem s3_room {E : RunCfg} (H : LPre X fr os) (hr : Room E X.d.s 1 1) (hw : (cx X).state ≠ .written) : Room E (s3 X) 1 1 :=
  hr.uses (ProverAsm.Model.Segments.Uses.stored X.d.s H.tlt X.v hw)

omit [Host] in
theorem s3_seg_own : (s3 X).seg.own = X.d.s.seg.own := by
  unfold s3; split
  · exact s2_seg_own
  · exact s2_seg_own

/-- **`put` done** at `B`, a leaf from `A` that writes nothing, the machine at `A` stepped to
`put`'s. -/
theorem keep_leaf (H : LPre X fr os) {A B : Cut2} (SA : Shape A [] os) (SB : Shape B [] os)
    (hBa : B.aliases = []) {s' : SegMem GPow} (hput : X.d.s.put X.t X.v = s')
    (ho : s'.seg.own = X.d.s.seg.own)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st)
    (hP : P g st.data → PF X fr s' (fun _ ↦ True) g st.data)
    {S : SState} (hok : edgeOk2 [] A B 2 S [] = true)
    (hcov : A.dirty.all (covered [] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PX X fr) st' := by
  obtain ⟨hg, hdf, hst⟩ := hP hA.p
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  have hstep : Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st'.data := by
    rw [hput]
    exact stepped_keep H.toHFrame hst (SA.rsp_at hA hg) (hm.kept_ro hA.wf)
      (same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok)) ho fun _ h ↦ h
  exact ⟨_, hA.next (B := B) (P' := PX X fr) (H' := NoH) hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **The word in the frame from `vo`** (a cut's words `valAt vo`): `v`. -/
theorem val_word {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest) {vo : Nat}
    (hv : ∀ w ∈ valAt vo, w ∈ B.words) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH B P g st)
    (hg : Gh X g) : WordE st.data.dmem (X.d.R + BitVec.ofNat 64 vo) X.v := by
  have hb0 := (base_rs (k := k) (g := g) (d := st.data) hrs).1
  rw [hg.base] at hb0
  have hx : ∀ (j : Nat) (x : UInt64), g j = x.toBitVec →
      ((Sym.var j).eval (B.envAt k g st.data)).toNat = x.toNat := fun j x h ↦ by
    show (g j).toNat = _; rw [h]; rfl
  have w : ∀ (o j : Nat) (x : UInt64), ⟨0, o, 8, .var j⟩ ∈ valAt vo → g j = x.toBitVec →
      WordAt st.data.dmem (X.d.R - 8#64 + BitVec.ofNat 64 o) 8 x.toNat := fun o j x hw h ↦ by
    have := cut_word hA (hv _ hw) (hx j x h) (by have := x.toBitVec.isLt; exact this)
    rwa [hb0] at this
  refine ⟨?_, ?_, ?_⟩
  · have := w (vo + 8) 30 _ (by simp [valAt]) hg.v0
    rwa [FrameAddress.sub8_add _ (vo + 8) (by omega), Nat.add_sub_cancel] at this
  · have := w (vo + 16) 31 _ (by simp [valAt]) hg.v1
    rwa [FrameAddress.sub8_add _ (vo + 16) (by omega), show vo + 16 - 8 = vo + 8 by omega,
      BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have := w (vo + 24) 32 _ (by simp [valAt]) hg.v2
    rwa [FrameAddress.sub8_add _ (vo + 24) (by omega), show vo + 24 - 8 = vo + 16 by omega,
      BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- **A linked cell: `Segment::spread`**, a leaf from `A` (the old state's test; the word in the
frame from `vo`) at the call (RDI the segment, ESI `t`, RDX the word), to `B` after the call, or
a stop entry. -/
theorem spread_leaf {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hSp : SpreadE E X.d.rt X.d.S) (H : LPre X fr os) {A B : Cut2}
    (SA : Shape A [] os) (hAb : A.born = []) (SB : Shape B [] os) (hBa : B.aliases = [])
    {vo : Nat} (hvo : vo + 24 ≤ 2800) (hval : ∀ w ∈ valAt vo, w ∈ A.words)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PL X fr) g st) (hlk : (cx X).state = .linked)
    {S : SState} (hok : callOk2 [] [] [] A B 2 S limCall climSeg [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climSeg).all (covered [] [] A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    (hrsi : S.reg .rsi = some (.un .trunc .W32 (.var 33)))
    (hrdx : S.reg .rdx = some (.ptr 0 ((vo : Int) + 8)))
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call spreadLabel B.i)) :
    Eventually E.tr (fun st' ↦ AtP k X B (PX X fr) st' ∨ E.Stp st') st1 := by
  obtain ⟨hg, hdf, σ0, h0, tb0, hs0, hw, -⟩ := hA.p
  have hc : X.t < 2 ^ 28 := H.tlt
  have hreg := regions_eq (k := k) (B := A) (rest := []) SA.rs hg (d := st.data)
  have hb0 : (A.envAt k g st.data).base 0 = X.d.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (A.envAt k g st.data).base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hrdi1 : reg st1.data .rdi = X.d.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have hrsi1 : u32Arg st1.data .rsi = X.t := by
    show ((st1.data.regs.get64 .rsi).setWidth 32).toNat = _
    rw [hm.regs .rsi _ hrsi,
      trunc_eval (e := .var 33) (env := A.envAt k g st.data) hg.t (by omega),
      BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hrdx1 : reg st1.data .rdx = X.d.R + BitVec.ofNat 64 vo := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ hrdx]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((vo : Int) + 8) = _
    rw [hb0, show ((vo : Int) + 8) = ((vo + 8 : Nat) : Int) by omega, BitVec.ofInt_natCast,
      FrameAddress.sub8_add _ (vo + 8) (by omega), Nat.add_sub_cancel]
  have hfs := FrameAddress.frame_sub H.toHFrame (j := vo + 8) (n := 24) (by omega)
    (by simp only [frameRegBytes]; omega) (by decide)
  rw [Nat.add_sub_cancel] at hfs
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  have hval1 : WordE st1.data.dmem (X.d.R + BitVec.ofNat 64 vo) X.v := by
    have hv0 := val_word (B := A) (rest := []) SA.rs hval hA hg
    have hag : ∀ o < 24, st1.data.dmem.get? (X.d.R + BitVec.ofNat 64 vo + BitVec.ofNat 64 o) =
        st.data.dmem.get? (X.d.R + BitVec.ofNat 64 vo + BitVec.ofNat 64 o) := fun o ho ↦ by
      refine hm.sameOutside_within hA.wf hlim _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
      simp only [limCall, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      have e8 : (X.d.R - 8#64).toNat = X.d.R.toNat - 8 :=
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      have e : (X.d.R + BitVec.ofNat 64 vo).toNat = X.d.R.toNat - 8 + (vo + 8) := hfs.2.1
      have hnw : (X.d.R + BitVec.ofNat 64 vo).toNat + 24 ≤ 2 ^ 64 := hfs.1
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e] at h2
      omega
    exact ⟨WordAt.of_agree hv0.1 fun i hi ↦ hag i (by omega),
      WordAt.of_agree hv0.2.1 fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hag (8 + i) (by omega),
      WordAt.of_agree hv0.2.2 fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hag (16 + i) (by omega)⟩
  have hput : X.d.s.put X.t X.v = (s3 X).spread X.t X.v := by rw [put_s3 hw]; simp [hlk]
  have hg' : Gh X (gC [] [] [] (A.envAt k g st.data) st1.data) :=
    hg.overC H.ex (lookup_none (ks := []) rfl (by decide)) (fun q hq ↦ by cases hq)
  have hS := fun σ2 h2 tb2 ↦ hSp σ2 h2 (s3 X) X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 X.v
  refine (seg_call hF hI (B := B) (rest := []) H.toHFrame H.frIn (by rw [SA.rs, List.append_nil]) hAb
    SB.rs hBa H.osOk SB.bounds hA hg hdf (Q := fun h ↦ h = h0) ⟨σ0, h0, tb0, hs0, rfl⟩
    (SA.rsp_at hA hg) s3_seg_own hm hpc rfl hok hlim hcov hrsp
    (Pc := fun σ2 h2 tb2 m ↦ (SegCallPre X.d.rt X.d.S σ2 (reg m .rdi) h2 (s3 X) X.d.pg X.d.pgt
      X.d.ga X.d.n X.d.gh tb2 m ∧ SpreadArgs σ2 m X.d.S (reg m .rdi) X.d.ga X.d.pgt X.d.n X.d.pg h2
        (s3 X) X.d.gh tb2 X.v) ∧ SegIn E X.d.S (reg m .rdi) h2 (s3 X) X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh m ∧
        Reads E (InRange (reg m .rdx) 24) ∧ Room E (s3 X) 1 1)
    (Qc := fun σ2 h2 tb2 m m' ↦ SegCallPost X.d.rt X.d.S σ2 (reg m .rdi) h2 (s3 X) X.d.pg X.d.pgt
      X.d.ga X.d.n X.d.gh tb2 ((s3 X).spread (u32Arg m .rsi) X.v) (fun _ ↦ False)
      (fun _ _ ↦ True) m m')
    (P' := PX X fr) (fun σ2 h2 tb2 m hm' ↦ hS σ2 h2 tb2 m hm') ?_ ?_).monoR
    fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  · rintro σ2 h2 tb2 rfl hFr hpre hr1
    refine ⟨⟨by rw [hrdi1]; exact hpre, by
      rw [hrdi1]
      exact .of_frame (j := vo + 8) hFr hpre hr1 (by omega) (by omega)
        (by rw [hrdx1, FrameAddress.sub8_add _ (vo + 8) (by omega), Nat.add_sub_cancel])
        (by rw [hrdx1]; exact hval1) (ownPaged_of_own H.toHFrame.ownPaged s3_seg_own)⟩,
      by rw [hrdi1]; exact hI.segIn hr1 s3_seg_own s3_ranges.reads hs0.g hs0.empty, fun d q hq ↦ ?_, s3_room H hI.room hw⟩
    rw [hrdx1] at hq
    exact (hR.stk d q (hI.frame q (hfs.2.2 q hq))).1
  · rintro σ2 h2 tb2 d2 rfl hq
    refine ⟨(s3 X).spread X.t X.v, fun _ _ ↦ True, ?_, fun σ3 h3 tb3 hs3 _ hdf2 ↦
      ⟨hg', SB.fresh, hg', hdf2, σ3, h3, tb3, by rw [hput]; exact hs3, trivial⟩⟩
    have := hq
    simp only [hrdi1, hrsi1] at this
    exact this

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
