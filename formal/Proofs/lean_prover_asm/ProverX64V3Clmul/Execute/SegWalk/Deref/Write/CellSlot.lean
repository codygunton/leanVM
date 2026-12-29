module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.CellEv
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Start
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.LeavesL
public import ProverX64V3Clmul.Execute.SegWalk.GetKit.Leaves
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Cell`'s slot of `a2`

`Cell`'s prologue re-bases at `.LBB520_1072` (6622, `sl2`): a piece of the kit's convention
(`cellX`) from the machine there, its cell `a2`, its own ghosts `a3` and `a2`'s 8 bytes
(`putEx`). The slot of `a2` (`w2`): an own cell's page slot (`pg2`, `pgCell_leaf`) or
`Segment::over` (`ov2`, `over_leafL`, `cell_move`), the cell (`c2`), its word and state read
(`GetKit.cell_leaf`) at directive 7005 (`rd2`).

- `mid_step`: `Mid` across a piece's step to a cut;
- `SlotIn`: a slot's entry facts; `sl2_at`: the entry is at `sl2`;
- `slot2`: from `sl2` to `rd2` (`Rd2`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP LPre Shape Stepped ExOk PPb PCb
  gE retOk_of)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)

@[expose] public section

/-- **A re-based piece of `Cell`**: the handler's context at `m` (runtime `σ'`, tables `h'`,
machine `s'`, `TABLE` `tb'`), the cell `t`, the own ghosts `ex`. -/
def cellX (c : OpCtx) (σ' : RtState) (h' : SegHdrs) (s' : SegMem GPow) (tb' : Option GPowHdr)
    (m : MachineData) (t : Nat) (ex : List (Nat × BitVec 64)) : PCtx :=
  ⟨c.toHCtx.at σ' h' s' tb' m, t, (s'.slot t).1.word, ex⟩

/-- The frame range the slot of `a2` writes: its word at `528(%rsp)`. -/
def fr2 : List (Nat × Nat) := [(528, 24)]

/-- **A slot's entry**, at the piece's machine: RDI the segment, ESI `a2`'s 8 bytes, R9 `a3`, ECX
and EDX the first own range; the segment at `0(%rsp)`, `a2`'s 8 bytes at `32`, `a3` at `24` and
`48`. -/
structure SlotIn (d : HCtx) (a3 v32 : Nat) : Prop where
  rdi : reg d.m0 .rdi = d.sa
  rsi : reg d.m0 .rsi = BitVec.ofNat 64 v32
  r9 : reg d.m0 .r9 = BitVec.ofNat 64 a3
  own : OwnRegs d.s.seg.own d.m0
  segW : WordAt d.m0.dmem d.R 8 d.sa.toNat
  a2W8 : WordAt d.m0.dmem (d.R + 32#64) 8 v32
  a3W : WordAt d.m0.dmem (d.R + 24#64) 8 a3
  a3W48 : WordAt d.m0.dmem (d.R + 48#64) 8 a3

/-- `a2`'s first own range test as `w2` computes it. -/
def rng2 : SBool :=
  rngF (.reg .rax) (.reg .r8) (.un (.bytes 0 4) .W64 (.var 40)) (.var 63)
    (.un (.bytes 0 4) .W64 (.var 41))

/-- **At directive 7005**: `a2`'s slot's word and state read (ghosts `24` to `27`), ECX and EDX
the first own range. -/
def Rd2 [Host] (k : Nat) (X : PCtx) (st : MachineState) : Prop :=
  (∃ g, At2 k X.d.m0 8 (Out X.d) NoH rd2
    (fun g m ↦ PF X fr2 (X.d.s.slot X.t).2 (fun _ ↦ True) g m ∧ GetKit.OW X g) g st ∧
    g 27 = BitVec.ofNat 64 (stateCode (X.d.s.slot X.t).1.state)) ∧
  OwnRegs X.d.s.seg.own st.data

end

public section

variable [Host] {E : RunCfg} {k : Nat}

/-! ## The cuts' facts -/

omit [Host] in
theorem r15_cells : pre2.S.reg .r15 = some (.var 15) ∧ rd2.S.reg .r15 = some (.var 15) ∧
    (∀ i ∈ [7133, 7153, 7194], (tailCut i).S.reg .r15 = some (.var 15)) ∧
    pre2.dirty.all DirtyOk = true ∧ rd2.dirty.all DirtyOk = true ∧
    (∀ i ∈ [7133, 7153, 7194], (tailCut i).dirty.all DirtyOk = true) := by
  decide +kernel

omit [Host] in
theorem keeps_cellS1 (s : SegMem GPow) (a2 a3 : Nat) : WriteKeeps s (cellS1 s a2 a3) := by
  unfold cellS1
  split
  · exact keeps_event s _
  · exact WriteKeeps.refl s

omit [Host] in
theorem exOk_putEx {X : PCtx} {a3 v32 : Nat} (hex : X.ex = putEx a3 v32) : ExOk X :=
  fun p hp ↦ by
    rw [hex] at hp ⊢
    simp only [putEx, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by simp, rfl⟩

omit [Host] in
/-- A `u32` truncation of a number. -/
theorem trunc_val [Kraken.Labels] {env : Env} {e : Sym} {x : Nat}
    (h : e.eval env = BitVec.ofNat 64 x) :
    (Sym.un .trunc .W32 e).eval env = BitVec.ofNat 64 (x % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (e.eval env)).toNat = _
  rw [h, trunc_ofNat, toNat_ofNat_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]

omit [Host] in
/-- A state's byte, zero-extended. -/
theorem zext_state (cs : ProverAsm.Model.Execute.CellState) :
    UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (stateCode cs)) =
      BitVec.ofNat 64 (stateCode cs) := by
  cases cs <;> rfl

omit [Host] in
/-- A `u32` shifted right by 16. -/
theorem shr16_val [Kraken.Labels] {env : Env} {c : Sym} {t : Nat} (hc : Lo32 env c t)
    (ht : t < 2 ^ 32) :
    (Sym.bin .shr .W32 c (.lit 16)).eval env = BitVec.ofNat 64 (t / 65536) := by
  apply BitVec.eq_of_toNat_eq
  have h16 : shiftCount .W32 (BitVec.ofNat 64 16) = 16 := rfl
  have hc' : low .W32 (c.eval env) = BitVec.ofNat 32 t := hc
  show (BinOp.apply .shr .W32 (c.eval env) (BitVec.ofNat 64 16)).toNat = _
  simp only [BinOp.apply, h16, ext, hc']
  rw [BitVec.toNat_setWidth, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht,
    toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## `Mid` across a piece's step -/

/-- **`Mid` after a piece's step to a cut**: the piece re-based at `m1` (`Mid` there with its
step's witnesses), its frame ranges below `1152`, the cut over the frame and the segment with
RSP `R`, R15 kept and `DirtyOk` dirty ranges; the machine `s'` keeping what `Mid` needs. -/
theorem mid_step {c : OpCtx} {s1 : SegMem GPow} {m1 : MachineData} (M : Mid c s1 m1)
    {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ1 h1 s1 tb1 c.m0 m1)
    (hra : RowsAt σ1 m1.dmem c.R s1.seg c.rs)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 m1)
    (hF : FrameOk σ1 m1.dmem c.R c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1)
    (hlk : ∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]) (hro : Arith.RowsOff c h1 s1 tb1)
    {X : PCtx} (hX : X.d = c.toHCtx.at σ1 h1 s1 tb1 m1) {fr : List (Nat × Nat)}
    (hfr : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 1152) {B : Cut2} {rest : List (Nat × Nat)}
    (hrs : B.rs = PutKit.rs ++ rest) (hrsp : B.S.reg .rsp = some (.ptr 0 8))
    (hr15 : B.S.reg .r15 = some (.var 15)) (hd : B.dirty.all DirtyOk = true)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH B P g st) (hg : Gh X g) (hdf : st.data.df = false)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} (hst : Stepped X fr s' Q st.data)
    (K : WriteKeeps s1 s') (C : SegMem.SameCore s1 s') : Mid c s' st.data := by
  obtain ⟨d, t, v, ex⟩ := X
  dsimp only at hX
  subst hX
  have HX : HFrame (c.toHCtx.at σ1 h1 s1 tb1 m1) :=
    ⟨M.rsp, hOn, M.align, hF, hlk, ownPaged_of_own M.ownPaged M.own⟩
  obtain ⟨σ2, h2, tb2, hs, -⟩ := hst
  have hrsp' : rspOf st.data = c.R := PutKit.cut_rsp hrs hrsp hA hg
  have hr15' : reg st.data .r15 = reg m1 .r15 := by
    show st.data.regs.get64 .r15 = _
    rw [hA.m.regs .r15 _ hr15]
    exact hA.fixed.regs .r15
  have hfrIn : PutKit.FrIn ⟨c.toHCtx.at σ1 h1 s1 tb1 m1, t, v, ex⟩ fr :=
    PutKit.frIn_of HX fun q hq ↦ ⟨(hfr q hq).1, by have := (hfr q hq).2; omega⟩
  exact M.of_step hs0 hra hOn hF hlk hro hs
    (fun p hp ↦ wp_mid HX rfl rfl M.entry.1 hfr hp)
    (fun p hp ↦ PutKit.WP_ro HX hfrIn hp) K.own C.1 (M.cache.core C) K.rows (K.nbump.trans M.nbump)
    (fun k' ↦ by rw [K.counts k']; exact M.fit k') hrsp' hdf hr15'
    (keep_at HX rfl hrs hA hg hd)

/-! ## The slot's entry -/

variable {X : PCtx} {a3 v32 : Nat}

/-- **A slot's entry is at `sl2`.** -/
theorem sl2_at (HX : HFrame X.d) (hex : X.ex = putEx a3 v32) (ha3 : a3 < 2 ^ 28)
    (hdf : X.d.m0.df = false) (I : SlotIn X.d a3 v32) :
    At2 k X.d.m0 8 (Out X.d) NoH sl2 (PF X fr2 X.d.s fun _ ↦ True) (gE X)
      ⟨X.d.m0, Host.addrOf (k + sl2.i)⟩ := by
  have hg : Gh X (gE X) := PutKit.gE_gh HX (exOk_putEx hex)
  have g56 : gE X 56 = BitVec.ofNat 64 a3 := hg.ex (56, BitVec.ofNat 64 a3) (by rw [hex]; simp [putEx])
  have g63 : gE X 63 = BitVec.ofNat 64 v32 := hg.ex (63, BitVec.ofNat 64 v32) (by rw [hex]; simp [putEx])
  obtain ⟨b0, b1⟩ := PutKit.base_rs (k := k) (B := sl2) (rest := []) rfl (g := gE X)
    (d := X.d.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  obtain ⟨o0, o1, o2, o3⟩ := PutKit.own_lt HX
  have hv : v32 < 2 ^ 64 := by have := FrameAddress.wordAt_lt I.a2W8; simpa using this
  have hn : X.d.n < 2 ^ 64 := by
    have := FrameAddress.wordAt_lt HX.on.held.full.pages.2; simpa using this
  have hS := HX.on.held.full
  refine PutKit.at_start HX (exOk_putEx hex) rfl rfl rfl rfl rfl hdf (os := cellOs) rfl (by decide)
    (fun p hp ↦ ?_) (fun w hw ↦ ?_)
  · simp only [sl2, mkC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf X.d.m0 = (sl2.envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, HX.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show X.d.m0.regs.get64 .rdi = (sl2.envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact I.rdi
    · show X.d.m0.regs.get64 .rsi = gE X 63
      rw [g63]; exact I.rsi
    · show X.d.m0.regs.get64 .rcx =
        (Sym.un (.bytes 0 4) .W64 (.var 40)).eval (sl2.envAt k (gE X) X.d.m0)
      rw [Arith.Put.u32v_eval (show (sl2.envAt k (gE X) X.d.m0).vars 40 = _ from hg.own0) o0]
      exact I.own.1
    · show X.d.m0.regs.get64 .rdx =
        (Sym.un (.bytes 0 4) .W64 (.var 41)).eval (sl2.envAt k (gE X) X.d.m0)
      rw [Arith.Put.u32v_eval (show (sl2.envAt k (gE X) X.d.m0).vars 41 = _ from hg.own1) o1]
      exact I.own.2
    · show X.d.m0.regs.get64 .r9 = gE X 56
      rw [g56]; exact I.r9
    · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
  · simp only [sl2, mkC, cellWS, cellW, segWC, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show WordAt _ ((sl2.envAt k (gE X) X.d.m0).base 0 + BitVec.ofNat 64 32) 8 (gE X 56).toNat
      rw [b0, g56, toNat_ofNat_lt (by omega)]
      exact FrameAddress.frameW (o := 24) I.a3W
    · show WordAt _ ((sl2.envAt k (gE X) X.d.m0).base 0 + BitVec.ofNat 64 8) 8
        ((sl2.envAt k (gE X) X.d.m0).base 1 + BitVec.ofInt 64 0).toNat
      rw [b0, b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact FrameAddress.frameW (o := 0)
        (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact I.segW)
    · show WordAt _ ((sl2.envAt k (gE X) X.d.m0).base 0 + BitVec.ofNat 64 40) 8 (gE X 63).toNat
      rw [b0, g63, toNat_ofNat_lt hv]
      exact FrameAddress.frameW (o := 32) I.a2W8
    · show WordAt _ ((sl2.envAt k (gE X) X.d.m0).base 0 + BitVec.ofNat 64 56) 8 (gE X 56).toNat
      rw [b0, g56, toNat_ofNat_lt (by omega)]
      exact FrameAddress.frameW (o := 48) I.a3W48
    · show WordAt _ ((sl2.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 224) 4 (gE X 40).toNat
      rw [b1, hg.own0, toNat_ofNat_lt (by omega)]
      exact hS.seg.own.1
    · show WordAt _ ((sl2.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 228) 4 (gE X 41).toNat
      rw [b1, hg.own1, toNat_ofNat_lt (by omega)]
      exact hS.seg.own.2.1
    · show WordAt _ ((sl2.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 232) 4 (gE X 42).toNat
      rw [b1, hg.own2, toNat_ofNat_lt (by omega)]
      exact hS.seg.own.2.2.1
    · show WordAt _ ((sl2.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 236) 4 (gE X 43).toNat
      rw [b1, hg.own3, toNat_ofNat_lt (by omega)]
      exact hS.seg.own.2.2.2
    · show WordAt _ ((sl2.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 72) 8 (gE X 45).toNat
      rw [b1, hg.pgt]
      exact hS.pages.1
    · show WordAt _ ((sl2.envAt k (gE X) X.d.m0).base 1 + BitVec.ofNat 64 80) 8 (gE X 46).toNat
      rw [b1, hg.n, toNat_ofNat_lt hn]
      exact hS.pages.2

/-! ## The slot of `a2` -/

/-- **`w2`'s tests' values** at `sl2`. -/
theorem w2_tests (HL : LPre X fr2 cellOs) (hv : v32 % 2 ^ 32 = X.t) {g : Nat → BitVec 64}
    (hg : Gh X g) (hex : X.ex = putEx a3 v32) {d : MachineData} :
    (pageF (.var 63)).eval (sl2.envAt k g d) = decide (¬ X.t / 65536 < X.d.n) ∧
    rng2.eval (sl2.envAt k g d) =
      !(decide (X.d.s.seg.own.1.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.1.2)) ∧
    (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 63)).eval (sl2.envAt k g d) =
      decide (X.t < X.d.s.seg.own.2.1) ∧
    (ltF (.var 63) (.un (.bytes 0 4) .W64 (.var 43))).eval (sl2.envAt k g d) =
      decide (X.t < X.d.s.seg.own.2.2) := by
  obtain ⟨o0, o1, o2, o3⟩ := PutKit.own_lt HL.toHFrame
  have ht : X.t < 2 ^ 28 := HL.tlt
  have hn : X.d.n < 2 ^ 64 := by
    have := FrameAddress.wordAt_lt HL.on.held.full.pages.2; simpa using this
  have g63 : g 63 = BitVec.ofNat 64 v32 := hg.ex (63, BitVec.ofNat 64 v32) (by rw [hex]; simp [putEx])
  have lx : Lo32 (sl2.envAt k g d) (.var 63) X.t := lo32_var (j := 63) g63 hv
  exact ⟨pageF_eval lx (show (sl2.envAt k g d).vars 46 = _ from hg.n) (by omega) hn,
    rngF_eval _ _ (lo32_u32v (show (sl2.envAt k g d).vars 40 = _ from hg.own0) o0) lx (lo32_u32v (show (sl2.envAt k g d).vars 41 = _ from hg.own1) o1) o0 (by omega) o1,
    belowF_eval (lo32_u32v (show (sl2.envAt k g d).vars 42 = _ from hg.own2) o2) lx o2 (by omega),
    ltF_eval lx (lo32_u32v (show (sl2.envAt k g d).vars 43 = _ from hg.own3) o3) (by omega) o3⟩

omit [Host] in
theorem lo32_toNat [Kraken.Labels] {env : Env} {e : Sym} {t : Nat} (h : Lo32 env e t)
    (ht : t < 2 ^ 32) : ((e.eval env).setWidth 32).toNat = t := by
  have h' : (e.eval env).setWidth 32 = BitVec.ofNat 32 t := h
  rw [h', BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]

/-- **From `c2` to `rd2`**: the cell's word and state read. -/
theorem c2_rd2 (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (HL : LPre X fr2 cellOs) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH c2 (PCb X fr2 X.d.s) g st)
    (ho : OwnRegs X.d.s.seg.own st.data) :
    Eventually E.tr (Rd2 k X) st := by
  obtain ⟨-, -, -, -, -, -, -, shc2, shrd2, -⟩ := shapes
  refine At2.walkE hR hp hA (PutKit.cut_cell hR hI shc2 hA.p) wC2 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hg, -, σ2, h2, tb2, hs, hcell, -, -⟩ := hA.p
  have hb2 : (c2.envAt k g st.data).base 2 = g 22 :=
    PutKit.base2 (k := k) (B := c2) (j := 22) (n := 32) rfl
  have hB := GetKit.cell_leaf (limF := [(0, 536, 560)]) (limS := []) (σ := σRd) HL shc2 rfl
    (D := cellDirty) (fun x hx ↦ by
      simp only [c2, mkC, List.mem_append, List.mem_singleton] at hx
      exact hx.imp id fun h ↦ by subst h; exact ⟨rfl, le_rfl⟩)
    shrd2 rfl hA (PutKit.lookup_none (ks := [24, 25, 26, 27]) rfl (by decide)) ⟨rfl, rfl, rfl⟩
    ok_C2.1 ok_C2.2 (by decide) (.inl ⟨rfl, rfl⟩) trivial hm hpc
  have h27 : gOf σRd (c2.envAt k g st.data) 27 =
      BitVec.ofNat 64 (stateCode (X.d.s.slot X.t).1.state) := by
    show UnOp.apply (.zext .W8) .W32 ((Sym.load 2 28 1).eval (c2.envAt k g st.data)) = _
    rw [Arith.Put.load_word hb2 hcell.state, zext_state]
  refine .done _ ⟨⟨_, hB, h27⟩, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hc, hd⟩ := ok_rcx
  exact ⟨(hm.regs .rcx _ hc).trans ho.1, (hm.regs .rdx _ hd).trans ho.2⟩

/-- **The slot of `a2`**, from `sl2` to `rd2`, or a stop entry. -/
theorem slot2 (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hp : Placed code k) (hO : OverE E X.d.rt X.d.S) (HL : LPre X fr2 cellOs)
    (hex : X.ex = putEx a3 v32) (hv : v32 % 2 ^ 32 = X.t) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH sl2 (PF X fr2 X.d.s fun _ ↦ True) g st) :
    Eventually E.tr (fun st' ↦ Rd2 k X st' ∨ E.Stp st') st := by
  obtain ⟨-, -, -, -, shsl2, shpg2, shov2, shc2, -⟩ := shapes
  obtain ⟨hg, -, hst⟩ := hA.p
  obtain ⟨tP, tR, tB, tL⟩ := w2_tests (k := k) HL hv hg hex (d := st.data)
  obtain ⟨o0, o1, -, -⟩ := PutKit.own_lt HL.toHFrame
  have ht : X.t < 2 ^ 28 := HL.tlt
  have g63 : g 63 = BitVec.ofNat 64 v32 := hg.ex (63, BitVec.ofNat 64 v32) (by rw [hex]; simp [putEx])
  have lx : Lo32 (sl2.envAt k g st.data) (.var 63) X.t := lo32_var (j := 63) g63 hv
  have hx : (Sym.un .trunc .W32 (.var 63)).eval (sl2.envAt k g st.data) = BitVec.ofNat 64 X.t := by
    rw [trunc_val (show (Sym.var 63).eval (sl2.envAt k g st.data) = _ from g63), hv]
  obtain ⟨vS, vA, -, -⟩ := ok_vals
  obtain ⟨-, -, -, rc1, rd1, rcG, rdG, rcO, rdO, -, -⟩ := ok_rcx
  have hpo : ∀ t, X.d.s.own t = true → t < pageCells * X.d.n := HL.toHFrame.ownPaged
  -- An own cell: its page slot, the cell.
  have pg : X.d.s.own X.t = true → X.t / 65536 < X.d.n → ∀ {st' : MachineState},
      Match (sl2.envAt k g st.data) w2.S1 st'.data → st'.pc = Host.addrOf (k + pg2.i) →
      Eventually E.tr (fun st' ↦ Rd2 k X st' ∨ E.Stp st') st' := by
    intro hown hidx st' hm hpc
    obtain ⟨g1, hB⟩ := PutKit.pg_leaf HL shsl2 shpg2 rfl rfl hA rfl (a34 := .lit 0)
      (a36 := rgC w2.S1 .rax) (a37 := rgC w2.S1 .rsi) ok_2P.1 ok_2P.2
      (by rw [vA]; exact PutKit.offE_eval hx (by omega))
      (by rw [vS]; exact shr16_val lx (by omega)) rfl hown hidx hm hpc
    have ho : OwnRegs X.d.s.seg.own st'.data :=
      ⟨(hm.regs .rcx _ rc1).trans (Arith.Put.u32v_eval (show (sl2.envAt k g st.data).vars 40 = _ from hg.own0) o0),
        (hm.regs .rdx _ rd1).trans (Arith.Put.u32v_eval (show (sl2.envAt k g st.data).vars 41 = _ from hg.own1) o1)⟩
    refine At2.walkE hR hp hB (PutKit.cut_pg hR hI shpg2 (by decide) hB.p) wG2 ⟨trivial, trivial⟩ ⟨fun st'' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
    obtain ⟨g2, hC⟩ := PutKit.pgCell_leaf HL shpg2 shc2 rfl rfl hB rfl (σx := []) ok_G2.1
      ok_G2.2.1 rfl hm' hpc'
    exact (c2_rd2 hR hI hp HL hC ⟨(hm'.regs .rcx _ rcG).trans ho.1,
      (hm'.regs .rdx _ rdG).trans ho.2⟩).monoR fun _ h ↦ .inl h
  -- Not own: `over`, the cell.
  have ov : X.d.s.own X.t = false → ∀ {S : SState}, S ∈ [w2.S2, w2.S3] → ∀ {st' : MachineState},
      Match (sl2.envAt k g st.data) S st'.data →
      Stop.Ok (sl2.envAt k g st.data) k st' (.call overLabel ov2.i) →
      Eventually E.tr (fun st' ↦ Rd2 k X st' ∨ E.Stp st') st' := by
    intro hown S hS st' hm hpc
    obtain ⟨c1, c2', c3', c4, c5, c6⟩ := ok_2O S hS
    refine (PutKit.over_leafL hF hI hO HL shsl2 rfl shov2 rfl rfl hA rfl (.refl _) hown (a34 := .lit 1) c1 c2'
      c3' c4 c5 c6 (lo32_toNat lx (by omega)) rfl hm hpc).bindR fun st1 h ↦ ?_
    rcases h with ⟨g1, hB⟩ | h
    · refine At2.walkE hR hp hB (PutKit.cut_cell hR hI shov2 hB.p) wO2 ⟨trivial, trivial⟩ ⟨fun st'' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
      have hC := PutKit.cell_move HL shov2 shc2 rfl hB rfl ok_O2.1 ok_O2.2 hm' hpc'
      obtain ⟨g2, hC⟩ := hC
      obtain ⟨hg1, -, hst1⟩ := hB.p
      have ho := ownRegs_of_loads (A := ov2) (rest := [(22, 32)]) rfl hg1 hst1
        (ProverAsm.Model.Segments.SegMem.slot_ownR _ _) hm' rcO rdO
      exact (c2_rd2 hR hI hp HL hC ho).monoR fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  refine At2.walkE hR hp hA (PutKit.cut0 hR hI shsl2 hg _) w2 ⟨trivial, trivial, retOk_of (A := sl2) rfl, retOk_of (A := sl2) rfl,
      trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      trivial⟩
  · -- the page past the table: dead, an own cell's page is one of the `n`
    have h1 : (pageF (.var 63)).eval (sl2.envAt k g st.data) = true := hcd.1
    have h2 : (!rng2.eval (sl2.envAt k g st.data)) = true := hcd.2.1
    rw [tP] at h1
    rw [tR] at h2
    exact absurd (ownPaged_page_lt hpo (t := X.t)
        (own_of (by unfold OwnP; simp at h2; omega)))
      (by simpa [pageCells] using h1)
  · have h1 : (pageF (.var 63)).eval (sl2.envAt k g st.data) = false := hcd.1
    have h2 : (!rng2.eval (sl2.envAt k g st.data)) = true := hcd.2.1
    rw [tP] at h1
    rw [tR] at h2
    exact pg (own_of (by unfold OwnP; simp at h2; omega)) (by simpa using h1) hm hpc
  · have h1 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 63)).eval
        (sl2.envAt k g st.data) = true := hcd.1
    have h2 : (!rng2.eval (sl2.envAt k g st.data)) = false := hcd.2.1
    rw [tB] at h1
    rw [tR] at h2
    exact ov (not_own (by unfold OwnP; simp at h1 h2; omega)) (by simp) hm hpc
  · have h1 : (!(ltF (.var 63) (.un (.bytes 0 4) .W64 (.var 43))).eval
        (sl2.envAt k g st.data)) = true := hcd.1
    have h2 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 63)).eval
        (sl2.envAt k g st.data) = false := hcd.2.1
    have h3 : (!rng2.eval (sl2.envAt k g st.data)) = false := hcd.2.2.1
    rw [tL] at h1
    rw [tB] at h2
    rw [tR] at h3
    exact ov (not_own (by unfold OwnP; simp at h1 h2 h3; omega)) (by simp) hm hpc
  · -- the page past the table: dead, an own cell's page is one of the `n`
    have h1 : (pageF (.var 63)).eval (sl2.envAt k g st.data) = true := hcd.1
    have h2 : (!(ltF (.var 63) (.un (.bytes 0 4) .W64 (.var 43))).eval
        (sl2.envAt k g st.data)) = false := hcd.2.1
    have h3 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 63)).eval
        (sl2.envAt k g st.data) = false := hcd.2.2.1
    rw [tP] at h1
    rw [tL] at h2
    rw [tB] at h3
    exact absurd (ownPaged_page_lt hpo (t := X.t)
        (own_of (by unfold OwnP; simp at h2 h3; omega)))
      (by simpa [pageCells] using h1)
  · have h1 : (pageF (.var 63)).eval (sl2.envAt k g st.data) = false := hcd.1
    have h2 : (!(ltF (.var 63) (.un (.bytes 0 4) .W64 (.var 43))).eval
        (sl2.envAt k g st.data)) = false := hcd.2.1
    have h3 : (belowF (.un (.bytes 0 4) .W64 (.var 42)) (.var 63)).eval
        (sl2.envAt k g st.data) = false := hcd.2.2.1
    rw [tP] at h1
    rw [tL] at h2
    rw [tB] at h3
    exact pg (own_of (by unfold OwnP; simp at h2 h3; omega)) (by simpa using h1) hm hpc

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
