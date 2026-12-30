module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Put.Steps0
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Put.Steps1
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Put.Steps2
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Limb
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Leave
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Start
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Tests

/-!
# `walk::<Segment>`'s `FieldLimbs` handler (x86-64): the three puts

From put 0's start (`LimbAt` at `j = 0`), `put(b + j, limb j)` for `j < len`, each a `put` piece
(`piece`) over the handler's context at its start, to the next hint (250) with the run's writes.
Each start tests `len = j` (to 250); put 2's end tests `len = 3` (to 250, else the panic of
`.LBB520_790`, a stop entry).

- `piece_lpre`, `exit_limb`, `ens_gh`: a piece's facts at its start; put `j`'s end as put
  `j + 1`'s start (`LimbAt`); the kit's ghosts after the start's edge to `ens`;
- `put0_run`, `put1_run`: from put `j`'s start, `PutOut`; `put2_run`: from put 2's start,
  `LimbsDone`;
- `limbs_run`: from put 0's start, `LimbsDone`: the next hint with `HandlerNext`, or a stop
  entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PX PN AtP ExOk KeptG gE frIn_of cut_word
  ens_leaf usedT_eval usedS_eval)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (PutStep putEachSeg kept)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (E)

@[expose] public section

/-- **The puts' own ghosts**: `len` (50), the word's second and third lanes (51, 52), the run's
first cell `b` (53). -/
def limbEx (b len : Nat) (w : E) : List (Nat × BitVec 64) :=
  [(50, BitVec.ofNat 64 len), (51, w.c1.lane.toBitVec), (52, w.c2.lane.toBitVec),
    (53, BitVec.ofNat 64 b)]

/-- **Put `j`'s piece** at its start `m`, the machine stepped there: the cell `b + j`, the word's
limb `j`. -/
def piece (c : HCtx) (σ' : RtState) (h' : SegHdrs) (s' : SegMem GPow) (tb' : Option GPowHdr)
    (m : MachineData) (b len : Nat) (w : E) (j : Nat) : PCtx :=
  ⟨c.at σ' h' s' tb' m, b + j, limb w j, limbEx b len w⟩

/-- **The puts done**: the next hint with the run's writes, or a stop entry. -/
def LimbsDone [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (s1 : SegMem GPow) (b len : Nat) (w : E)
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 250) ∧
      HandlerNext c (fw c) kept (putEachSeg s1 b (limb w) len) st.data) ∨ ρ.Stp st

/-- **After put `j`**: the puts done, or put `j + 1`'s start. -/
def PutOut [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (s1 : SegMem GPow) (b len : Nat) (w : E) (j : Nat)
    (st : MachineState) : Prop :=
  LimbsDone ρ k c s1 b len w st ∨ (j + 1 ≤ len ∧ LimbAt k c s1 b len w (j + 1) st)

end

public section

/-! ## The tests -/

/-- `a + b` in 32 bits, below `2 ^ 32`. -/
theorem add32 {a b : Nat} (h : a + b < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega


section
variable [Kraken.Labels] {env : Env} {len : Nat}

/-- `len = 0` (`testl %ebp, %ebp`). -/
theorem len0_eval (h : env.vars 50 = BitVec.ofNat 64 len) (hl : len < 2 ^ 32) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.var 50) (.var 50)) (.lit 0)).eval env =
      decide (len = 0) := by
  simp only [SBool.eval, Sym.eval, h]
  refine ObsKit.eq32 ?_ (ObsKit.low32_ofNat 0) hl (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.and_self, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

/-- `len = j` (`cmpl $j, %ebp`). -/
theorem lenJ_eval (h : env.vars 50 = BitVec.ofNat 64 len) (hl : len < 2 ^ 32) {j : Nat}
    (hj : j < 2 ^ 32) :
    (SBool.cmp .eq .W32 (.var 50) (.lit j)).eval env = decide (len = j) := by
  show CmpOp.apply .eq .W32 (env.vars 50) (BitVec.ofNat 64 j) = _
  rw [h]
  exact ObsKit.eq32 (ObsKit.low32_ofNat _) (ObsKit.low32_ofNat _) hl hj

end

/-! ## A piece's facts -/

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {s1 : SegMem GPow} {b len : Nat} {w : E}

omit [Host] in
theorem limbEx_ok {X : PCtx} (h : X.ex = limbEx b len w) : ExOk X := by
  intro p hp
  rw [h] at hp ⊢
  simp only [limbEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, rfl⟩

/-- **A piece's facts** at put `j`'s start, `j < len`, the run below `MAX_CELLS`. -/
theorem piece_lpre {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr}
    {m : MachineData} {j : Nat} (HX : HFrame (c.at σ' h' s' tb' m)) (hj : j < len)
    (hbl : b + len ≤ maxCells) :
    PutKit.LPre (piece c σ' h' s' tb' m b len w j) [(192, 24)] [] where
  toHFrame := HX
  ex := limbEx_ok rfl
  tlt := by
    show b + j < 2 ^ 28
    unfold maxCells at hbl; omega
  frIn := frIn_of HX (by decide)
  osOk := by decide

/-- **The kit's ghosts after the start's edge to `ens`**: the new ghosts `σ` the word's zero lanes
(31, 32), possibly the cell (33), and `used` (47). -/
theorem ens_gh {X : PCtx} (hex : ExOk X) {g : Nat → BitVec 64} (hg : Gh X g) {env : Env}
    (he : env.vars = g) {ns : List (Nat × Sym)}
    (hσ : ∀ i, i ≠ 31 → i ≠ 32 → i ≠ 33 → i ≠ 47 → ns.lookup i = none)
    (h31 : gOf ns env 31 = X.v.c1.lane.toBitVec) (h32 : gOf ns env 32 = X.v.c2.lane.toBitVec)
    (h33 : gOf ns env 33 = BitVec.ofNat 64 X.t) : Gh X (gOf ns env) := by
  refine hg.of_eq (fun i hi ↦ ?_) hex
  by_cases h3 : i = 31 ∨ i = 32 ∨ i = 33
  · rcases h3 with rfl | rfl | rfl
    · exact h31.trans hg.v1.symm
    · exact h32.trans hg.v2.symm
    · exact h33.trans hg.t.symm
  · have h47 : i ≠ 47 := by
      rcases (show i ∈ PutKit.keptGh ∨ 50 ≤ i from hi) with hi | hi
      · intro h; subst h; simp [PutKit.keptGh] at hi
      · omega
    simp only [gOf, sv, hσ i (by omega) (by omega) (by omega) h47, Option.getD_none]
    show env.vars i = g i
    rw [he]

/-- **Put `j`'s end as put `j + 1`'s start**: at the end cut `E` (put `j + 1`'s start), the
piece's `put` done: `LimbAt` at `j + 1`. -/
theorem exit_limb (H : HFrame c) (hown : s1.seg.own = c.s.seg.own) {j : Nat} {σ' : RtState}
    {h' : SegHdrs} {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h'
      (putEachSeg s1 b (limb w) j) tb' c.m0 m) (hE : HandlerEnd c (fw c) kept m)
    (HX : HFrame (c.at σ' h' (putEachSeg s1 b (limb w) j) tb' m)) {E : Cut2}
    (hEi : E.i = startAt (j + 1)) (hErs : E.rs = PutKit.rs)
    (hErsp : E.S.reg .rsp = some (.ptr 0 8)) (hE15 : E.S.reg .r15 = some (.var 15))
    (hD : ObsKit.DirtyIn E.dirty fwRs = true) (hrbp : E.S.reg .rbp = some (.var 50)) {jb : Nat}
    (hrbx : E.S.reg .rbx = some (.var jb))
    (hjb : ∀ g, Gh (piece c σ' h' (putEachSeg s1 b (limb w) j) tb' m b len w j) g →
      g jb = BitVec.ofNat 64 b)
    (hseg : (⟨0, 8, 8, .ptr 1 0⟩ : Write) ∈ E.words)
    (hl1 : j + 1 ≤ 1 → (⟨0, 56, 8, .var 51⟩ : Write) ∈ E.words)
    (hl2 : (⟨0, 32, 8, .var 52⟩ : Write) ∈ E.words) {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k m 8 (Out (c.at σ' h' (putEachSeg s1 b (limb w) j) tb' m)) NoH E
      (PX (piece c σ' h' (putEachSeg s1 b (limb w) j) tb' m b len w j) [(192, 24)]) g st) :
    LimbAt k c s1 b len w (j + 1) st := by
  obtain ⟨hg, hdf, hst⟩ := hB.p
  have hreg := PutKit.regions_rs (k := k) (B := E) (rest := []) (by rw [hErs, List.append_nil])
    (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (E.envAt k g st.data).regions[0]? = some (c.R - 8#64, 2808) := by rw [hreg]; rfl
  have h1 : (E.envAt k g st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  have hb0 : (E.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq h0
  have hb1 : (E.envAt k g st.data).base 1 = c.sa := Env.base_eq h1
  have word : ∀ (o jj x : Nat), (⟨0, o, 8, .var jj⟩ : Write) ∈ E.words → (g jj).toNat = x →
      8 ≤ o → o ≤ 2800 → WordAt st.data.dmem (c.R + BitVec.ofNat 64 (o - 8)) 8 x :=
    fun o jj x hw hx ho1 ho2 ↦ by
      have := cut_word hB hw (x := x) hx
        (by rw [← hx]; exact lt_of_lt_of_eq (g jj).isLt (by decide))
      rwa [hb0, FrameAddress.sub8_add _ o (by omega)] at this
  have hsegW := cut_word hB (r := 0) (off := 8) (n := 8) (v := .ptr 1 0) hseg
    (x := c.sa.toNat)
    (by
      show ((E.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (lt_of_lt_of_eq c.sa.isLt (by decide))
  rw [hb0, show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from BitVec.sub_add_cancel _ _] at hsegW
  have hex : ∀ p ∈ limbEx b len w, g p.1 = p.2 := hg.ex
  exact
    { pc := hB.pc.trans (by rw [hEi])
      fin := HandlerEnd.after hE (c' := c.at σ' h' (putEachSeg s1 b (limb w) j) tb' m) rfl rfl
        (ObsKit.piece_end HX hErs hErsp hE15 hD hB hg hdf :
          HandlerEnd (c.at σ' h' (putEachSeg s1 b (limb w) j) tb' m) (fw c) kept st.data)
      rbp := (hB.m.regs .rbp (.var 50) hrbp).trans (hex _ List.mem_cons_self)
      rbx := (hB.m.regs .rbx (.var jb) hrbx).trans (hjb g hg)
      r14 := fun h ↦ absurd h (Nat.succ_ne_zero j)
      segW := hsegW
      l1 := fun h ↦ word 56 51 _ (hl1 h)
        (by rw [hex _ (List.mem_cons_of_mem _ List.mem_cons_self)]; rfl) (by decide) (by decide)
      l2 := word 32 52 _ hl2
        (by rw [hex _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]; rfl)
        (by decide) (by decide)
      step := PutKit.PutStep.of_stepped H hown hs hE.rsp _ rfl (frIn_of HX (by decide)) hst }

/-! ## The puts -/

/-- **Put 0**: from its start, `len = 0` to the next hint; else `put(b, limb 0)`, to put 1's
start. -/
theorem put0_run (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : HFrame c) (hf : ∃ P, SitesFoot c P)
    (hsr : SegMem.SameRanges c.s s1) (hr1 : Room ρ s1 1 1) (hbl : b + len ≤ maxCells) (hl : len < 2 ^ 32) {st : MachineState}
    (L : LimbAt k c s1 b len w 0 st) :
    Eventually ρ.tr (PutOut ρ k c s1 b len w 0) st := by
  have hown := hsr.1
  obtain ⟨σ', h', tb', hs⟩ := L.step
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := L.pc
  have HX : HFrame (c.at σ' h' (putEachSeg s1 b (limb w) 0) tb' d) :=
    HFrame.at H hs L.fin.rsp L.fin.df ((PutEach.putEachSeg_own 0).trans hown)
  have hownj : (putEachSeg s1 b (limb w) 0).seg.own = c.s.seg.own :=
    (PutEach.putEachSeg_own 0).trans hown
  let X := piece c σ' h' (putEachSeg s1 b (limb w) 0) tb' d b len w 0
  have hx : On ρ k X.d := hp.at hf hs (hsr.trans (putEachSeg_ranges 0)) (hr1.uses (n := 1) (r := 1) (j := 0) (putEachSeg_uses s1 _ (by omega)))
  have hex : ExOk X := limbEx_ok rfl
  have hA := PutKit.start_at (k := k) (X := X) HX hex Put0.start_shape
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact L.rbx
      · exact L.rbp
      · exact L.r14 rfl)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact L.l1 (by decide)
      · exact L.l2)
    L.segW L.fin.df (fr := Put0.fr)
  have hg : Gh X (gE X) := PutKit.gE_gh HX hex
  have h50 : (Put0.start.envAt k (gE X) d).vars 50 = BitVec.ofNat 64 len := rfl
  refine hx.walk hA (obs_cut hx hA.p) Put0.wSt ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `len = 0`: the next hint.
    have h : (SBool.cmp .eq .W32 (.bin .and .W32 (.var 50) (.var 50)) (.lit 0)).eval
        (Put0.start.envAt k (gE X) d) = true := hcd.1
    rw [len0_eval h50 hl] at h
    obtain rfl : len = 0 := of_decide_eq_true h
    exact .done _ (.inl (.inl ⟨hpc, ObsKit.leaf_next H hownj hs L.fin (X := X) rfl HX
      (frIn_of HX (by decide)) rfl rfl rfl (by decide) hA rfl hm Put0.ok_St.1 Put0.ok_St.2.1
      Put0.ok_St.2.2⟩))
  · -- `ensure(b)`, then `put`.
    have h : (SBool.cmp .eq .W32 (.bin .and .W32 (.var 50) (.var 50)) (.lit 0)).eval
        (Put0.start.envAt k (gE X) d) = false := hcd.1
    rw [len0_eval h50 hl] at h
    have hj : 0 < len := Nat.pos_of_ne_zero (of_decide_eq_false h)
    have B : Put0.PPre X := { toLPre := piece_lpre HX hj hbl, v1 := rfl, v2 := rfl }
    have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt HX.on.held.full.seg.used
    have e : ∀ i, gOf (Put0.σE Put0.wSt.S1) (Put0.start.envAt k (gE X) d) i =
        (sv [(31, .lit 0), (32, .lit 0), (47, PutKit.usedT (.var 33))] i).eval
          (Put0.start.envAt k (gE X) d) := fun i ↦ by rw [gOf, Put0.ok_E_vals]
    have h47 : gOf (Put0.σE Put0.wSt.S1) (Put0.start.envAt k (gE X) d) 47 =
        BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) := by
      rw [e]
      exact usedT_eval hg.t hg.used (show b + 0 < 2 ^ 32 by unfold maxCells at hbl; omega) hu
    have hg' := ens_gh hex hg rfl (ns := Put0.σE Put0.wSt.S1)
      (fun i h1 h2 _ h4 ↦ by
        rw [Put0.ok_E_vals]
        simp only [List.lookup, beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2,
          beq_eq_false_iff_ne.2 h4])
      (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; exact hg.t)
    have hN : AtP k X Put0.ens (PN X Put0.fr) st' :=
      ens_leaf B.toLPre (A := Put0.start) (B := Put0.ens) (limF := [(0, 200, 224)]) rfl rfl
        ⟨rfl, rfl, rfl⟩ rfl (by simp [Put0.ens, Put0.mkCut, Put0.usedW]) hA id Put0.ok_SE.1
        Put0.ok_SE.2 (by decide) hg' h47 hm hpc
    refine (Put0.put_run hx hO hG hSp B hN).bindR fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, hE⟩ | h2
    · exact .done _ (.inr ⟨hj, exit_limb H hown hs L.fin HX (E := Put0.exit) rfl rfl rfl rfl
        (by decide) rfl rfl (fun _ hg ↦ hg.t) (by simp [Put0.exit, Put0.mkCut, Put0.frameWords])
        (fun _ ↦ by simp [Put0.exit, Put0.mkCut, Put0.frameWords])
        (by simp [Put0.exit, Put0.mkCut, Put0.frameWords]) hE⟩)
    · exact .done _ (.inl (.inr h2))

/-- **Put 1**: from its start, `len = 1` to the next hint; else `put(b + 1, limb 1)`, to put 2's
start. -/
theorem put1_run (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : HFrame c) (hf : ∃ P, SitesFoot c P)
    (hsr : SegMem.SameRanges c.s s1) (hr1 : Room ρ s1 1 1) (hbl : b + len ≤ maxCells) (hl : len < 2 ^ 32) (h1 : 1 ≤ len) {st : MachineState}
    (L : LimbAt k c s1 b len w 1 st) :
    Eventually ρ.tr (PutOut ρ k c s1 b len w 1) st := by
  have hown := hsr.1
  obtain ⟨σ', h', tb', hs⟩ := L.step
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := L.pc
  have HX : HFrame (c.at σ' h' (putEachSeg s1 b (limb w) 1) tb' d) :=
    HFrame.at H hs L.fin.rsp L.fin.df ((PutEach.putEachSeg_own 1).trans hown)
  have hownj : (putEachSeg s1 b (limb w) 1).seg.own = c.s.seg.own :=
    (PutEach.putEachSeg_own 1).trans hown
  let X := piece c σ' h' (putEachSeg s1 b (limb w) 1) tb' d b len w 1
  have hx : On ρ k X.d := hp.at hf hs (hsr.trans (putEachSeg_ranges 1)) (hr1.uses (n := 1) (r := 1) (j := 0) (putEachSeg_uses s1 _ (by omega)))
  have hex : ExOk X := limbEx_ok rfl
  have hA := PutKit.start_at (k := k) (X := X) HX hex Put1.start_shape
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact L.rbp
      · exact L.rbx)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact L.l1 le_rfl
      · exact L.l2)
    L.segW L.fin.df (fr := Put1.fr)
  have hg : Gh X (gE X) := PutKit.gE_gh HX hex
  have h50 : (Put1.start.envAt k (gE X) d).vars 50 = BitVec.ofNat 64 len := rfl
  have h53 : (Put1.start.envAt k (gE X) d).vars 53 = BitVec.ofNat 64 b := rfl
  refine hx.walk hA (obs_cut hx hA.p) Put1.wSt ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `len = 1`: the next hint.
    have h : (SBool.cmp .eq .W32 (.var 50) (.lit 1)).eval (Put1.start.envAt k (gE X) d) = true :=
      hcd.1
    rw [lenJ_eval h50 hl (by decide)] at h
    obtain rfl : len = 1 := of_decide_eq_true h
    exact .done _ (.inl (.inl ⟨hpc, ObsKit.leaf_next H hownj hs L.fin (X := X) rfl HX
      (frIn_of HX (by decide)) rfl rfl rfl (by decide) hA rfl hm Put1.ok_St.1 Put1.ok_St.2.1
      Put1.ok_St.2.2⟩))
  · -- `ensure(b + 1)`, then `put`.
    have h : (SBool.cmp .eq .W32 (.var 50) (.lit 1)).eval (Put1.start.envAt k (gE X) d) = false :=
      hcd.1
    rw [lenJ_eval h50 hl (by decide)] at h
    have hj : 1 < len := by have := of_decide_eq_false h; omega
    have hb : b + 1 < 2 ^ 28 := by unfold maxCells at hbl; omega
    have B : Put1.PPre X := { toLPre := piece_lpre HX hj hbl, v1 := rfl, v2 := rfl }
    have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt HX.on.held.full.seg.used
    have hc : (Sym.bin .add .W64 (.var 53) (.lit 1)).eval (Put1.start.envAt k (gE X) d) =
        BitVec.ofNat 64 (b + 1) := by
      show BinOp.apply .add .W64 ((Put1.start.envAt k (gE X) d).vars 53) (BitVec.ofNat 64 1) = _
      rw [h53, ObsKit.add64]
    have e : ∀ i, gOf (Put1.σE Put1.wSt.S1) (Put1.start.envAt k (gE X) d) i =
        (sv [(31, .lit 0), (32, .lit 0), (33, Put1.cellS),
          (47, PutKit.usedT (.bin .add .W64 (.var 53) (.lit 1)))] i).eval
          (Put1.start.envAt k (gE X) d) := fun i ↦ by rw [gOf, Put1.ok_E_vals]
    have h47 : gOf (Put1.σE Put1.wSt.S1) (Put1.start.envAt k (gE X) d) 47 =
        BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) := by
      rw [e]
      exact usedT_eval (t := b + 1) hc hg.used (by omega) hu
    have hg' := ens_gh hex hg rfl (ns := Put1.σE Put1.wSt.S1)
      (fun i h1 h2 h3 h4 ↦ by
        rw [Put1.ok_E_vals]
        simp only [List.lookup, beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2,
          beq_eq_false_iff_ne.2 h3, beq_eq_false_iff_ne.2 h4])
      (by rw [e]; rfl) (by rw [e]; rfl)
      (by rw [e]; exact PutKit.trunc_eval (a := b + 1) hc (by omega))
    have hN : AtP k X Put1.ens (PN X Put1.fr) st' :=
      ens_leaf B.toLPre (A := Put1.start) (B := Put1.ens) (limF := [(0, 200, 224)]) rfl rfl
        ⟨rfl, rfl, rfl⟩ rfl (by simp [Put1.ens, Put1.mkCut, Put1.usedW]) hA id Put1.ok_SE.1
        Put1.ok_SE.2 (by decide) hg' h47 hm hpc
    refine (Put1.put_run hx hO hG hSp B hN).bindR fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, hE⟩ | h2
    · exact .done _ (.inr ⟨hj, exit_limb H hown hs L.fin HX (E := Put1.exit) rfl rfl rfl rfl
        (by decide) rfl rfl (fun _ hg ↦ hg.ex (53, BitVec.ofNat 64 b) (by simp [piece, limbEx]))
        (by simp [Put1.exit, Put1.mkCut, Put1.frameWords]) (fun h ↦ absurd h (by decide))
        (by simp [Put1.exit, Put1.mkCut, Put1.frameWords]) hE⟩)
    · exact .done _ (.inl (.inr h2))

/-- **Put 2**: from its start, `len = 2` to the next hint; else `put(b + 2, limb 2)`, then
`len = 3` to the next hint, or the panic of `.LBB520_790`. -/
theorem put2_run (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : HFrame c) (hf : ∃ P, SitesFoot c P)
    (hsr : SegMem.SameRanges c.s s1) (hr1 : Room ρ s1 1 1) (hbl : b + len ≤ maxCells) (hl : len < 2 ^ 32) (hlen : len ≤ 3) (h2 : 2 ≤ len) {st : MachineState}
    (L : LimbAt k c s1 b len w 2 st) :
    Eventually ρ.tr (LimbsDone ρ k c s1 b len w) st := by
  have hown := hsr.1
  obtain ⟨σ', h', tb', hs⟩ := L.step
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := L.pc
  have HX : HFrame (c.at σ' h' (putEachSeg s1 b (limb w) 2) tb' d) :=
    HFrame.at H hs L.fin.rsp L.fin.df ((PutEach.putEachSeg_own 2).trans hown)
  have hownj : (putEachSeg s1 b (limb w) 2).seg.own = c.s.seg.own :=
    (PutEach.putEachSeg_own 2).trans hown
  let X := piece c σ' h' (putEachSeg s1 b (limb w) 2) tb' d b len w 2
  have hx : On ρ k X.d := hp.at hf hs (hsr.trans (putEachSeg_ranges 2)) (hr1.uses (n := 1) (r := 1) (j := 0) (putEachSeg_uses s1 _ (by omega)))
  have hex : ExOk X := limbEx_ok rfl
  have hA := PutKit.start_at (k := k) (X := X) HX hex Put2.start_shape
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact L.rbp
      · exact L.rbx)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact L.l2)
    L.segW L.fin.df (fr := Put2.fr)
  have hg : Gh X (gE X) := PutKit.gE_gh HX hex
  have h50 : (Put2.start.envAt k (gE X) d).vars 50 = BitVec.ofNat 64 len := rfl
  have h53 : (Put2.start.envAt k (gE X) d).vars 53 = BitVec.ofNat 64 b := rfl
  refine hx.walk hA (obs_cut hx hA.p) Put2.wSt ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `len = 2`: the next hint.
    have h : (SBool.cmp .eq .W32 (.var 50) (.lit 2)).eval (Put2.start.envAt k (gE X) d) = true :=
      hcd.1
    rw [lenJ_eval h50 hl (by decide)] at h
    obtain rfl : len = 2 := of_decide_eq_true h
    exact .done _ (.inl ⟨hpc, ObsKit.leaf_next H hownj hs L.fin (X := X) rfl HX
      (frIn_of HX (by decide)) rfl rfl rfl (by decide) hA rfl hm Put2.ok_St.1 Put2.ok_St.2.1
      Put2.ok_St.2.2⟩)
  · -- `ensure(b + 2)`, then `put`.
    have h : (SBool.cmp .eq .W32 (.var 50) (.lit 2)).eval (Put2.start.envAt k (gE X) d) = false :=
      hcd.1
    rw [lenJ_eval h50 hl (by decide)] at h
    have hj : 2 < len := by have := of_decide_eq_false h; omega
    have hb : b + 2 < 2 ^ 28 := by unfold maxCells at hbl; omega
    have B : Put2.PPre X := { toLPre := piece_lpre HX hj hbl, v1 := rfl, v2 := rfl }
    have hu : X.d.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt HX.on.held.full.seg.used
    have hc : Put2.cellS.eval (Put2.start.envAt k (gE X) d) = BitVec.ofNat 64 (b + 2) := by
      show BinOp.apply .add .W32 (BitVec.ofNat 64 2) ((Put2.start.envAt k (gE X) d).vars 53) = _
      rw [h53, add32 (by omega), Nat.add_comm]
    have hc1 : (Sym.bin .add .W64 Put2.cellS (.lit 1)).eval (Put2.start.envAt k (gE X) d) =
        BitVec.ofNat 64 (b + 2 + 1) := by
      show BinOp.apply .add .W64 (Put2.cellS.eval (Put2.start.envAt k (gE X) d))
        (BitVec.ofNat 64 1) = _
      rw [hc, ObsKit.add64]
    have e : ∀ i, gOf (Put2.σE Put2.wSt.S1) (Put2.start.envAt k (gE X) d) i =
        (sv [(31, .lit 0), (32, .lit 0), (33, Put2.cellS),
          (47, PutKit.usedS (.bin .add .W64 Put2.cellS (.lit 1)))] i).eval
          (Put2.start.envAt k (gE X) d) := fun i ↦ by rw [gOf, Put2.ok_E_vals]
    have h47 : gOf (Put2.σE Put2.wSt.S1) (Put2.start.envAt k (gE X) d) 47 =
        BitVec.ofNat 64 (max X.d.s.seg.used (X.t + 1)) := by
      rw [e]
      exact usedS_eval (t := b + 2) hc1 hg.used (by omega) hu
    have hg' := ens_gh hex hg rfl (ns := Put2.σE Put2.wSt.S1)
      (fun i h1 h2 h3 h4 ↦ by
        rw [Put2.ok_E_vals]
        simp only [List.lookup, beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2,
          beq_eq_false_iff_ne.2 h3, beq_eq_false_iff_ne.2 h4])
      (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; exact hc)
    have hN : AtP k X Put2.ens (PN X Put2.fr) st' :=
      ens_leaf B.toLPre (A := Put2.start) (B := Put2.ens) (limF := [(0, 200, 224)]) rfl rfl
        ⟨rfl, rfl, rfl⟩ rfl (by simp [Put2.ens, Put2.mkCut, Put2.usedW]) hA id Put2.ok_SE.1
        Put2.ok_SE.2 (by decide) hg' h47 hm hpc
    refine (Put2.put_run hx hO hG hSp B hN).bindR fun st2 hr ↦ ?_
    rcases hr with ⟨g2, hE⟩ | hr
    · -- `len = 3`: the next hint; else the panic.
      have hg2 : Gh X g2 := hE.p.1
      have h50' : (Put2.exit.envAt k g2 st2.data).vars 50 = BitVec.ofNat 64 len :=
        hg2.ex _ List.mem_cons_self
      refine hx.walk hE (obs_cut hx hE.p) Put2.wX ⟨trivial, rfl, trivial⟩ ⟨fun st3 ⟨hm3, hcd3, hpc3⟩ ↦ ?_,
        fun st3 hl3 ↦ ?_, trivial⟩
      swap
      · -- `len ≤ 3`: no panic.
        have h3 : (SBool.cmp .eq .W32 (.var 50) (.lit 3)).eval (Put2.exit.envAt k g2 st2.data) = false := hl3.2.1.1
        rw [lenJ_eval h50' hl (by decide)] at h3
        exact absurd (by omega) (of_decide_eq_false h3)
      have h3 : (SBool.cmp .eq .W32 (.var 50) (.lit 3)).eval (Put2.exit.envAt k g2 st2.data) =
          true := hcd3.1
      rw [lenJ_eval h50' hl (by decide)] at h3
      obtain rfl : len = 3 := of_decide_eq_true h3
      refine .done _ (.inl ⟨hpc3, ?_⟩)
      rw [show 3 = 2 + 1 from rfl, PutEach.putEachSeg_succ]
      exact ObsKit.leaf_next H hownj hs L.fin (X := X) rfl HX (frIn_of HX (by decide)) rfl rfl rfl
        (by decide) hE (ProverAsm.Model.Segments.SegMem.keeps_put X.d.s X.t X.v).1 hm3
        Put2.ok_X.1 Put2.ok_X.2.1 Put2.ok_X.2.2
    · exact .done _ (.inr hr)

/-- **The puts**, from put 0's start: the next hint with `HandlerNext` to
`putEachSeg s1 b (limb w) len`, or a stop entry. -/
theorem limbs_run (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : HFrame c) (hf : ∃ P, SitesFoot c P)
    (hsr : SegMem.SameRanges c.s s1) (hr1 : Room ρ s1 1 1) (hbl : b + len ≤ maxCells) (hl : len < 2 ^ 32) (hlen : len ≤ 3) {st : MachineState}
    (L : LimbAt k c s1 b len w 0 st) :
    Eventually ρ.tr (LimbsDone ρ k c s1 b len w) st := by
  refine (put0_run hp hO hG hSp H hf hsr hr1 hbl hl L).bindR fun st1 h1 ↦ ?_
  rcases h1 with h | ⟨hj1, L1⟩
  · exact .done _ h
  · refine (put1_run hp hO hG hSp H hf hsr hr1 hbl hl hj1 L1).bindR fun st2 h2 ↦ ?_
    rcases h2 with h | ⟨hj2, L2⟩
    · exact .done _ h
    · exact put2_run hp hO hG hSp H hf hsr hr1 hbl hl hlen hj2 L2

end

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs
