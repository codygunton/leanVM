module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.End
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Kit
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Writes
public import Elf.X64.Sym.ReplaceLow

/-!
# `Segment::spread` (x86-64): a linked cell's place

- `Place c x p a`: cell `p`'s 32 bytes are at `a`: an own cell's in its page, any other's in its
  overlay bucket. `SInv.place`: a further region of what a call on the segment writes;
  `SInv.setCell`: the machine after they are written.
- `In`: in a pass at the link `p`, EBP the cell. `elem_step`: from `140`, `p`'s place in RAX (`175`),
  by its page or by `Segment::over`, with BL zero when the segment owns `p`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentSpread (code)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.Links (OkAt)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn call_in)
open ProverX64V3Clmul.Execute.SegWalk.ReadK (walk_exp)
open ProverX64V3Clmul.Execute.WalkMem.Spread (VecHdr.block_of_ne apart_sub trunc32_toNat)
open ProverX64V3Clmul.Execute.SegWalk.ReadK (ult32_l ult32_r eq32_l below32 lt_of_wordAt4 shr16_eq mul8_eq off32_eq)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **Cell `p`'s place**: in its page when the segment owns it, else in its overlay bucket. -/
def Place (c : SCtx) (x : St) (p : Nat) (a : BitVec 64) : Prop :=
  (x.s.own p = true ∧ p < pageCells * c.n ∧ a = cellAddr c.pg p) ∨
    (x.s.own p = false ∧ ∃ j ≤ x.h.x.over.mask, (x.h.x.over.ctrl j).toNat < 0x80 ∧
      x.h.x.over.key j = p ∧ a = bucketAt x.h.x.overCtrl j + 8#64)

variable [Kraken.Labels]

/-- **In a pass at the link `p`**, the `i`th, EBP the cell. -/
structure In (c : SCtx) (x : St) (th mh : VecHdr) (todo ps : List Nat) (i p : Nat)
    (m : MachineData) : Prop extends Elem c x th mh todo ps i m where
  lt : i < ps.length
  rbp : reg m .rbp = BitVec.ofNat 64 p
  p32 : p < 2 ^ 32

/-- The low byte of `b` tests zero: the segment owns the cell. -/
def OwnFlag (b : BitVec 64) (o : Bool) : Prop := low .W8 b = if o then 0#8 else 1#8

/-- **The machine at a cell's place** (`175`): `slot`'s machine and cell. -/
def AtCell [Host] (c : SCtx) (k : Nat) (s : SegMem GPow) (todo rest : List Nat) (p : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 175) ∧ ∃ x th mh ps i, x.s = (s.slot p).2 ∧ rest = ps.drop (i + 1) ∧
    In c x th mh todo ps i p st.data ∧ OwnFlag (reg st.data .rbx) (s.own p) ∧
    Place c x p (reg st.data .rax) ∧ CellAt st.data.dmem (reg st.data .rax) (s.slot p).1

end

public section

section
variable [Kraken.Labels] {c : SCtx} {x x' : St} {th mh : VecHdr} {todo ps : List Nat} {i p : Nat}
  {tmp : List Region} {m m' : MachineData} {a : BitVec 64}

/-- **A pass's facts carried** to a state with the frame's words and `spread`'s blocks as they were. -/
theorem In.step (E : In c x th mh todo ps i p m) (I : SInv c x' (th.block 4 ++ mh.block 4) m')
    (hr : rspOf m' = c.F + 8#64) (h14 : reg m' .r14 = c.sa)
    (hks : ∀ r ∈ [Reg64.rbp, .r12, .r15], reg m' r = reg m r)
    (hf : ∀ j, 8 ≤ j → j < frameBytes →
      m'.dmem.get? (c.F + BitVec.ofNat 64 j) = m.dmem.get? (c.F + BitVec.ofNat 64 j))
    (hb : ∀ q, InRegions (th.block 4 ++ mh.block 4) q → m'.dmem.get? q = m.dmem.get? q) :
    In c x' th mh todo ps i p m' := by
  have kw : ∀ o n, 8 ≤ o → o + 8 ≤ frameBytes → fw c m.dmem o n → fw c m'.dmem o n :=
    fun o n h1 h2 h ↦ fw_agree (fun j h3 h4 ↦ hf j (by omega) (by omega)) h
  have hbt : ∀ q, InRegions (th.block 4) q → m'.dmem.get? q = m.dmem.get? q := fun q ⟨b, hbm, hq⟩ ↦
    hb q ⟨b, List.mem_append_left _ hbm, hq⟩
  have hbm : ∀ q, InRegions (mh.block 4) q → m'.dmem.get? q = m.dmem.get? q := fun q ⟨b, hbm, hq⟩ ↦
    hb q ⟨b, List.mem_append_right _ hbm, hq⟩
  exact ⟨⟨I, hr, h14, fun q hq ↦ kw _ _ (by have := fix_off hq; omega)
      (by have := fix_off hq; unfold frameBytes; omega) (E.fix q hq),
    E.stack.keep (fun o n ho h ↦ kw o n (by omega) (by unfold frameBytes; omega) h) hbt,
    ⟨kw 8 _ le_rfl (by decide) E.lp.1, kw 16 _ (by decide) (by decide) E.lp.2⟩,
    kw 32 _ (by decide) (by decide) E.mptr, kw 80 _ (by decide) (by decide) E.mcap, E.mle, E.mlt,
    E.mvec.keep E.mle hbm, fun h ↦ (hks .r12 (by simp)).trans (E.r12 h),
    fun h ↦ (hks .r15 (by simp)).trans (E.r15 h), E.ile⟩, E.lt, (hks .rbp (by simp)).trans E.rbp, E.p32⟩

/-- **The same memory.** -/
theorem In.same (E : In c x th mh todo ps i p m) (P : c.Pre) (hd : m'.dmem = m.dmem)
    (hdf : m'.df = m.df) (hr : rspOf m' = c.F + 8#64) (h14 : reg m' .r14 = c.sa)
    (hks : ∀ r ∈ [Reg64.rbp, .r12, .r15], reg m' r = reg m r) : In c x th mh todo ps i p m' :=
  E.step (E.inv.of_same P hd hdf) hr h14 hks (fun _ _ _ ↦ by rw [hd]) fun _ _ ↦ by rw [hd]

/-- **A cell's place**: a further region, apart from `v`, that a call on the segment writes. -/
theorem SInv.place (h : SInv c x tmp m) (P : c.Pre) (hp : Place c x p a) :
    Off c.F c.sa m.dmem a 32 ∧ Apart c.vp 24 a 32 ∧
      ∀ q, InRange a 32 q → SegW c.sa x.h x.s.seg c.pg c.n q := by
  rcases hp with ⟨ho, hpn, rfl⟩ | ⟨-, j, hj, hf, -, rfl⟩
  · have hi : p / pageCells < c.n := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpn
    have hr : (c.pg (p / pageCells), cellBytes * pageCells) ∈
        (c.ga, gpowBytes) :: (c.pgt, 8 * c.n) :: pageRegs c.pg c.n :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩))
    have hO := h.offFix P hr (by show 0 < cellBytes * pageCells; decide)
    have hlt : cellBytes * (p % pageCells) + 32 ≤ cellBytes * pageCells := by
      have := Nat.mod_lt p (show 0 < pageCells by decide)
      unfold cellBytes; omega
    exact ⟨hO.sub hlt (by decide), apart_sub (P.v_fix hr) hO.2.1 hlt (by decide),
      fun q hq ↦ .inr (.inr ⟨p, hpn, ho, hq⟩)⟩
  · obtain ⟨b, hb, o, hle, hbo⟩ := h.held.overCell_at hj hf
    have hO := h.offBlk P hb
    rw [hbo]
    exact ⟨hO.sub hle (by decide), apart_sub (h.v_blk P (List.mem_append_left _ hb)) hO.2.1 hle
      (by decide), fun q hq ↦ segW_of_blocks ⟨b, hb, inRange_of_off hO.2.1 hle hq⟩⟩

/-- A cell's place is the run's. -/
theorem SInv.placeE (h : SInv c x tmp m) (P : c.Pre) (hp : Place c x p a) :
    ∀ i < 32, c.E.Rd m.dmem (a + BitVec.ofNat 64 i) ∧ c.E.Wr m.dmem (a + BitVec.ofNat 64 i) := by
  intro i hi
  rcases hp with ⟨ho, hpn, rfl⟩ | ⟨-, j, hj, hf, -, rfl⟩
  · refine P.acc.seg.own _ _ ⟨p, hpn, ?_, Hints.inRange_off0 hi⟩
    unfold segOwn; rw [← h.own]; exact ho
  · obtain ⟨b, hb, o, hle, hbo⟩ := h.held.overCell_at hj hf
    rw [hbo]
    exact h.blkE P hb (inRange_of_off (h.offBlk P hb).2.1 hle (Hints.inRange_off0 hi))

omit [Kraken.Labels] in
theorem setSlot_g (s : SegMem GPow) (y : Cell) : (s.setSlot p y).mem.g = s.mem.g := by
  unfold SegMem.setSlot; split <;> rfl

/-- **The machine after a cell's bytes are written.** -/
theorem SInv.setCell (h : SInv c x tmp m) (P : c.Pre) (hp : Place c x p a) {y : Cell}
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (InRange a 32))
    (hy : CellAt m'.dmem a y) (hdf : m'.df = false) :
    ∃ h', SInv c ⟨x.σ, h', x.s.setSlot p y, x.tb⟩ tmp m' := by
  obtain ⟨-, -, hW⟩ := h.place P hp
  rcases hp with ⟨ho, hpn, rfl⟩ | ⟨ho, j, hj, hf, hkey, rfl⟩
  · exact ⟨x.h, h.update P hk hs (fun q hq ↦ .inr (.inr (hW q hq)))
      (h.held.setOwn hk ho hpn (fun q _ hq ↦ hs q hq) hy) (setSlot_g _ _) (SegMem.setSlot_ranges _ _ _)
      (fun _ h ↦ h) (List.Perm.refl _) hdf⟩
  · exact ⟨x.h.setOver j y, h.update P hk hs (fun q hq ↦ .inr (.inr (hW q hq)))
      (h.held.setOver hk ho hj hf hkey (fun q _ hq ↦ hs q hq) hy) (setSlot_g _ _)
      (SegMem.setSlot_ranges _ _ _) (fun _ h ↦ h) (List.Perm.refl _) hdf⟩

/-- **What a write to a cell keeps**: the frame and `spread`'s blocks. -/
theorem SInv.cell_keeps (h : SInv c x tmp m) (P : c.Pre) (hp : Place c x p a) {d' : DataMem}
    (hs : SameOutside m.dmem d' (InRange a 32)) :
    (∀ j, 8 ≤ j → j < frameBytes →
      d'.get? (c.F + BitVec.ofNat 64 j) = m.dmem.get? (c.F + BitVec.ofNat 64 j)) ∧
      ∀ q, InRegions tmp q → d'.get? q = m.dmem.get? q := by
  obtain ⟨hO, -, hW⟩ := h.place P hp
  exact ⟨fun j _ hj ↦ hs _ (not_inRange_of_apart' P.frameNw hO.2.1 hO.2.2.1 (Hints.inRange_off0 hj)),
    fun q hq ↦ hs q fun hin ↦ (h.off P (.inr hq)).2.2 (h.segW_foot (hW q hin))⟩

end

/-! ## The own test's values -/

section
variable [Kraken.Labels] {env : Env} {b : SBool} {r : Sym}

omit [Kraken.Labels] in
theorem low_ext8 (v : BitVec 8) : low .W8 (ext .W8 v) = v := by
  show (v.setWidth 64).setWidth 8 = v
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

omit [Kraken.Labels] in
theorem low_merge8 (y z : BitVec 64) : low .W8 (BinOp.apply .merge .W8 y z) = low .W8 z :=
  setWidth_replaceLow y _

/-- A byte register set to a test. -/
theorem low_setb : low .W8 ((setb r b).eval env) = if b.eval env then 1#8 else 0#8 := by
  show low .W8 (BinOp.apply .merge .W8 _ ((Sym.ite b (.lit 1) (.lit 0)).eval env)) = _
  rw [low_merge8]
  simp only [Sym.eval]
  split <;> rfl

variable {o p lo : Nat} {y : Sym}

theorem eval_leS (hy : y.eval env = BitVec.ofNat 64 p) (hp : p < 2 ^ 32)
    (hl : env.load 1 o 4 = BitVec.ofNat 64 lo) (hlo : lo < 2 ^ 32) :
    (leS o y).eval env = decide (lo ≤ p) := by
  show (CmpOp.apply .ult .W32 (env.load 1 o 4) (y.eval env) ||
    CmpOp.apply .eq .W32 (env.load 1 o 4) (y.eval env)) = _
  rw [hl, hy, ult32_l hlo, eq32_l hlo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64),
    Nat.mod_eq_of_lt hp, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem eval_gtS (hy : y.eval env = BitVec.ofNat 64 p) (hp : p < 2 ^ 32)
    (hl : env.load 1 o 4 = BitVec.ofNat 64 lo) (hlo : lo < 2 ^ 32) :
    (gtS o y).eval env = decide (p < lo) := by
  show ((!CmpOp.apply .ult .W32 (env.load 1 o 4) (y.eval env)) &&
    !CmpOp.apply .eq .W32 (env.load 1 o 4) (y.eval env)) = _
  rw [hl, hy, below32 hlo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64),
    Nat.mod_eq_of_lt hp]

theorem eval_ltS (hy : y.eval env = BitVec.ofNat 64 p) (hp : p < 2 ^ 32)
    (hl : env.load 1 o 4 = BitVec.ofNat 64 lo) (hlo : lo < 2 ^ 32) :
    (ltS o y).eval env = decide (p < lo) := by
  show CmpOp.apply .ult .W32 (y.eval env) (env.load 1 o 4) = _
  rw [hl, hy, ult32_r hlo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64),
    Nat.mod_eq_of_lt hp]

omit [Kraken.Labels] in
/-- **The flag's test against zero** (`testb %bl, %bl`). -/
theorem flag_eq0 (b : Bool) (x : BitVec 64) (hx : low .W8 x = if b then 0#8 else 1#8) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x x) (BitVec.ofNat 64 0) = b := by
  simp only [CmpOp.apply, BinOp.apply]
  rw [low_ext8, hx]
  cases b <;> rfl

/-- **The own test**: the segment's four words, `zOut2` and BL. -/
theorem eval_out2 {hi : Nat} (hy : (Sym.load 3 0 4).eval env = BitVec.ofNat 64 p) (hp : p < 2 ^ 32)
    (h1 : env.load 1 232 4 = BitVec.ofNat 64 lo) (h2 : env.load 1 236 4 = BitVec.ofNat 64 hi)
    (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    zOut2.eval env = !(decide (lo ≤ p) && decide (p < hi)) ∧
      low .W8 (outBl.eval env) = if decide (lo ≤ p) && decide (p < hi) then 0#8 else 1#8 := by
  constructor
  · show (low .W8 (BinOp.apply .and .W8 ((setb (.reg .rdx) (leS 232 (.load 3 0 4))).eval env)
      ((setb (.reg .rcx) (ltS 236 (.load 3 0 4))).eval env)) == low .W8 (BitVec.ofNat 64 0)) = _
    rw [show ∀ a b : BitVec 64, BinOp.apply .and .W8 a b = ext .W8 (low .W8 a &&& low .W8 b) from
      fun _ _ ↦ rfl, low_ext8, low_setb, low_setb, eval_leS hy hp h1 hlo, eval_ltS hy hp h2 hhi]
    by_cases h3 : lo ≤ p <;> by_cases h4 : p < hi <;> simp only [h3, h4, decide_true, decide_false] <;>
      rfl
  · show low .W8 (BinOp.apply .merge .W8 _ (BinOp.apply .or .W8
      ((setb (.reg .rbx) (gtS 232 (.load 3 0 4))).eval env)
      ((setb (.load 0 32 8) (.not (ltS 236 (.load 3 0 4)))).eval env))) = _
    rw [low_merge8, show ∀ a b : BitVec 64, BinOp.apply .or .W8 a b =
      ext .W8 (low .W8 a ||| low .W8 b) from fun _ _ ↦ rfl, low_ext8, low_setb, low_setb,
      eval_gtS hy hp h1 hlo, show (SBool.not (ltS 236 (.load 3 0 4))).eval env =
        !(ltS 236 (.load 3 0 4)).eval env from rfl, eval_ltS hy hp h2 hhi]
    by_cases h3 : lo ≤ p <;> by_cases h4 : p < hi <;>
      simp only [h3, h4, decide_true, decide_false, show (p < lo) = ¬ (lo ≤ p) from
        propext Nat.not_le.symm] <;> rfl

end

variable [Host] {c : SCtx} {k : Nat} {s : SegMem GPow} {todo rest : List Nat} {p : Nat}

/-- **An own cell**: its page's place (`160` to `175`). -/
theorem own_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) {x : St} {th mh : VecHdr} {ps : List Nat} {i : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 160)) (E : In c x th mh todo ps i p st.data)
    (hown : x.s.own p = true) (hfl : OwnFlag (reg st.data .rbx) (x.s.own p)) :
    Eventually c.E.tr (AtCell c k x.s todo (ps.drop (i + 1)) p) st := by
  have hpn : p < pageCells * c.n := P.args.2.2.2.2 p (by
    have : x.s.own p = c.s.own p := by unfold SegMem.own; rw [E.inv.own]
    rwa [← this])
  have hi : p / 65536 < c.n := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpn
  have HF := E.inv.held.full
  let env := senv c.F c.sa c.vp st.data [] []
  have hwf : env.WFRo := E.inv.wf0 P
  have hin : OIn c.E env := P.env_in .nil
  have hm : Match env plainS st.data := match_body trivial E.rsp E.r14 trivial trivial trivial
  have hn64 : c.n < 2 ^ 64 := lt_of_lt_of_eq (LoopEnv.lt_of_wordAt HF.pages.2) (by norm_num)
  have hpg : pgNo.eval env = BitVec.ofNat 64 (p / 65536) := by
    show BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (reg st.data .rbp)) (BitVec.ofNat 64 16) = _
    rw [show UnOp.apply .trunc .W32 (reg st.data .rbp) = BitVec.ofNat 64 p by
      apply BitVec.eq_of_toNat_eq
      rw [trunc32_toNat, E.rbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := E.p32; omega : p < 2 ^ 64),
        Nat.mod_eq_of_lt E.p32], shr16_eq E.p32]
  have hz : zPg.eval env = false := by
    show (!CmpOp.apply .ult .W64 (pgNo.eval env) (env.load 1 80 8)) = _
    rw [hpg, LoopEnv.load_of_wordAt (o := 80) senv_base1 HF.pages.2,
      LoopEnv.ult_eval (by omega) hn64]
    simp [hi]
  refine walk_exp hE hp own_walk hwf hin (by simp [ownE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 _ hc _ ↦ ?_, fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  · have hc := hc.1
    dsimp only at hc
    rw [hz] at hc
    exact absurd hc (by decide)
  have O := OkAt.of hm1 hS
  have E1 : In c x th mh todo ps i p st1.data := E.same P (leaf_same hwf O) O.hm.df
    (by rw [O.rsp, senv_base0]; rfl) (by rw [O.r14 rfl]; exact senv_base1)
    (fun r hr ↦ O.ks r (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp [elemK]))
  have hrax : reg st1.data .rax = BitVec.ofNat 64 (32 * (p % 65536)) := by
    rw [O.rv (.rax, _) List.mem_cons_self]
    show BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (reg st.data .rbp)) (BitVec.ofNat 64 5) = _
    rw [E.rbp, off32_eq]
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 (p / 65536) := (O.rv (.rcx, pgNo) (by simp)).trans hpg
  have hrdx : reg st1.data .rdx = c.pgt := (O.rv (.rdx, .load 1 72 8) (by simp)).trans
    ((LoopEnv.load_of_wordAt (o := 72) senv_base1 HF.pages.1).trans (ofNat_toNat _))
  have hbx : reg st1.data .rbx = reg st.data .rbx := O.ks .rbx (by simp [elemK])
  -- The page's pointer.
  have hO := E1.inv.offFix P (r := (c.pgt, 8 * c.n)) (by simp) (by show 0 < 8 * c.n; omega)
  let env2 := senv c.F c.sa c.vp st1.data [(c.pgt + BitVec.ofNat 64 (8 * (p / 65536)), 8)] [3]
  have hwf2 : env2.WFRo := E1.inv.wf1 P (hO.sub (by show 8 * (p / 65536) + 8 ≤ 8 * c.n; omega)
    (by decide)) (absurd (List.mem_singleton_self 3))
  have hin2 : OIn c.E env2 := P.env_in (.read (List.mem_singleton_self 3) fun i hi' ↦ P.acc.seg.pgt _ _
    (inRange_of_off hO.2.1 (by show 8 * (p / 65536) + 8 ≤ 8 * c.n; omega) (Hints.inRange_off0 hi')))
  have hb3 : env2.base 3 = c.pgt + BitVec.ofNat 64 (8 * (p / 65536)) := senv_base (r := 0) rfl
  have hm2 : Match env2 pgS st1.data := match_body ⟨rfl, trivial⟩ E1.rsp E1.r14 trivial ⟨by
      show pgA.eval env2 = env2.base 3 + BitVec.ofInt 64 0
      rw [pgA, eval_mkAdd64, eval_mkBin, ofInt0, hb3]
      show reg st1.data .rdx + BinOp.apply .mul .W64 (reg st1.data .rcx) (BitVec.ofNat 64 8) = _
      rw [hrdx, hrcx, mul8_eq], trivial⟩ trivial
  refine walk_exp hE hp pg_walk hwf2 hin2 (by simp [pgE, AllOf, Stop.RetOk]) hpc1 hm2
    ⟨fun S2 hS2 st2 hm3 _ hpc2 ↦ ?_, trivial⟩
  have O2 := OkAt.of hm3 hS2
  have hd2 : st2.data.dmem = st1.data.dmem := leaf_same hwf2 O2
  have E2 : In c x th mh todo ps i p st2.data := E1.same P hd2 O2.hm.df
    (by rw [O2.rsp, senv_base0]; rfl) (by rw [O2.r14 rfl]; exact senv_base1)
    (fun r hr ↦ O2.ks r (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp [elemK]))
  have hrax2 : reg st2.data .rax = cellAddr c.pg p := by
    rw [O2.rv (.rax, _) List.mem_cons_self]
    show BinOp.apply .add .W64 (env2.load 3 0 8) (reg st1.data .rax) = _
    rw [LoopEnv.load_of_wordAt (o := 0) hb3 (by rw [add0]; exact E1.inv.held.page _ hi), ofNat_toNat,
      hrax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hsl : x.s.slot p = (x.s.mem.cells p, x.s) := by simp [SegMem.slot, hown]
  refine .done _ ⟨hpc2, x, th, mh, ps, i, by rw [hsl], rfl, E2, ?_, .inl ⟨hown, hpn, hrax2⟩, ?_⟩
  · unfold OwnFlag at hfl ⊢
    rw [O2.ks .rbx (by simp [elemK]), show env2.regs .rbx = reg st1.data .rbx from rfl, hbx]
    exact hfl
  · rw [hrax2, hsl]
    exact E2.inv.held.cells p hpn (by
      show (segOwn x.s.seg p || _) = true
      rw [show segOwn x.s.seg p = x.s.own p from rfl, hown]; rfl)

/-- **A cell not the segment's own**: `Segment::over` (`171` to `175`). -/
theorem over_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) (hO : OverE c.E c.rt c.S) {x : St}
    {th mh : VecHdr} {ps : List Nat} {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 171)) (E : In c x th mh todo ps i p st.data)
    (hown : x.s.own p = false) (hfl : OwnFlag (reg st.data .rbx) (x.s.own p)) :
    Eventually c.E.tr (fun st' ↦ AtCell c k x.s todo (ps.drop (i + 1)) p st' ∨ c.E.Stp st')
      st := by
  let env := senv c.F c.sa c.vp st.data [] [] (Host.addrOf (k + 175)).toBitVec
  have hwf : env.WFRo := E.inv.wf0 P
  have hin : OIn c.E env := P.env_in .nil
  have hm : Match env plainS st.data := match_body trivial E.rsp E.r14 trivial trivial trivial
  refine walk_exp hE hp over_walk hwf hin ⟨rfl, trivial⟩ hpc hm ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have h0 : env.regions[0]? = some (c.F, frameBytes) := rfl
  have I1 := E.inv.leafF P hwf h0 rfl O rfl E.inv.df
  have hrsp1 : rspOf st1.data = c.F := by rw [O.rsp, senv_base0]; exact ofInt0 _
  have h141 : reg st1.data .r14 = c.sa := by rw [O.r14 rfl]; exact senv_base1
  have hrdi1 : reg st1.data .rdi = c.sa := by
    rw [O.rv (.rdi, .ptr 1 0) (by simp)]
    exact (ofInt0 _).trans senv_base1
  have hrsi1 : u32Arg st1.data .rsi = p := by
    show ((reg st1.data .rsi).setWidth 32).toNat = _
    rw [O.rv (.rsi, t32 .rbp) (by simp), BitVec.toNat_setWidth]
    show (UnOp.apply .trunc .W32 (reg st.data .rbp)).toNat % 2 ^ 32 = p
    rw [trunc32_toNat, E.rbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := E.p32; omega : p < 2 ^ 64),
      Nat.mod_mod, Nat.mod_eq_of_lt E.p32]
  refine call_in (env := env)
    (Q := fun m m' ↦ SegCallPost c.rt c.S x.σ (reg m .rdi) x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb
      (x.s.over (u32Arg m .rsi)).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) (x.s.over (u32Arg m .rsi)).1) m m')
    hpc1 (hO x.σ x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb) (by rw [hrdi1]; exact ⟨I1.callPre P hrsp1, I1.segIn P hrsp1⟩)
    (fun st2 hpc2 hrsp2 hpost ↦ ?_) fun st' h' ↦ .done _ (.inr h')
  rw [hrdi1, hrsi1] at hpost
  have hso := SegMem.over_ranges x.s p
  obtain ⟨x2, hx2, I2, hsv, ⟨j, hj, hfj, hkj, hrax2, hcell⟩, hag⟩ := I1.segCall P hrsp1 hpost hso
  have hks : ∀ r ∈ elemK, reg st2.data r = reg st.data r := fun r hr ↦ by
    refine (hsv r ?_).trans (O.ks r hr)
    simp only [elemK, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl
  have hown2 : x2.s.own p = false := by
    unfold SegMem.own at hown ⊢
    rw [hx2, hso.1]; exact hown
  have hsl : x.s.slot p = x.s.over p := by simp [SegMem.slot, hown]
  have E2 : In c x2 th mh todo ps i p st2.data := by
    refine E.step I2 (by rw [hrsp2, hrsp1]) ((hsv .r14 rfl).trans h141)
      (fun r hr ↦ hks r (by simp at hr; rcases hr with rfl | rfl | rfl <;> simp [elemK]))
      (fun q h8 hq ↦ ?_) fun q hq ↦ ?_
    · refine (hag _ (.inl (P.frame_above hrsp1 hq))).trans ?_
      rw [O.hm.mem 0 c.F frameBytes h0 q hq, memByte,
        ProverX64V3Clmul.Execute.WalkMem.Spread.findWrite_none fun w hw _ ↦ .inl ?_]
      · rfl
      · rw [O.mem, List.mem_singleton] at hw
        subst hw
        exact h8
    · exact (hag q (.inr hq)).trans (E.inv.leafF_blk P hwf h0 rfl O rfl hq)
  refine .done _ (.inl ⟨hpc2, x2, th, mh, ps, i, by rw [hx2, hsl], rfl, E2, ?_,
    .inr ⟨hown2, j, hj, hfj, hkj, hrax2⟩, by rw [hsl]; exact hcell⟩)
  unfold OwnFlag at hfl ⊢
  rw [hks .rbx (by simp [elemK])]
  exact hfl

/-- **A linked cell** (`140`): its place in RAX (`175`). -/
theorem elem_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) (hO : OverE c.E c.rt c.S) {st : MachineState}
    (h : AtElem c k s todo (p :: rest) st) :
    Eventually c.E.tr (fun st' ↦ AtCell c k s todo rest p st' ∨ c.E.Stp st') st := by
  obtain ⟨hpc, x, th, mh, ps, i, rfl, hdrop, E⟩ := h
  simp only [reduceCtorEq, ↓reduceIte] at hpc
  have hi : i < ps.length := by
    by_contra hge
    rw [List.drop_eq_nil_of_le (by omega)] at hdrop
    cases hdrop
  rw [List.drop_eq_getElem_cons hi] at hdrop
  obtain ⟨rfl, rfl⟩ := List.cons.inj hdrop
  have HF := E.inv.held.full
  have hc0 : mh.cap ≠ 0 := fun h0 ↦ by
    have := E.mle; rw [h0] at this; simp at this; simp [this] at hi
  have hblk : mh.block 4 = [(mh.ptr, 4 * mh.cap.toNat)] := VecHdr.block_of_ne hc0
  have hOm := E.inv.offTmp P (r := (mh.ptr, 4 * mh.cap.toNat))
    (List.mem_append_right _ (by rw [hblk]; exact List.mem_singleton_self _))
  have hmle := E.mle
  let env := senv c.F c.sa c.vp st.data [(mh.ptr + BitVec.ofNat 64 (4 * i), 4)] [3]
  have hwf : env.WFRo := E.inv.wf1 P (hOm.sub (by show 4 * i + 4 ≤ 4 * mh.cap.toNat; omega)
    (by decide)) (absurd (List.mem_singleton_self 3))
  have hin : OIn c.E env := P.env_in (.read (List.mem_singleton_self 3) fun j hj ↦ (E.inv.tmpE P
    ⟨(mh.ptr, 4 * mh.cap.toNat), List.mem_append_right _ (by rw [hblk]; exact List.mem_singleton_self _),
      inRange_of_off hOm.2.1 (by show 4 * i + 4 ≤ 4 * mh.cap.toNat; omega) (Hints.inRange_off0 hj)⟩).1)
  have hb3 : env.base 3 = mh.ptr + BitVec.ofNat 64 (4 * i) := senv_base (r := 0) rfl
  have hm : Match env elemS st.data := match_body ⟨rfl, trivial⟩ E.rsp E.r14 trivial ⟨by
      show elemA.eval env = env.base 3 + BitVec.ofInt 64 0
      rw [elemA, eval_mkAdd64, ofInt0, hb3, fw_load (o := 32) senv_base0 E.mptr, ofNat_toNat]
      show mh.ptr + reg st.data .r15 = _
      rw [E.r15 hi], trivial⟩ trivial
  have hw := E.mvec i hi
  have hp32 : ps[i] < 2 ^ 32 := lt_of_wordAt4 hw
  have hy : (Sym.load 3 0 4).eval env = BitVec.ofNat 64 ps[i] :=
    LoopEnv.load_of_wordAt (o := 0) hb3 (by rw [add0]; exact hw)
  obtain ⟨o1, o2, o3, o4⟩ := HF.seg.own
  have l1 : env.load 1 224 4 = BitVec.ofNat 64 x.s.seg.own.1.1 := LoopEnv.load_of_wordAt senv_base1 o1
  have l2 : env.load 1 228 4 = BitVec.ofNat 64 x.s.seg.own.1.2 := LoopEnv.load_of_wordAt senv_base1 o2
  have l3 : env.load 1 232 4 = BitVec.ofNat 64 x.s.seg.own.2.1 := LoopEnv.load_of_wordAt senv_base1 o3
  have l4 : env.load 1 236 4 = BitVec.ofNat 64 x.s.seg.own.2.2 := LoopEnv.load_of_wordAt senv_base1 o4
  have g1 := eval_gtS hy hp32 l1 (lt_of_wordAt4 o1)
  have g2 := eval_ltS hy hp32 l2 (lt_of_wordAt4 o2)
  obtain ⟨g3, g4⟩ := eval_out2 hy hp32 l3 l4 (lt_of_wordAt4 o3) (lt_of_wordAt4 o4)
  have g2' : (SBool.not (ltS 228 (.load 3 0 4))).eval env = !decide (ps[i] < x.s.seg.own.1.2) := by
    show (!(ltS 228 (.load 3 0 4)).eval env) = _
    rw [g2]
  have ho : x.s.own ps[i] =
      ((decide (x.s.seg.own.1.1 ≤ ps[i]) && decide (ps[i] < x.s.seg.own.1.2)) ||
        (decide (x.s.seg.own.2.1 ≤ ps[i]) && decide (ps[i] < x.s.seg.own.2.2))) := by
    simp only [SegMem.own, ReadK.inRange_iff]
  -- A leaf: the cell in EBP, its flag in BL.
  have leaf : ∀ {S : SState} {st1 : MachineState} {bl : Sym},
      OkAt env true 8 [.r12, .r15] [] [(.rbp, .load 3 0 4), (.rbx, bl)] [] S st1.data →
      low .W8 (bl.eval env) = (if x.s.own ps[i] then 0#8 else 1#8) →
      In c x th mh todo ps i ps[i] st1.data ∧ OwnFlag (reg st1.data .rbx) (x.s.own ps[i]) := by
    intro S st1 bl O hbl
    have hd : st1.data.dmem = st.data.dmem := leaf_same hwf O
    refine ⟨⟨⟨E.inv.of_same P hd O.hm.df, by rw [O.rsp, senv_base0]; rfl,
      by rw [O.r14 rfl]; exact senv_base1, hd ▸ E.fix, hd ▸ E.stack, hd ▸ E.lp, hd ▸ E.mptr,
      hd ▸ E.mcap, E.mle, E.mlt, hd ▸ E.mvec, fun h ↦ (O.ks .r12 (by simp)).trans (E.r12 h),
      fun h ↦ (O.ks .r15 (by simp)).trans (E.r15 h), E.ile⟩, hi,
      (O.rv (.rbp, .load 3 0 4) (by simp)).trans hy, hp32⟩, ?_⟩
    unfold OwnFlag
    rw [O.rv (.rbx, bl) (by simp)]
    exact hbl
  refine walk_exp hE hp elem_walk hwf hin (by simp [elemE, elemX, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · obtain ⟨c1, c2, -⟩ := hc
    dsimp only at c1 c2
    rw [g3] at c1
    rw [g1] at c2
    simp only [Bool.not_eq_true', decide_eq_true_eq] at c1 c2
    have hno : x.s.own ps[i] = false := by
      rw [ho, c1, decide_eq_false (by omega)]; rfl
    obtain ⟨E1, hf⟩ := leaf (OkAt.of hm1 hS) (by rw [g4, c1, hno])
    exact over_step P hE hp hO hpc1 E1 hno hf
  · obtain ⟨c1, -⟩ := hc
    dsimp only at c1
    rw [g3] at c1
    simp only [Bool.not_eq_false'] at c1
    have hyes : x.s.own ps[i] = true := by rw [ho, c1, Bool.or_true]
    obtain ⟨E1, hf⟩ := leaf (OkAt.of hm1 hS) (by rw [g4, c1, hyes])
    exact (own_step P hE hp hpc1 E1 hyes hf).monoR fun _ h ↦ .inl h
  · obtain ⟨c1, c2, -⟩ := hc
    dsimp only at c1 c2
    rw [g3] at c1
    rw [g2'] at c2
    simp only [Bool.not_eq_true'] at c1 c2
    have hno : x.s.own ps[i] = false := by rw [ho, c1, c2, Bool.and_false]; rfl
    obtain ⟨E1, hf⟩ := leaf (OkAt.of hm1 hS) (by rw [g4, c1, hno])
    exact over_step P hE hp hO hpc1 E1 hno hf
  · obtain ⟨c1, -⟩ := hc
    dsimp only at c1
    rw [g3] at c1
    simp only [Bool.not_eq_false'] at c1
    have hyes : x.s.own ps[i] = true := by rw [ho, c1, Bool.or_true]
    obtain ⟨E1, hf⟩ := leaf (OkAt.of hm1 hS) (by rw [g4, c1, hyes])
    exact (own_step P hE hp hpc1 E1 hyes hf).monoR fun _ h ↦ .inl h
  · obtain ⟨c1, c2, -⟩ := hc
    dsimp only at c1 c2
    rw [g2'] at c1
    rw [g1] at c2
    simp only [Bool.not_eq_false', decide_eq_false_iff_not, not_lt] at c1 c2
    have hyes : x.s.own ps[i] = true := by
      rw [ho, c1, decide_eq_true c2]; rfl
    obtain ⟨E1, hf⟩ := leaf (OkAt.of hm1 hS) (by rw [hyes]; rfl)
    exact (own_step P hE hp hpc1 E1 hyes hf).monoR fun _ h ↦ .inl h

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
