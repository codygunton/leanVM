module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellPut
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Cell
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the `Cell` mode's reads

`Machine::deref_cell(a2, a3)` (`execute.rs:708`) from a cell's read (`4981`: `a2` in R13; `5190`:
`a3` in R15), the read cell covered:

- `cell_read`: the read cell not written, `Mem::link` (from `4981`, the other cell not covered)
  or, from `4981`, on to `a3`'s read; written, the other cell covered (`Mem::grow` if not) and the
  read cell's word put in it (`cell_put`).
- `cell2_ok`, `cell3_ok`: `Cell2Ok`, `Cell3Ok` from the callees' contracts.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (cellAddr pageCells stateCode)
open ProverX64V3Clmul.Execute.SegWalk (u32Arg WordE)
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (stateCode_lt stateCode_eq_two)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Model.Execute (maxCells Cell CellState Mem derefMode)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)

@[expose] public section

/-! ## The reads' checks -/

section
variable [Kraken.Labels] {env : Env}

/-- The read cell's state against `2`. -/
theorem wrS_eval {n : Nat} (h : env.load 6 28 1 = BitVec.ofNat 64 n) (hn : n < 256) :
    wrS.eval env = decide (n = 2) := by
  show CmpOp.apply .eq .W8 (env.load 6 28 1) (BitVec.ofNat 64 2) = _
  rw [h]
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp [low, Width.bits] at this
    omega
  · rintro rfl; rfl

/-- **The cover test**: `used` (RAX) at most the cell in `r`. -/
theorem geS_eval {r : Reg64} {u a : Nat} (hu : env.regs .rax = BitVec.ofNat 64 u)
    (ha : env.regs r = BitVec.ofNat 64 a) (hu64 : u < 2 ^ 64) (ha64 : a < 2 ^ 64) :
    (geS r).eval env = decide (u ≤ a) := by
  have e1 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 a) = decide (u < a) := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hu64, Nat.mod_eq_of_lt ha64]
  have e2 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 a) = decide (u = a) := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rwa [E1.toNat_ofNat_lt hu64, E1.toNat_ofNat_lt ha64] at this
    · rintro rfl; rfl
  show (CmpOp.apply .ult .W64 (env.regs .rax) (env.regs r) ||
    CmpOp.apply .eq .W64 (env.regs .rax) (env.regs r)) = _
  rw [hu, ha, e1, e2, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff]
  omega

end

/-- A leaf that writes within nothing writes nothing. -/
theorem mem_nil_of_within {S : SState} (h : writesWithin S [] = true) : S.mem = [] := by
  cases hS : S.mem with
  | nil => rfl
  | cons w ws => simp [writesWithin, hS] at h

/-- The registers `cellKept` keeps that hold the cells and the callees keep. -/
abbrev cellRegs4 : List Reg64 := [.r13, .r14, .r15, .rbx]

theorem cellKept_4 {S : SState} (hS : cellKept S) : keeps S cellRegs4 := fun r hr ↦
  hS.2 r (by
    simp only [cellRegs4, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl <;> simp)

theorem saved_4 : ∀ r ∈ cellRegs4, calleeSaved r = true := by decide

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 m m' : MachineData} {o1 a2 a3 : Nat}

/-- A walk's leaf keeps the registers it says it keeps. -/
theorem keeps_regs {ex : List Region} {ro : List Nat} {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m ex ro ret) S m') {rs : List Reg64} (hk : keeps S rs) :
    ∀ r ∈ rs, reg m' r = reg m r := fun r hr ↦ hm.regs r _ (hk r hr)

/-! ## The word's spills -/

omit [Host] in
/-- A word from three slots' lanes. -/
theorem wordE_of_slots {d : DataMem} {o : Nat} {v : E} (h0 : WordAt d (c.slot o) 8 v.c0.lane.toNat)
    (h8 : WordAt d (c.slot (o + 8)) 8 v.c1.lane.toNat)
    (h16 : WordAt d (c.slot (o + 16)) 8 v.c2.lane.toNat) : WordE d (c.slot o) v := by
  rw [c.slot_shift] at h8 h16
  exact ⟨h0, h8, h16⟩

omit [Host] in
/-- A word in the frame above `R` stays where the frame does. -/
theorem wordE_keepF (hnw : NoWrap (c.R - 8#64) frameBytes) {o : Nat} (hle : o + 24 ≤ walkFrame)
    {d d' : DataMem} (hk : ∀ p, InRange c.R walkFrame p → d'.get? p = d.get? p) {v : E}
    (h : WordE d (c.slot o) v) : WordE d' (c.slot o) v := by
  obtain ⟨h0, h8, h16⟩ := wordE_lanes h
  exact wordE_of_slots
    (wordAt_keep h0 fun p hp ↦ hk p (slot_walkFrame hnw (by omega) (by decide) hp))
    (wordAt_keep h8 fun p hp ↦ hk p (slot_walkFrame hnw (by omega) (by decide) hp))
    (wordAt_keep h16 fun p hp ↦ hk p (slot_walkFrame hnw (by omega) (by decide) hp))

/-- **The read cell's word spilled** (`spills`): at `1024(%rsp)` and `1680(%rsp)`. -/
theorem spills_wordE {ex : List Region} {ro : List Nat} {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m ex ro ret) S m') (hS : spills S) {w : E}
    (h0 : (c.env m ex ro ret).load 6 0 8 = BitVec.ofNat 64 w.c0.lane.toNat)
    (h8 : (c.env m ex ro ret).load 6 8 8 = BitVec.ofNat 64 w.c1.lane.toNat)
    (h16 : (c.env m ex ro ret).load 6 16 8 = BitVec.ofNat 64 w.c2.lane.toNat) :
    WordE m'.dmem (c.slot 1024) w ∧ WordE m'.dmem (c.slot 1680) w := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have one : ∀ {o off q : Nat}, o + 8 + 8 ≤ frameBytes →
      (∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (.load 6 off 8, i)) →
      (c.env m ex ro ret).load 6 off 8 = BitVec.ofNat 64 q → q < 2 ^ 64 →
      WordAt m'.dmem (c.slot o) 8 q := by
    intro o off q hle hw hl hq
    have hv : ((Sym.load 6 off 8).eval (c.env m ex ro ret)).toNat < 256 ^ 8 := by
      show ((c.env m ex ro ret).load 6 off 8).toNat < _
      rw [hl, E1.toNat_ofNat_lt hq]; exact Nat.lt_of_lt_of_eq hq (by norm_num)
    have := E3.wordAt_of_write hm hb0 (o := o + 8) (n := 8) hle hw hv
    rwa [show (Sym.load 6 off 8).eval (c.env m ex ro ret) = _ from hl, E1.toNat_ofNat_lt hq,
      slot_eq c o] at this
  obtain ⟨s0', s1', s2', s3', s4', s5'⟩ := hS
  have l0 := w.c0.lane.toNat_lt
  have l1 := w.c1.lane.toNat_lt
  have l2 := w.c2.lane.toNat_lt
  exact ⟨wordE_of_slots (one (o := 1024) (by decide) s0' h0 l0) (one (o := 1024 + 8) (by decide) s1' h8 l1)
      (one (o := 1024 + 16) (by decide) s2' h16 l2),
    wordE_of_slots (one (o := 1680) (by decide) s3' h0 l0) (one (o := 1680 + 8) (by decide) s4' h8 l1)
      (one (o := 1680 + 16) (by decide) s5' h16 l2)⟩

/-! ## The reads -/

/-- **A cell's read** (`4981`, `two`; `5190`), the read cell `a` covered in `rr`, the other `b` in
`ro` (and `ri`): its walk, `Mem::grow`'s call and return walk, the put's walks (`cell_put`). Not
written: `Mem::link` (`hlinkM`), or from `4981` on to `5190` (`hnext`); written: the other cell
covered (`Mem::grow`), the put of the read cell's word (`hput`). -/
theorem cell_read {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    {st : MachineState} (H : ModeRun c s0 L m0 o1 a2 a3 s st.data) (two : Bool)
    {rr ro ri : Reg64} {a b j jG jP jSp iSp jCf iCf : Nat}
    {cR cG cP cS cC c46 : List Nat} {lv lvG lvP lvS lvC lv46 : List Leaf} {Sg Ssp Scf : SState}
    (hw : NativeRustcX64.Sym.run ExecuteMem.code jt cR j (sRead rr) = some lv)
    (hk : readLeaves two rr ro jG jP lv = true)
    (hwg : NativeRustcX64.Sym.run ExecuteMem.code jt [] jG sNone =
      some [⟨[], Sg, .call memGrowLabel (jG + 1)⟩]) (hSg : callLeaf Sg = true)
    (hwG : NativeRustcX64.Sym.run ExecuteMem.code jt cG (jG + 1) sNone = some lvG)
    (hkG : growLeaves ro jP lvG = true)
    (hwP : NativeRustcX64.Sym.run ExecuteMem.code jt cP jP (sPut ro) = some lvP)
    (hkP : putLeaves cellKind ri jSp jCf lvP = true)
    (hwSp : NativeRustcX64.Sym.run ExecuteMem.code jt [] jSp sNone =
      some [⟨[], Ssp, .call memSpreadLabel iSp⟩]) (hSsp : callLeaf Ssp = true)
    (hwS : NativeRustcX64.Sym.run ExecuteMem.code jt cS iSp sNone = some lvS)
    (hkS : okLeaves (.load 0 152 8) lvS = true ∧ errLeaves (.load 0 152 8) lvS = true)
    (hwCf : NativeRustcX64.Sym.run ExecuteMem.code jt [] jCf sNone =
      some [⟨[], Scf, .call memConflictLabel iCf⟩]) (hScf : callLeaf Scf = true)
    (hwC : NativeRustcX64.Sym.run ExecuteMem.code jt cC iCf sNone = some lvC)
    (hkC : errLeaves (.load 0 152 8) lvC = true)
    (hw46 : NativeRustcX64.Sym.run ExecuteMem.code jt c46 5246 sNone = some lv46)
    (hk46 : okLeaves (.reg .rax) lv46 = true)
    (hroK : ro ∈ cellRegs4) (hriK : ri ∈ cellRegs4)
    (hpc : st.pc = Host.addrOf (k + j)) (hregs : CellRegs c a2 a3 st.data)
    (hrr : reg st.data rr = BitVec.ofNat 64 a) (hro : reg st.data ro = BitVec.ofNat 64 b)
    (hri : reg st.data ri = BitVec.ofNat 64 b)
    (hrax : reg st.data .rax = BitVec.ofNat 64 s.mem.used) (hlt : a < s.mem.used)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hgrow : MemGrowSpec c.rt c.S) (hlink : MemLinkSpec c.rt c.S) (hlen : ∀ j, (s.mem.links j).length < 2 ^ 59)
    (hconf : MemConflictSpec c.rt c.S) (hspread : MemSpreadSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {x : Mem GPow}
    (hput : (s.mem.cells a).state = .written →
      derefMode x s0.r a2 a3 .cell = s.mem.put b (s.mem.cells a).word)
    (hlinkM : (s.mem.cells a).state ≠ .written → (two = true → s.mem.used ≤ b) →
      derefMode x s0.r a2 a3 .cell = .ok (s.mem.link a2 a3))
    (hnext : two = true → ∀ st' : MachineState, st'.pc = Host.addrOf (k + 5190) →
      ModeRun c s0 L m0 o1 a2 a3 s st'.data → CellRegs c a2 a3 st'.data →
      reg st'.data .rax = BitVec.ofNat 64 s.mem.used → (s.mem.cells a).state ≠ .written →
      b < s.mem.used → Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 .cell a2 a3 x) st') :
    Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 .cell a2 a3 x) st := by
  have hon := H.run.on
  have hnw := hon.frame_noWrap
  have E := hon.cellEnv hlt 0
  have hm := hon.readMatch hlt ha hrr hregs.1
  have hex : (E3.cellEx s.hm a).map (·.2) = [8, 32] := rfl
  have hu64 : s.mem.used < 2 ^ 64 := by
    have := E1.wordAt_lt hon.held.mem.mem.used; simpa using this
  have hule := hon.held.mem.mem.usedLe
  have hpgA : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact E.pg
  have h2l : a2 < 2 ^ 32 := by have := H.lt2; unfold maxCells at this; omega
  have h3l : a3 < 2 ^ 32 := by have := H.lt3; unfold maxCells at this; omega
  have hst : wrS.eval (c.env st.data (E3.cellEx s.hm a) [5] 0) =
      decide (stateCode (s.mem.cells a).state = 2) := wrS_eval E.state (stateCode_lt _)
  have hge : (geS ro).eval (c.env st.data (E3.cellEx s.hm a) [5] 0) = decide (s.mem.used ≤ b) :=
    geS_eval hrax hro hu64 (by omega)
  have hpgR : (pgS rr).eval (c.env st.data (E3.cellEx s.hm a) [5] 0) =
      decide (a / pageCells < s.mem.pages) := pageC_eval hrr ha E.pages E.pages64
  have hpgO : (pgS ro).eval (c.env st.data (E3.cellEx s.hm a) [5] 0) =
      decide (b / pageCells < s.mem.pages) := pageC_eval hro hb E.pages E.pages64
  have hall := List.all_eq_true.mp hk
  refine walk_cases hpl hw E.wf (fun lf hlf ↦ retOk_at (Bool.and_eq_true_iff.mp (hall lf hlf)).1)
    hpc hm fun lf hlf st' ⟨hm', hc, hpc'⟩ ↦ ?_
  have hk' := (Bool.and_eq_true_iff.mp (hall lf hlf)).2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk'
  -- The conditions' meaning.
  have notWr : hasC lf.conds (.not wrS, true) = true → (s.mem.cells a).state ≠ .written :=
    fun h1 hw' ↦ by
      have := condC_of hc h1
      change (!wrS.eval _) = true at this
      rw [hst, (stateCode_eq_two _).mpr hw'] at this
      simp at this
  have isWr : hasC lf.conds (.not wrS, false) = true → (s.mem.cells a).state = .written :=
    fun h1 ↦ by
      have := condC_of hc h1
      change (!wrS.eval _) = false at this
      rw [hst] at this
      exact (stateCode_eq_two _).mp (by simpa using this)
  have geT : hasC lf.conds (geS ro, true) = true → s.mem.used ≤ b := fun h1 ↦ by
    have := condC_of hc h1; rw [hge] at this; simpa using this
  have geF : hasC lf.conds (geS ro, false) = true → b < s.mem.used := fun h1 ↦ by
    have := condC_of hc h1; rw [hge] at this; simp at this; omega
  have spillRun : ∀ {lim : List (Nat × Nat × Nat)}, spillLeaf lf.S lim →
      frameFree false [5] lim = true → countFree lim [8, 32] = true →
      slotOff 720 8 lim [8, 32] = true → ModeRun c s0 L m0 o1 a2 a3 s st'.data :=
    fun hS hff hcnt h720 ↦ H.leaf E.wf hm' hS.1 hS.2.1 hff (by simp) (by rw [hex]; exact hcnt)
      (by rw [hex]; exact h720)
  have hR4 : ∀ {S : SState}, keeps S cellRegs4 →
      Match (c.env st.data (E3.cellEx s.hm a) [5] 0) S st'.data →
      ∀ r ∈ cellRegs4, reg st'.data r = reg st.data r := fun hk4 hm4 ↦ keeps_regs hm4 hk4
  rcases hk' with ((((hA | ⟨hB1, hB2⟩) | ⟨⟨⟨hst5, hw0⟩, htwo⟩, hL⟩) |
      ⟨⟨⟨⟨htw, hst5⟩, hw0⟩, hg0⟩, hN⟩) | ⟨⟨⟨hstG, hw1⟩, hg1⟩, hG⟩) | ⟨⟨⟨hstP, hw1⟩, hg1⟩, hP⟩
  · -- The read cell's page past the table: excluded.
    exfalso
    have := condC_of hc hA
    change (!(pgS rr).eval _) = true at this
    rw [hpgR] at this
    simp at this
    omega
  · -- The other cell's page past the table, the cell covered: excluded.
    exfalso
    have hlt' := geF hB2
    have := condC_of hc hB1
    change (!(pgS ro).eval _) = true at this
    rw [hpgO] at this
    simp at this
    have : b / pageCells < s.mem.pages := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; omega
    omega
  · -- Not written: `Mem::link`.
    rw [hst5] at hpc'
    have hnw' := notWr hw0
    have hle : two = true → s.mem.used ≤ b := fun ht ↦ by
      rw [ht] at htwo
      simp only [Bool.not_true, Bool.false_eq_true, false_or] at htwo
      exact geT htwo
    obtain ⟨hS, hrdi, hrsi, hrdx, hk2⟩ := hL
    have H' := spillRun hS (by decide) (by decide) (by decide)
    refine link_step hpl h0 H' hpc' ((hm'.regs .rdi _ hrdi).trans (ptr2_eval _ _ _ _))
      (u32Arg_of ((hm'.regs .rsi _ hrsi).trans (trunc32_eval hregs.2.2.1 h2l)) h2l)
      (u32Arg_of ((hm'.regs .rdx _ hrdx).trans (trunc32_eval hregs.2.2.2.2.2 h3l)) h3l)
      ((keeps_regs hm' hk2 .r13 (by simp)).trans hregs.2.1)
      ((keeps_regs hm' hk2 .r15 (by simp)).trans hregs.2.2.2.1) hlink hlen hbaby ModesPost.stop
      fun st'' hpc'' s' hT hmem ↦ .done _ (.inl ⟨hpc'', s', hT, by rw [hmem]; exact hlinkM hnw' hle⟩)
  · -- Not written, the other cell covered: its read.
    rw [hst5] at hpc'
    obtain ⟨hS, hkc, hkx⟩ := hN
    have H' := spillRun hS (by decide) (by decide) (by decide)
    have r4 := hR4 (cellKept_4 hkc) hm'
    refine hnext htw st' hpc' H' ⟨(hm'.regs .r11 _ hkc.1).trans (ptr2_eval _ _ _ _),
      (r4 .r13 (by simp)).trans hregs.2.1, (r4 .r14 (by simp)).trans hregs.2.2.1,
      (r4 .r15 (by simp)).trans hregs.2.2.2.1,
      (keeps_regs hm' hkc.2 .r10 (by simp)).trans hregs.2.2.2.2.1,
      (r4 .rbx (by simp)).trans hregs.2.2.2.2.2⟩
      ((keeps_regs hm' hkx .rax (by simp)).trans hrax) (notWr hw0) (geF hg0)
  · -- Written, the other cell not covered: `Mem::grow`, then the put.
    rw [hstG] at hpc'
    have hwr := isWr hw1
    have hle := geT hg1
    obtain ⟨hS, hsp, hkc, hrdi, hrsi⟩ := hG
    have H' := spillRun hS (by decide) (by decide) (by decide)
    have r4 := hR4 (cellKept_4 hkc) hm'
    obtain ⟨hv1, hv2⟩ := spills_wordE hm' hsp E.l0 E.l8 E.l16
    have hrdi' : reg st'.data .rdi = c.ma := (hm'.regs .rdi _ hrdi).trans (ptr2_eval _ _ _ _)
    have hrsi' : reg st'.data .rsi = BitVec.ofNat 64 b := (hm'.regs .rsi _ hrsi).trans hro
    have hbN : (BitVec.ofNat 64 b).toNat = b := E1.toNat_ofNat_lt (by omega)
    refine H'.call (Wc := fun _ ↦ False) (eb := []) (x' := s.mem.grow b) (rt := fun _ _ ↦ True)
      hpl h0 hwg hSg hpc' (hgrow s.σ s.hm s.mem s.tb).at
      (fun m1 hr _ _ hpre ↦ ⟨by rw [hr .rdi (by decide), hrdi']; exact hpre,
        by rw [hr .rsi (by decide), hrsi', hbN]; exact hb,
        by rw [hr .rsi (by decide), hrsi', hbN]; exact hle⟩)
      (fun m1 m'' hr hq ↦ by
        rw [hr .rdi (by decide), hrdi', hr .rsi (by decide), hrsi', hbN] at hq
        exact hq)
      (fun p hp ↦ hp.elim) hbaby (fun _ h ↦ ModesPost.stop _ (.inl h))
      fun st2 hpc2 σ' hm2 tb' hrun _ _ _ _ hkeep hsaved ↦ ?_
    have H2 := hrun rfl
    have hon2 := H2.run.on
    obtain ⟨hwf2, hmm2⟩ := hon2.none_match 0
    have hro2 : reg st2.data ro = BitVec.ofNat 64 b :=
      (hsaved ro (saved_4 ro hroK)).trans ((r4 ro hroK).trans hro)
    have hgu : (s.mem.grow b).used = b + 1 := rfl
    have hpg2 : (pgS ro).eval (c.env st2.data [] [] 0) =
        decide (b / pageCells < (s.mem.grow b).pages) :=
      pageC_eval hro2 hb (E3.mem_load (o := 16) hon2.held.mem.mem.pages.len)
        (by have := E1.wordAt_lt hon2.held.mem.mem.pages.len; simpa using this)
    have hpgB : b / pageCells < (s.mem.grow b).pages := by
      have h' : (s.mem.grow b).used ≤ pageCells * (s.mem.grow b).pages := hon2.held.mem.mem.usedLe
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; omega
    have hallG := List.all_eq_true.mp hkG
    refine walk_cases hpl hwG hwf2
      (fun lf hlf ↦ retOk_at (Bool.and_eq_true_iff.mp (hallG lf hlf)).1) hpc2 hmm2
      fun lf2 hlf2 st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_
    have hk2 := (Bool.and_eq_true_iff.mp (hallG lf2 hlf2)).2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk2
    rcases hk2 with hE | ⟨⟨hst3, -⟩, hS3, hpr⟩
    · exfalso
      have := condC_of hc3 hE
      rw [hpg2] at this
      simp at this
      omega
    rw [hst3] at hpc3
    have H3 := H2.leaf hwf2 hm3 hS3.1 hS3.2.1 (by decide) (by simp) (by decide) (by decide)
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwf2 (mem_nil_of_within hS3.2.1)
    have keepW : ∀ {o : Nat}, o + 24 ≤ walkFrame → WordE st'.data.dmem (c.slot o) (s.mem.cells a).word →
        WordE st3.data.dmem (c.slot o) (s.mem.cells a).word := fun hle' hv ↦
      wordE_keepF hnw hle' (fun p hp ↦ by rw [hd3]; exact hkeep p hp id) hv
    have r3 : ∀ r ∈ cellRegs4, reg st3.data r = reg st.data r := fun r hr ↦
      (keeps_regs hm3 (cellKept_4 hpr.1) r hr).trans ((hsaved r (saved_4 r hr)).trans (r4 r hr))
    have hro3 : reg st3.data ro = BitVec.ofNat 64 b := (r3 ro hroK).trans hro
    exact cell_put hpl h0 H3 hwP hkP hwSp hSsp hwS hkS hwCf hScf hwC hkC hw46 hk46 hpc3
      (by rw [hgu]; omega) hb hro3 ((r3 ri hriK).trans hri)
      ((hm3.regs .r11 _ hpr.1.1).trans (ptr2_eval _ _ _ _))
      ((hm3.regs .r12 _ hpr.2).trans (E3.pageS_eval hro2 hb))
      ((r3 .r13 (by simp)).trans hregs.2.1) ((r3 .r15 (by simp)).trans hregs.2.2.2.1)
      (keepW (by decide) hv1) (keepW (by decide) hv2) hconf hspread hbaby
      (by rw [hput hwr, ← put_ensure, ensure_ge hle])
  · -- Written, the other cell covered: the put.
    rw [hstP] at hpc'
    obtain ⟨hS, hsp, hpr⟩ := hP
    have H' := spillRun hS (by decide) (by decide) (by decide)
    have r4 := hR4 (cellKept_4 hpr.1) hm'
    obtain ⟨hv1, hv2⟩ := spills_wordE hm' hsp E.l0 E.l8 E.l16
    exact cell_put hpl h0 H' hwP hkP hwSp hSsp hwS hkS hwCf hScf hwC hkC hw46 hk46 hpc'
      (geF hg1) hb ((r4 ro hroK).trans hro) ((r4 ri hriK).trans hri)
      ((hm'.regs .r11 _ hpr.1.1).trans (ptr2_eval _ _ _ _))
      ((hm'.regs .r12 _ hpr.2).trans (E3.pageS_eval hro hb))
      ((r4 .r13 (by simp)).trans hregs.2.1) ((r4 .r15 (by simp)).trans hregs.2.2.2.1)
      hv1 hv2 hconf hspread hbaby (hput (isWr hw1))

/-! ## `Cell2Ok`, `Cell3Ok` -/

/-- **The cell `a2` not written, `a3` covered** (`5190`), from the callees' contracts. -/
theorem cell3_ok (hgrow : MemGrowSpec c.rt c.S) (hlink : MemLinkSpec c.rt c.S)
    (hconf : MemConflictSpec c.rt c.S) (hspread : MemSpreadSpec c.rt c.S) : Cell3Ok c := by
  intro s0 s L m0 o1 a2 a3 k st hpl h0 H hlen hpc hregs hrax h2 hlt
  have h2l : a2 < 2 ^ 32 := by have := H.lt2; unfold maxCells at this; omega
  have h3l : a3 < 2 ^ 32 := by have := H.lt3; unfold maxCells at this; omega
  exact cell_read hpl h0 H false (rr := .r15) (ro := .r13) (ri := .r14) (a := a3) (b := a2)
    w5190 (read_kinds.2.1 _ w5190) wC6949 (call_leaves _ (by simp)) w6950
    (read_kinds.2.2.2 _ w6950) w5216 (put_kinds.2 _ w5216) wC6969 (call_leaves _ (by simp)) w6970
    (ret_kinds.2.2.2.1 _ w6970) wC6913 (call_leaves _ (by simp)) w6914 (ret_kinds.2.1 _ w6914)
    w5246 (ret_kinds.2.2.2.2 _ w5246) (by simp) (by simp) hpc hregs hregs.2.2.2.1 hregs.2.1
    hregs.2.2.1 hrax hlt h3l h2l hgrow hlink hlen hconf hspread babyBlocksPos
    (fun hw ↦ by
      show s.mem.derefCell a2 a3 = _
      rw [derefCell_put3 h2 (by rw [isWritten_of_lt hlt, hw]; rfl), word_of_lt hlt])
    (fun hnw _ ↦ derefCell_link h2 (by
      rw [isWritten_of_lt hlt]
      cases h : (s.mem.cells a3).state <;> simp_all))
    (fun h ↦ absurd h (by decide))

/-- **The cell `a2` covered** (`4981`), from the callees' contracts and `Cell3Ok`. -/
theorem cell2_ok (hgrow : MemGrowSpec c.rt c.S) (hlink : MemLinkSpec c.rt c.S)
    (hconf : MemConflictSpec c.rt c.S) (hspread : MemSpreadSpec c.rt c.S) (cell3 : Cell3Ok c) :
    Cell2Ok c := by
  intro s0 s L m0 o1 a2 a3 k st hpl h0 H hlen hpc hregs hrax hlt
  have h2l : a2 < 2 ^ 32 := by have := H.lt2; unfold maxCells at this; omega
  have h3l : a3 < 2 ^ 32 := by have := H.lt3; unfold maxCells at this; omega
  have notW : (s.mem.cells a2).state ≠ .written → s.mem.isWritten a2 = false := fun hnw ↦ by
    rw [isWritten_of_lt hlt]
    cases h : (s.mem.cells a2).state <;> simp_all
  exact cell_read hpl h0 H true (rr := .r13) (ro := .r15) (ri := .rbx) (a := a2) (b := a3)
    w4981 (read_kinds.1 _ w4981) wC6937 (call_leaves _ (by simp)) w6938
    (read_kinds.2.2.1 _ w6938) w5007 (put_kinds.1 _ w5007) wC5043 (call_leaves _ (by simp)) w5044
    (ret_kinds.2.2.1 _ w5044) wC6868 (call_leaves _ (by simp)) w6869 (ret_kinds.1 _ w6869)
    w5246 (ret_kinds.2.2.2.2 _ w5246) (by simp) (by simp) hpc hregs hregs.2.1 hregs.2.2.2.1
    hregs.2.2.2.2.2 hrax hlt h2l h3l hgrow hlink hlen hconf hspread babyBlocksPos
    (fun hw ↦ by
      show s.mem.derefCell a2 a3 = _
      rw [derefCell_put2 (by rw [isWritten_of_lt hlt, hw]; rfl), word_of_lt hlt])
    (fun hnw hle ↦ derefCell_link (notW hnw) (isWritten_of_ge (hle rfl)))
    (fun _ st' hpc' H' hregs' hrax' hnw hlt3 ↦ cell3 hpl h0 H' hlen hpc' hregs' hrax' (notW hnw) hlt3)

end

#guard_axioms cell3_ok
#guard_axioms cell2_ok

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
