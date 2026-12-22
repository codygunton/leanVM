module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellRead
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Pow
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowLoads
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the modes (`ModesOk`)

`modes_step`: from the dispatch (`4854`) in `AtMode`, the mode's byte at `448(%rsp)` picks `Cell`
(`a2`, then `a3`, against `used`: `cell2_step`, `cell3_step`, `link_step`), `Pc` or `Fp`.
`modesOk`: `ModesOk` from the callees' contracts.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (u32Arg)
open LeanVM.Semantics (DerefMode)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Hints (maxIndex)

@[expose] public section

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 m : MachineData} {o1 o2 o3 a2 : Nat}
  {mode : DerefMode}

/-- **The modes**, from the dispatch (`4854`). -/
theorem modes_step {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    (hA : AtMode c s0 L m0 o1 o2 o3 mode a2 s m)
    (hlink : MemLinkSpec c.rt c.S) (hgrow : MemGrowSpec c.rt c.S) (hspread : MemSpreadSpec c.rt c.S)
    (hconf : MemConflictSpec c.rt c.S) (hext : MemExtendSpec c.rt c.S) (hnote : MemNoteSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (cell2_step : Cell2Ok c) (cell3_step : Cell3Ok c) (hpow : PowOk c) :
    Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 mode a2 (s0.r.fp + o3) s.mem)
      ⟨m, Host.addrOf (k + 4854)⟩ := by
  have H := hA.toRun
  obtain ⟨hwf, hm⟩ := H.run.on.none_match 0
  have hmc : maxCells = 2 ^ 28 := rfl
  have h2l : a2 < 2 ^ 32 := by have := hA.lt2; omega
  have h3l : s0.r.fp + o3 < 2 ^ 32 := by have := hA.lt3; omega
  have e14 := trunc32_eval (env := c.env m [] [] 0) (r := .r14)
    (show (c.env m [] [] 0).regs .r14 = _ from hA.regs.1) h2l
  have e10 := trunc32_eval (env := c.env m [] [] 0) (r := .r10)
    (show (c.env m [] [] 0).regs .r10 = _ from hA.regs.2.1) h3l
  have hu : (c.env m [] [] 0).load 2 736 8 = BitVec.ofNat 64 s.mem.used :=
    E3.mem_load H.run.on.held.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by
    have := E1.wordAt_lt H.run.on.held.mem.mem.used; simpa using this
  have hmb : (c.env m [] [] 0).load 0 456 1 = BitVec.ofNat 64 (derefModeByte mode) :=
    E3.slot_load (o := 448) hA.modeByte
  have hmb256 : derefModeByte mode < 256 := by cases mode <;> decide
  -- The dispatch's tests.
  have le2 : ∀ b, (SBool.or (.cmp .ult .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r14)))
      (.cmp .eq .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r14)))).eval (c.env m [] [] 0) = b →
      (s.mem.used ≤ a2 ↔ b = true) := fun b hb ↦ by
    rw [usedLe_eval hu e14 hu64 (by omega)] at hb; subst hb; simp
  have le3 : ∀ b, (SBool.or (.cmp .ult .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r10)))
      (.cmp .eq .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r10)))).eval (c.env m [] [] 0) = b →
      (s.mem.used ≤ s0.r.fp + o3 ↔ b = true) := fun b hb ↦ by
    rw [usedLe_eval hu e10 hu64 (by omega)] at hb; subst hb; simp
  have isCell : (SBool.not (.cmp .eq .W32 (.un (.zext .W8) .W32 (.un (.zext .W8) .W32
      (.load 0 456 1))) (.lit 1))).eval (c.env m [] [] 0) = true →
      (SBool.cmp .eq .W32 (.un (.zext .W8) .W32 (.un (.zext .W8) .W32 (.load 0 456 1)))
      (.lit 2)).eval (c.env m [] [] 0) = false → mode = .cell := fun h1 h2 ↦ by
    have h1' : (SBool.cmp .eq .W32 (.un (.zext .W8) .W32 (.un (.zext .W8) .W32 (.load 0 456 1)))
        (.lit 1)).eval (c.env m [] [] 0) = false := by
      simpa [SBool.eval] using h1
    rw [modeByte_eval hmb hmb256 (by decide)] at h1' h2
    cases mode <;> simp_all [derefModeByte]
  obtain ⟨hrsp, hw0, hw1, hw7⟩ := d_leaves
  -- `Pc` and `Fp`: the mode, `k`, its stride against the strides' count.
  have isFp : (SBool.cmp .eq .W32 (.un (.zext .W8) .W32 (.un (.zext .W8) .W32 (.load 0 456 1)))
      (.lit 2)).eval (c.env m [] [] 0) = true → mode = .fp := fun h2 ↦ by
    rw [modeByte_eval hmb hmb256 (by decide)] at h2
    cases mode <;> simp_all [derefModeByte]
  have isPc : (SBool.not (.cmp .eq .W32 (.un (.zext .W8) .W32 (.un (.zext .W8) .W32
      (.load 0 456 1))) (.lit 1))).eval (c.env m [] [] 0) = false → mode = .pc := fun h1 ↦ by
    have h1' : (SBool.cmp .eq .W32 (.un (.zext .W8) .W32 (.un (.zext .W8) .W32 (.load 0 456 1)))
        (.lit 1)).eval (c.env m [] [] 0) = true := by simpa [SBool.eval] using h1
    rw [modeByte_eval hmb hmb256 (by decide)] at h1'
    cases mode <;> simp_all [derefModeByte]
  have hfp : (c.env m [] [] 0).load 0 56 8 = BitVec.ofNat 64 s0.r.fp :=
    E3.slot_load (o := 48) H.run.iter.2.2.2.2.1
  have hfpl : s0.r.fp < 2 ^ 28 := by have := hA.lt3; omega
  have hpcI : s0.r.pc + 2 < maxIndex :=
    Nat.lt_of_le_of_lt (by have := hA.pcLt; omega) (c.K.shared_size _ _ _ _ _ h0.held.shared)
  have hmI : maxIndex = 2 ^ 30 := rfl
  have h13 : reg m .r13 = BitVec.ofNat 64 (s0.r.pc + 2) := hA.regs.2.2
  have hns : s.mem.g.strides.size < 2 ^ 64 := by
    have := E1.wordAt_lt H.run.on.held.gp.1.2.2.1; simpa using this
  have hl64 : (c.env m [] [] 0).load 2 64 8 = BitVec.ofNat 64 s.mem.g.strides.size :=
    H.run.on.l64
  have shrFp : (Sym.bin .shr .W32 (.load 0 56 8) (.lit 6)).eval (c.env m [] [] 0) =
      BitVec.ofNat 64 (s0.r.fp / 64) := by
    apply BitVec.eq_of_toNat_eq
    simp [Sym.eval, BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, hfp,
      Nat.shiftRight_eq_div_pow]
    omega
  have shrPc : (Sym.bin .shr .W64 (.reg .r13) (.lit 6)).eval (c.env m [] [] 0) =
      BitVec.ofNat 64 ((s0.r.pc + 2) / 64) := by
    apply BitVec.eq_of_toNat_eq
    show (BinOp.apply .shr .W64 (reg m .r13) (BitVec.ofNat 64 6)).toNat = _
    simp [BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, h13, Nat.shiftRight_eq_div_pow]
    omega
  have covE : ∀ {x : Sym} {q : Nat}, x.eval (c.env m [] [] 0) = BitVec.ofNat 64 q → q < 2 ^ 64 →
      (SBool.not (.cmp .ult .W64 x (.load 2 64 8))).eval (c.env m [] [] 0) =
        !decide (q < s.mem.g.strides.size) := by
    intro x q hx hq
    show (!(CmpOp.apply .ult .W64 (x.eval _) ((c.env m [] [] 0).load 2 64 8))) = _
    rw [hx, hl64]
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
      E1.toNat_ofNat_lt hq, E1.toNat_ofNat_lt hns]
  have ptr48 : (Sym.ptr 2 48).eval (c.env m [] [] 0) = c.ma + 48#64 :=
    eval_ptr (c.env_base_fixed m [] [] 0 (j := 2) (r := (c.ma, memBytes)) rfl) 48
  obtain ⟨hpR, hpF, hpP, hdi0, hsi0, hdi6, hsi6⟩ := d_pow
  have powRegs : ∀ S ∈ [w4854.S0, w4854.S2, w4854.S6, w4854.S8], ∀ st' : MachineState,
      Match (c.env m [] [] 0) S st'.data → reg st'.data .r11 = c.ma ∧
        reg st'.data .r13 = BitVec.ofNat 64 (s0.r.pc + 2) ∧ reg st'.data .r14 = BitVec.ofNat 64 a2 ∧
        reg st'.data .r15 = BitVec.ofNat 64 (s0.r.fp + o3) := fun S hS st' hm' ↦ by
    obtain ⟨h11, h13', h14, h15⟩ := hpR S hS
    exact ⟨(hm'.regs .r11 _ h11).trans (ptr2_eval _ _ _ _), (hm'.regs .r13 _ h13').trans h13,
      (hm'.regs .r14 _ h14).trans hA.regs.1, (hm'.regs .r15 _ h15).trans e10⟩
  obtain ⟨hcell, hrdi3, hrsi3, hrdx3⟩ := d_cell
  -- The cell leaves' registers.
  have cellRegs : ∀ S ∈ [w4854.S3, w4854.S4, w4854.S5], ∀ st' : MachineState,
      Match (c.env m [] [] 0) S st'.data → CellRegs c a2 (s0.r.fp + o3) st'.data := by
    intro S hS st' hm'
    obtain ⟨h11, h13, h14, h15, h10, hbx, -⟩ := hcell S hS
    exact ⟨(hm'.regs .r11 _ h11).trans (ptr2_eval _ _ _ _), (hm'.regs .r13 _ h13).trans e14,
      (hm'.regs .r14 _ h14).trans hA.regs.1, (hm'.regs .r15 _ h15).trans e10,
      (hm'.regs .r10 _ h10).trans hA.regs.2.1, (hm'.regs .rbx _ hbx).trans hA.regs.2.1⟩
  refine walk_then hpl w4854 hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial⟩ rfl hm ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- `Fp`, `k`'s stride not covered: `GPow::extend`.
    rintro st' ⟨hm', hc, hpc'⟩
    obtain ⟨c1, c2, -⟩ := hc
    have hmode := isFp c2
    subst hmode
    rw [covE shrFp (by omega)] at c1
    have hnc : s.mem.g.strides.size ≤ s0.r.fp / 64 := by simpa using c1
    have H' := H.leaf hwf hm' (hrsp _ (by simp)) (hw0 _ (by simp)) (by decide) (by simp) (by decide)
      (by decide)
    obtain ⟨r11, r13, r14, r15⟩ := powRegs _ (by simp) st' hm'
    exact extend_step hpl (by decide) h0 H' hpc' ((hm'.regs .rdi _ hdi0).trans ptr48)
      ((hm'.regs .rsi _ hsi0).trans hfp) r13 r14 r15
      ((hm'.regs .r12 _ (hpF _ (by simp))).trans shrFp) (by show s0.r.fp < _; omega) hnc
      hext hbaby hpow
  · -- `Fp`, past the strides: `panic_bounds_check`.
    rintro st' ⟨hm', -, hpc'⟩
    have H' := H.leaf hwf hm' (hrsp _ (by simp)) hw1 (by decide) (by simp) (by decide) (by decide)
    exact H'.run.on.panic hpl wC8376 boundsCheck_stop hpc' ModesPost.stop
  · -- `Fp`.
    rintro st' ⟨hm', hc, hpc'⟩
    obtain ⟨c1, -, c2, -⟩ := hc
    have hmode := isFp c2
    subst hmode
    rw [covE shrFp (by omega)] at c1
    have hcv : s0.r.fp / 64 < s.mem.g.strides.size := by simpa using c1
    have H' := H.leaf hwf hm' (hrsp _ (by simp)) (hw0 _ (by simp)) (by decide) (by simp) (by decide)
      (by decide)
    obtain ⟨r11, r13, r14, r15⟩ := powRegs _ (by simp) st' hm'
    exact hpow (by decide) hpl h0 H' hpc' r11 r13 r14 r15 (by show s0.r.fp < _; omega)
      ((s.mem.g.covers_iff _).mpr hcv)
  · -- `Cell`, neither cell covered: `Mem::link`.
    rintro st' ⟨hm', hc, hpc'⟩
    obtain ⟨c1, c2, c3, c4, -⟩ := hc
    have hmode := isCell c3 c4
    subst hmode
    have hle3 := (le3 _ c1).2 rfl
    have hle2 := (le2 _ c2).2 rfl
    have H' := H.leaf hwf hm' (hrsp _ (by simp)) (hw0 _ (by simp)) (by decide) (by simp) (by decide)
      (by decide)
    obtain ⟨-, h13, -, h15, -, -⟩ := cellRegs _ (by simp) st' hm'
    refine link_step hpl h0 H' hpc' ((hm'.regs .rdi _ hrdi3).trans (ptr2_eval _ _ _ _))
      (u32Arg_of ((hm'.regs .rsi _ hrsi3).trans e14) h2l)
      (u32Arg_of ((hm'.regs .rdx _ hrdx3).trans e10) h3l) h13 h15 hlink hbaby ModesPost.stop
      fun st'' hpc'' s' hT hmem ↦ .done _ (.inl ⟨hpc'', s', hT, ?_⟩)
    rw [hmem]
    exact derefCell_link (isWritten_of_ge hle2) (isWritten_of_ge hle3)
  · -- `Cell`, `a2` not covered, `a3` covered.
    rintro st' ⟨hm', hc, hpc'⟩
    obtain ⟨c1, c2, c3, c4, -⟩ := hc
    have hmode := isCell c3 c4
    subst hmode
    have hlt3 : s0.r.fp + o3 < s.mem.used := by
      have := mt (le3 _ c1).1; simp at this; omega
    have hle2 := (le2 _ c2).2 rfl
    have H' := H.leaf hwf hm' (hrsp _ (by simp)) (hw0 _ (by simp)) (by decide) (by simp) (by decide)
      (by decide)
    exact cell3_step hpl h0 H' hpc' (cellRegs _ (by simp) st' hm')
      ((hm'.regs .rax _ (hcell _ (by simp)).2.2.2.2.2.2).trans hu) (isWritten_of_ge hle2) hlt3
  · -- `Cell`, `a2` covered.
    rintro st' ⟨hm', hc, hpc'⟩
    obtain ⟨c1, c3, c4, -⟩ := hc
    have hmode := isCell c3 c4
    subst hmode
    have hlt2 : a2 < s.mem.used := by
      have := mt (le2 _ c1).1; simp at this; omega
    have H' := H.leaf hwf hm' (hrsp _ (by simp)) (hw0 _ (by simp)) (by decide) (by simp) (by decide)
      (by decide)
    exact cell2_step hpl h0 H' hpc' (cellRegs _ (by simp) st' hm')
      ((hm'.regs .rax _ (hcell _ (by simp)).2.2.2.2.2.2).trans hu) hlt2
  · -- `Pc`, `k`'s stride not covered: `GPow::extend`.
    rintro st' ⟨hm', hc, hpc'⟩
    obtain ⟨c1, c2, -⟩ := hc
    have hmode := isPc c2
    subst hmode
    rw [covE shrPc (by omega)] at c1
    have hnc : s.mem.g.strides.size ≤ (s0.r.pc + 2) / 64 := by simpa using c1
    have H' := H.leaf hwf hm' (hrsp _ (by simp)) (hw0 _ (by simp)) (by decide) (by simp) (by decide)
      (by decide)
    obtain ⟨r11, r13, r14, r15⟩ := powRegs _ (by simp) st' hm'
    exact extend_step hpl (by decide) h0 H' hpc' ((hm'.regs .rdi _ hdi6).trans ptr48)
      ((hm'.regs .rsi _ hsi6).trans h13) r13 r14 r15
      ((hm'.regs .r12 _ (hpP _ (by simp))).trans shrPc) hpcI hnc hext hbaby hpow
  · -- `Pc`, past the strides: `panic_bounds_check`.
    rintro st' ⟨hm', -, hpc'⟩
    have H' := H.leaf hwf hm' (hrsp _ (by simp)) hw7 (by decide) (by simp) (by decide) (by decide)
    exact H'.run.on.panic hpl wC8376 boundsCheck_stop hpc' ModesPost.stop
  · -- `Pc`.
    rintro st' ⟨hm', hc, hpc'⟩
    obtain ⟨c1, -, c2, -⟩ := hc
    have hmode := isPc c2
    subst hmode
    rw [covE shrPc (by omega)] at c1
    have hcv : (s0.r.pc + 2) / 64 < s.mem.g.strides.size := by simpa using c1
    have H' := H.leaf hwf hm' (hrsp _ (by simp)) (hw0 _ (by simp)) (by decide) (by simp) (by decide)
      (by decide)
    obtain ⟨r11, r13, r14, r15⟩ := powRegs _ (by simp) st' hm'
    exact hpow (by decide) hpl h0 H' hpc' r11 r13 r14 r15 hpcI ((s.mem.g.covers_iff _).mpr hcv)

/-- **`ModesOk`** from the callees' contracts and `PowOk` (the `Pc` and `Fp` modes' code from
`4870`, `4926`). -/
theorem modesOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hlink : MemLinkSpec rt S)
    (hgrow : MemGrowSpec rt S) (hspread : MemSpreadSpec rt S) (hconf : MemConflictSpec rt S)
    (hext : MemExtendSpec rt S) (hnote : MemNoteSpec rt S) (hbaby : BabyBlocksPos)
    (hpow : ∀ c : Ctx, c.K = K → c.rt = rt → c.S = S → PowOk c) : ModesOk K rt S := by
  intro k hpl c s0 L o1 o2 o3 mode m0 a2 s m hK hrt hS h0 hA
  subst hK hrt hS
  have c3 := cell3_ok (c := c) hgrow hlink hconf hspread hbaby
  exact modes_step hpl h0 hA hlink hgrow hspread hconf hext hnote hbaby
    (cell2_ok (c := c) hgrow hlink hconf hspread hbaby c3) c3 (hpow c rfl rfl rfl)

end

#guard_axioms modesOk

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
