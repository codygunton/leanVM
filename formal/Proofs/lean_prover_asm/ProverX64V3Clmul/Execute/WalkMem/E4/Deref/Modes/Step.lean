module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Cell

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

@[expose] public section

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 m : MachineData} {o1 o2 o3 a2 : Nat}
  {mode : DerefMode}

omit [Host] in
/-- A `u32` register's argument. -/
theorem u32Arg_of {m : MachineData} {r : Reg64} {a : Nat} (h : reg m r = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 32) : u32Arg m r = a := by
  unfold u32Arg
  rw [h]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **The modes**, from the dispatch (`4854`). -/
theorem modes_step {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    (hA : AtMode c s0 L m0 o1 o2 o3 mode a2 s m)
    (hlink : MemLinkSpec c.rt c.S) (hgrow : MemGrowSpec c.rt c.S) (hspread : MemSpreadSpec c.rt c.S)
    (hconf : MemConflictSpec c.rt c.S) (hext : MemExtendSpec c.rt c.S) (hnote : MemNoteSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (cell2_step : Cell2Ok c) (cell3_step : Cell3Ok c) :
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
    sorry
  · -- `Fp`, past the strides: `panic_bounds_check`.
    rintro st' ⟨hm', -, hpc'⟩
    have H' := H.leaf hwf hm' (hrsp _ (by simp)) hw1 (by decide) (by simp) (by decide) (by decide)
    exact H'.run.on.panic hpl wC8376 boundsCheck_stop hpc' ModesPost.stop
  · -- `Fp`.
    sorry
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
    sorry
  · -- `Pc`, past the strides: `panic_bounds_check`.
    rintro st' ⟨hm', -, hpc'⟩
    have H' := H.leaf hwf hm' (hrsp _ (by simp)) hw7 (by decide) (by simp) (by decide) (by decide)
    exact H'.run.on.panic hpl wC8376 boundsCheck_stop hpc' ModesPost.stop
  · -- `Pc`.
    sorry

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
