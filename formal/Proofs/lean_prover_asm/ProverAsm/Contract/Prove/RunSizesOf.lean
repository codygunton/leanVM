module

public import ProverAsm.Contract.Prove.CallerPlaces
import ProverAsm.Contract.Prove.CommitSizes
import ProverAsm.Heavy

/-!
# The bounds on the run's sizes

`RunSizes` at `prove_execution`'s call, from what is known of the run (`RunKnownAt`): the program has `2^logSize`
instructions with `logSize < 30`, the memory `2^κ` cells with `κ ≤ maxLogMem`, and each table at most one row for each
of the at most `2^30` steps. So `LayoutPre` asks nothing that the run does not give.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Execution Blocks)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

public section

variable {Block : Type} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {e : Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {program : ProverAsm.Model.Shim.Program} {ks : Blocks}
  {bl ebl : List HeapBlock} {m : MachineData}

/-- **`RunSizes` from the run.** `hp`, `he`: the program at RSI and the run at RDX, in memory. -/
theorem runSizes_of (h : RunKnownAt prog img steps e program ks)
    (hp : shimRepr.programAt m.dmem (reg m .rsi) program bl)
    (hn : ∀ b ∈ bl, NoWrap b.1 b.2) (he : (runRepr32 Block).execAt m.dmem (reg m .rdx) e ebl) : RunSizes m := by
  have hr := (h ⟨fun _ ↦ 0, 0, 0, 0, 0⟩ 0 0 (proveLayoutOfLoc.layoutRs m) fun _ ↦ False).1
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · have h1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt (progAt_of_programAt hp hn).2).2
    have h2 := hr.size
    have h3 := hr.logSize
    simp only [argsOf, List.size_toArray, List.length_map] at h2
    rw [h1, h2, Nat.log2_two_pow]
    omega
  · have h1 := ProverX64V3Clmul.Shim.ProveExec.memLen_word he
    have h2 : e.mem.len = 2 ^ κ := hr.agrees.memLen
    have h3 := hr.memLe
    have h4 : maxLogMem ≤ 32 := by decide
    rw [h1, h2, Nat.log2_two_pow]
    omega
  · rw [ProverX64V3Clmul.Shim.ProveExec.rows_word he t ht]
    have hR : ∀ t < 6, ((ProverAsm.Model.Witness.Tables.entriesOf
      (powIndex κ) img prog.logSize steps).tabs.getD t #[]).size ≤
        2 ^ 30 := fun t ht ↦ by
      refine Nat.le_trans (Nat.le_of_eq ?_) ((size_rowsOf_le (prog := prog) (img := img)
        (steps := steps) ht).trans hr.stepsLe)
      rw [ProverAsm.Model.Witness.Tables.rowsOf_tabs]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
      cases (ProverAsm.Model.Witness.Tables.entriesOf (powIndex κ) img prog.logSize steps).tabs[t]? <;> simp
    obtain ⟨rs, htr, h0, h1, h2, h3, h4, h5⟩ := hr.trace
    have htr : e.trace.rows = rs.toTables := htr
    have g0 := h0.length_eq
    have g1 := h1.length_eq
    have g2 := h2.length_eq
    have g3 := h3.length_eq
    have g4 := h4.length_eq
    have g5 := h5.length_eq
    simp only [Array.length_toList] at g0 g1 g2 g3 g4 g5
    unfold ProverX64V3Clmul.Shim.ProveExec.rowCounts
    rw [htr]
    simp only [ProverAsm.Model.Trace.RowSet.toTables, List.size_toArray, List.length_map]
    match t, ht with
    | 0, _ => exact (Nat.le_of_eq g0).trans (hR 0 (by decide))
    | 1, _ => exact (Nat.le_of_eq g1).trans (hR 1 (by decide))
    | 2, _ => exact (Nat.le_of_eq g2).trans (hR 2 (by decide))
    | 3, _ => exact (Nat.le_of_eq g3).trans (hR 3 (by decide))
    | 4, _ => exact (Nat.le_of_eq g4).trans (hR 4 (by decide))
    | 5, _ => exact (Nat.le_of_eq g5).trans (hR 5 (by decide))

end

#guard_axioms runSizes_of

end ProverAsm.Contract.Prove.EntryImage
