module

public import ProverAsm.Contract.Prove.CallerPlaces
import ProverAsm.Contract.Prove.CommitSizes
import ProverAsm.Heavy

/-!
# The bounds on the run's sizes

`RunSizes` at `prove_execution`'s call, from what is known of the run (`RunKnownAt`): the program has `2^logSize`
instructions with `logSize < 30`, the memory `2^κ` cells with `κ ≤ maxLogMem`, and each table at most one row for each
of the at most `2^30` steps. So `LayoutPre` asks nothing that the run does not give.

`powLens_of`: at 69 the two lengths that `layout_of`'s stretch reads are these powers of two (`PowLens`), so its panic
before the call is not on the way.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverAsm.Layout.X64.Frag (PowLens)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headPre_of headRepr_run frame_in scratch_ret)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

public section

variable {Block : Type} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {e : Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {program : ProverAsm.Model.Shim.Program} {ks : Blocks}
  {bl ebl : List HeapBlock} {m : MachineData}

/-- **`RunSizes` from the run.** `hp`, `he`: the program at RSI and the run at RDX, in memory. -/
theorem runSizes_of [CallShape] (h : RunKnownAt prog img steps e program ks)
    (hp : callRepr.programAt m.dmem (reg m .rsi) program bl)
    (hn : ∀ b ∈ bl, NoWrap b.1 b.2) (he : (runRepr Block).execAt m.dmem (reg m .rdx) e ebl) : RunSizes m := by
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

/-- **At 69 both lengths that `layout_of`'s stretch reads are powers of two**, from the run. -/
theorem powLens_of [CallShape] [Host] {rt : Runtime} {S ρ : Nat} {σ : RtState} {x : ProverAsm.Statement.Input}
    {kbl : List HeapBlock} {d : MachineData} (h : RunKnownAt prog img steps e program ks)
    (hpre : ProveExecutionFreedPre callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ m)
    (hL : LayoutPre (S + hF.P + 8) σ m) (hA : At69 m d) : PowLens d := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) hpre
  obtain ⟨⟨hrt, -, hp, he, -, hlive, -, -, -, -, -, hobj⟩, -⟩ := id hpre
  have hr := (h ⟨fun _ ↦ 0, 0, 0, 0, 0⟩ 0 0 (proveLayoutOfLoc.layoutRs m) fun _ ↦ False).1
  -- a byte off the call's stack is as at the entry
  have same : ∀ {q : BitVec 64}, ¬ scratchRet m (S + hF.P + 8) q → d.dmem.get? q = m.dmem.get? q := fun hq ↦
    hA.same _ fun hf ↦ hq (scratch_ret (frame_in hh.run hf))
  have hex : execAt d = reg m .rdx := by
    show BitVec.ofNat 64 (wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8) = _
    rw [hA.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h1 : proveLayoutOfLoc.progLen d = 2 ^ prog.logSize := by
    show wordOf d.dmem (off (reg d .rsi) 16) 8 = _
    have h2 := hr.size
    simp only [argsOf, List.size_toArray, List.length_map] at h2
    rw [show reg d .rsi = reg m .rsi from hA.args .rsi (by simp),
      ProverX64V3Clmul.Shim.Drop.wordOf_eq_of fun i hi ↦ same (hL.off_ i hi).2,
      (ProverAsm.Bus.X64.wordAt_of_usizeAt (progAt_of_programAt hp fun b hb ↦
        (hrt.2.2.1.2.2 b (hlive b (List.mem_append_left _ (List.mem_append_left _ hb)))).2.1).2).2, h2]
  have h2 : proveLayoutOfLoc.memLen d = 2 ^ κ := by
    show wordOf d.dmem (off (execAt d) 24) 8 = _
    have h3 : e.mem.len = 2 ^ κ := hr.agrees.memLen
    rw [hex, ProverX64V3Clmul.Shim.Drop.wordOf_eq_of fun i hi ↦ same ?_, ProverX64V3Clmul.Shim.ProveExec.memLen_word he, h3]
    rw [off, ProverAsm.Runtime.add_ofNat_add]
    exact ((hobj (reg m .rdx, 296) (by simp)).2.2 (24 + i) (by dsimp only; omega)).2
  exact ⟨by rw [h1, Nat.log2_two_pow], by rw [h2, Nat.log2_two_pow]⟩

end

#guard_axioms runSizes_of
#guard_axioms powLens_of

end ProverAsm.Contract.Prove.EntryImage
