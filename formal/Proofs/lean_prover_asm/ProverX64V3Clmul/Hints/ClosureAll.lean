module

public import ProverX64V3Clmul.Hints.Closure
public import ProverX64V3Clmul.Hints.New
public import ProverX64V3Clmul.Hints.IndexNew
public import ProverX64V3Clmul.Hints.Extend
public import ProverX64V3Clmul.Hints.Grow
public import ProverX64V3Clmul.Hints.Insert.GrowEnd
public import ProverX64V3Clmul.Field.Inv

/-!
# `TABLE`'s closure from the allocator alone (x86-64)

`closure_in`: the closure of `bounded_dlog::TABLE` under every run `C` that may write its live blocks (`OkW`), with the callees'
code placed: `GPow::new`, `GPow::extend`, `Index::new`, `Index::insert`, `RawVec<F64>::grow_one` with its `finish_grow`, `F64::inv`
and `frobenius`. What it takes of the runtime is `OkW`'s allocator.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-- **The code that `TABLE`'s closure runs**, each function placed. -/
structure ClosurePlaced [Host] : Prop where
  closure : ∃ k, Placed ProverX64V3Clmul.Execute.HintsGPowClosure02.code k
  gpowNew : ∃ k, Placed ProverX64V3Clmul.Execute.GPowNew.code k
  extend : ∃ k, Placed ProverX64V3Clmul.Execute.GPowExtend.code k
  indexNew : ∃ k, Placed ProverX64V3Clmul.Execute.IndexNew.code k
  insert : ∃ k, Placed ProverX64V3Clmul.Execute.IndexInsert.code k
  growOne : ∃ k, Placed ProverX64V3Clmul.Field.Gf264F64GrowOne.code k
  finishGrow : ∃ k, Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code k
  inv : ∃ k, Placed ProverX64V3Clmul.Field.F64Inv.code k
  frobenius : ∃ k, Placed ProverX64V3Clmul.Field.Gf264Frobenius.code k

/-- **`TABLE`'s closure under the run `C`**, `1584` bytes of stack above the allocator's. -/
theorem closure_in [Host] {C : RunCfg} (P : ClosurePlaced) (hC : C.OkW) {S : Nat} (hS : C.rt.budget + 1584 ≤ S) : ClosureIn C S := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩, ⟨_, h8⟩, ⟨_, h9⟩⟩ := P
  obtain ⟨Si, rfl, hSi⟩ : ∃ Si, S = Si + insertFrame + extendFrame + 1312 ∧ C.rt.budget + 80 ≤ Si :=
    ⟨S - 1504, by simp only [insertFrame, extendFrame]; omega, by omega⟩
  have hinsA : ∀ {T}, C.rt.budget ≤ T → ExtendProof.InsertIn C AllocAbort T := fun hT σ h t h58 ↦
    Insert.insert_alloc_run_spec hC h5 hT σ h t h58
  have hins : ∀ {T}, C.rt.budget ≤ T → ExtendProof.InsertIn C AtAllocFailure T := fun hT σ h t h58 m hm hstk ↦
    (hinsA hT σ h t h58 m hm hstk).monoR fun _ h ↦ h.imp_right (·.1)
  have hgrow : ExtendProof.GrowIn C AtAllocFailure (Si + insertFrame) :=
    GrowProof.grow_one_run hC h6 h7 (Sr := Si - 48) (fun _ h ↦ ⟨_, by simp [ProverAsm.Statement.allocFailureEntries], h⟩) (by omega)
      (by simp only [insertFrame]; omega)
  have hext : ∀ n, n < 2 ^ 30 → NewProof.ExtendIn C AtAllocFailure (Si + insertFrame) n := fun n hn σ h t m ⟨⟨hpre, hn'⟩, hself, hrd⟩ hstk ↦
    extend_run hC h3 (by omega) (by simp only [insertFrame]; omega) (hins (by omega)) hgrow σ h t m
      ⟨hpre, hself, hrd, fun hge ↦ absurd hge (by omega)⟩ hstk
  refine closure_run hC h1 (by omega) (fun σ ↦ gpow_new_run hC h2 (by simp only [insertFrame]; omega) (by omega) (fun _ h ↦ h.1)
    (fun σ ↦ IndexNewProof.index_new_run hC h4 (by omega) σ) (hinsA (by omega)) (· < 2 ^ 30) hext σ) (hins (by omega))
    fun Rd Wr ↦ Field.Inv.inv_specR (Rd := Rd) (Wr := Wr) (fun _ _ h ↦ h) h8 h9

end

#guard_axioms closure_in

end ProverX64V3Clmul.Hints
