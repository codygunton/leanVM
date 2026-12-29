module

public import ProverX64V3Clmul.Execute.LibSpecs
public import ProverX64V3Clmul.Hints.ClosureAll
public import ProverX64V3Clmul.Runtime.GrowOneAbort
import all ProverAsm.Runtime.X64.GrowOneCopies

/-!
# `GPow::extend` and `GPow::new` from the C library's contracts and the placed code

`extend_of_lib`, `gpowNew_of_lib`: `ExtendAbort` and `GPowNewAbort`, their only stop a failed allocation, from `LibSpecs rt S0` and
`ClosurePlaced`, with `S0 + 128` and `S0 + 240` bytes of stack.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Execute (LibSpecs)
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor)

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`RawVec<F64>::grow_one`** of `pcs`. -/
theorem grow_one_of_lib (P : ClosurePlaced) (hL : LibSpecs rt S0) (hS : S0 + 128 ≤ S) : GrowOneAbortFor growOneLabel 8 8 rt S := by
  have hC : (seqCfg (rt.withBudget S0)).OkW := .seq hL.seqOk
  obtain ⟨_, hg⟩ := P.growOne
  obtain ⟨_, hf⟩ := P.finishGrow
  have hfg : FinishGrow.FgSpec GrowOneCopies.pcsFgSym rt (S0 + 80) 8 := fun σ m hm ↦
    GrowProof.fg_run hC hf (Nat.le_refl S0) (Nat.le_refl _) σ m ⟨hm.al, ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩⟩⟩
  exact ProverX64V3Clmul.Runtime.grow_one_abort hg rfl (GrowOneCopies.f64WE.trans (rfl : _ = some [GrowOne.callLeaf GrowOneCopies.pcsFgSym 8 (some 8) 16]))
    (GrowOneCopies.f64WP.trans rfl) hfg (by omega) (by decide) (by decide) (by decide) (by decide)

theorem insert_of_lib (P : ClosurePlaced) (hL : LibSpecs rt S0) (hS : S0 ≤ S) :
    ExtendProof.InsertIn (seqCfg (rt.withBudget S0)) AllocAbort S := fun σ h t h58 ↦
  let ⟨_, hi⟩ := P.insert
  Insert.insert_alloc_run_spec (.seq hL.seqOk) hi hS σ h t h58

/-- **`GPow::extend`** below `MAX_INDEX`. -/
theorem extend_of_lib (P : ClosurePlaced) (hL : LibSpecs rt S0) (hS : S0 + 128 ≤ S) (h160 : 160 ≤ S) : ExtendAbort rt S := by
  obtain ⟨Si, rfl⟩ : ∃ Si, S = Si + insertFrame := ⟨S - 80, by show S = S - 80 + 80; omega⟩
  have hS' : S0 + 128 ≤ Si + 80 := hS
  have h160' : 160 ≤ Si + 80 := h160
  have hC : (seqCfg (rt.withBudget S0)).OkW := .seq hL.seqOk
  obtain ⟨_, h⟩ := P.extend
  intro σ v t m hpre
  exact extend_run hC h (Stp := AllocAbort) (show S0 ≤ Si by omega) (show 80 ≤ Si by omega) (insert_of_lib P hL (by omega))
    (fun σ h m hm _ ↦ grow_one_of_lib P hL hS σ h m ⟨hm.1.1, by
      have := hm.1.2
      unfold ProverX64V3Clmul.Runtime.GrowFits
      omega⟩) σ v t m
    ⟨hpre.1, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial, fun hge ↦ absurd hpre.2 (Nat.not_lt.mpr hge)⟩ fun _ _ ↦ trivial

/-- **`GPow::new`** below `MAX_INDEX`. -/
theorem gpowNew_of_lib (P : ClosurePlaced) (hL : LibSpecs rt S0) (hS : S0 + 240 ≤ S) (h272 : 272 ≤ S) : GPowNewAbort rt S := by
  obtain ⟨T, rfl⟩ : ∃ T, S = T + extendFrame := ⟨S - 112, by show S = S - 112 + 112; omega⟩
  have hS' : S0 + 240 ≤ T + 112 := hS
  have h272' : 272 ≤ T + 112 := h272
  have hC : (seqCfg (rt.withBudget S0)).OkW := .seq hL.seqOk
  obtain ⟨_, h⟩ := P.gpowNew
  obtain ⟨_, hx⟩ := P.indexNew
  have hext : ExtendAbort rt T := extend_of_lib P hL (by omega) (by omega)
  exact gpow_new_abort (rt := rt.withBudget S0) hC h (by omega) (show S0 ≤ T by omega)
    (fun σ ↦ IndexNewProof.index_new_run hC hx (show S0 ≤ T + 80 by omega) σ) (insert_of_lib P hL (by omega)) hext

end

#guard_axioms extend_of_lib
#guard_axioms gpowNew_of_lib

end ProverX64V3Clmul.Hints
