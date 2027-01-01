module

public import ProverAsm.Commit.X64.TrustedFields

/-!
# `run_layers`' contract, from the C library's memory functions

`run_layers_spec_memSpecs`: `RunLayersSpec S` from the placed code of `run_layers`, of its three closures and of
`twiddle`, and the contracts of the C library's memory functions (`MemSpecs`) with `Sm` bytes of stack,
`Sm + 1824 ≤ S`. It is `run_layers_liveW` at the entry that `RunLayersPre` fixes (`livePre_of`, `layersMore_of`), run as
the machine's steps (`quiet_runW`).

The run of `run_layers_liveW` is one of `RunStepW`, whose calls of the C library may be calls of `memmove`, `memset`
or `bcmp` too, so `quiet_runW` takes all of `MemSpecs`; the closures' leaves are run from their placed code within the
caller's bytes (`oct_in`, `quad_in`, `lone_in`), so `twiddle` is placed rather than given by its contract.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64 (livePre_of layersMore_of layersWide_eq rowsOut_lt )
open ProverX64V3Clmul.Ntt.GatheredRun (oct_in quad_in lone_in)
open ProverAsm.Commit.X64.RunLayers.Wide (run_layers_liveW)

set_option Elab.async false

public section

/-- **`run_layers` returns with its postcondition**, its code, its closures' and `twiddle`'s placed, given the contracts of the C
library's memory functions with `Sm` bytes of stack, `Sm + 1824 ≤ S` (the radix-8 closure's 1600 bytes and the
driver's 224). It has no stop. -/
theorem run_layers_runs [Host] {rt : Runtime} {k kO kQ kL kT S : Nat}
    (hp : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code k)
    (hpO : Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code kO)
    (hpQ : Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code kQ)
    (hpL : Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code kL)
    (hpT : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kT) {Sm : Nat} (hM : MemSpecs rt Sm)
    (hS : Sm + 1824 ≤ S) (a : RunLayersArgs) : Spec (Kraken.label! runLayersLabel) (RunLayersPre rt S a) (RunLayersPost S a) := by
  obtain ⟨N0, rfl⟩ := Nat.exists_eq_add_of_le hS
  rw [Nat.add_assoc]
  intro m h
  obtain ⟨ev, tb, hpre⟩ := livePre_of h (layersMore_of h)
  refine (quiet_runW (rt := { rt with budget := Sm })
    (MemSpecs.of_inv (rt := rt) (S := Sm) (fun σ d h => ⟨σ, d, h, fun _ hq => ⟨hq, rfl⟩⟩) hM) (run_layers_liveW (NL := 1600) (N0 := 1824 + N0) hp (oct_in hpO hpT (Nat.le_refl _))
    (quad_in hpQ hpT (by omega)) (lone_in hpL hpT (by omega)) (by omega) (rt := { rt with budget := Sm }) (Rd := fun _ => True) hpre (fun _ _ => trivial)
    fun _ hq => hq) fun p b hp => ⟨(h.1.2 p b hp).1, fun hq => (h.1.2 p b hp).2 (hq.symm.imp_left ret_of_scratch)⟩).mono fun st h => ?_
  obtain ⟨hpc, hsp, hpost⟩ := h
  obtain ⟨ho, hf, -, hN, hs⟩ := hpre.layers
  refine ⟨hpc, hsp, fun r hr l hl => ?_, hpost.same, hpost.saved⟩
  rw [← layersWide_eq hN ho hf hs (rowsOut_lt hpre hr) hl]
  exact hpost.rows r hr l hl

/-- **`run_layers` meets its contract** (`run_layers_runs`). -/
theorem run_layers_spec_memSpecs [Host] {rt : Runtime} {k kO kQ kL kT S : Nat}
    (hp : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code k)
    (hpO : Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code kO)
    (hpQ : Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code kQ)
    (hpL : Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code kL)
    (hpT : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kT) {Sm : Nat} (hM : MemSpecs rt Sm)
    (hS : Sm + 1824 ≤ S) : RunLayersSpec rt S := fun a m h =>
  (run_layers_runs hp hpO hpQ hpL hpT hM hS a m h).mono fun _ => .inl

end

#guard_axioms run_layers_runs
#guard_axioms run_layers_spec_memSpecs

end ProverAsm.Commit.X64.RunLayers.Driver
