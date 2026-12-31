import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Commit.X64.RunLayers.Driver.SpecFrozen

/-!
# C4.03's host premises on the joint host

`run_layers_spec_frozen` (`RunLayers/Driver/SpecFrozen.lean`) takes the placed code of `run_layers`, of its three closures
and of `twiddle` (`hp`, `hpO`, `hpQ`, `hpL`, `hpT`), the contracts of the C library's memory functions with `Sm` bytes of
stack (`hM`) and `Sm + 1824 ≤ S` (`hS`). All of them hold together on `hostS`, with `Sm = 64` and `S = 1888`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness.Place.Stand

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **C4.03's host premises on the joint host**: the five functions are placed, and the C library's memory functions
meet their contracts at 64 bytes. -/
example {rt : Runtime} : ∃ k kO kQ kL kT, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code k ∧
    Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code kO ∧ Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code kQ ∧
    Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code kL ∧ Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code kT ∧
    MemSpecs rt 64 ∧ 64 + 1824 ≤ 1888 := by
  obtain ⟨k, hk⟩ := placedS_Ntt_AdditiveNttF64RunLayers
  obtain ⟨kO, hO⟩ := placedS_Ntt_RunLayersClosure2
  obtain ⟨kQ, hQ⟩ := placedS_Ntt_RunLayersClosure3
  obtain ⟨kL, hL⟩ := placedS_Ntt_RunLayersClosure4
  obtain ⟨kT, hT⟩ := placedS_Ntt_AdditiveNttF64Twiddle
  exact ⟨k, kO, kQ, kL, kT, hk, hO, hQ, hL, hT,
    MemSpecs.of_contracts (stand_contracts (B := 64) (S := 64) (Nat.le_refl _) 0).1 (stand_bcmp 64), by decide⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
