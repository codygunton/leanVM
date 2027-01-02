import ProverX64V3Clmul.Runtime.Witness.Joint.SkipStart
import ProverX64V3Clmul.KeccakGkr.Skip.PoolProof

/-!
# The premises of the skip phase's claims on the joint host

`skipIn_joint`: on `hostS`, with the code of the claim closure and of `Witness::layer` placed, the memory of `skipStart_joint` has `SkipIn` for two workers, for every
runtime and every stack for the library from its budget on: so `skipRuns` gives the walks of these claims, and its premises do not contradict each other.

The state is built: no run is shown to reach it.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.Skip ProverX64V3Clmul.KeccakGkr.ProveLayer ProverX64V3Clmul.KeccakGkr.WitLayer

set_option maxRecDepth 100000

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

section
variable [End]

/-- **The job's premises** in the memory `dmK`. -/
theorem skipInK {rt : Runtime} {S' : Nat} (hb : rt.budget ≤ S') (h16 : 16 ≤ S') : SkipIn rt (closure1Frame + S') S' (skipE ctxK PK WK RK QK GK) modK witK dmK where
  room := Nat.le_refl _
  budget := hb
  call := h16
  inv := skipInvK
  empty := emptyK
  fit := by decide
  blocks := rfl
  has := has_K
  tls := rfl
  gotApart := (TwoState.rtAt factsS dataK).2.2.2.2
  got q hq := by
    rcases hq with hq | hq
    · rcases skipRd_cases hq.ofNoCell with ⟨j, -, h2, rfl⟩ | h
      · exact WarmProve.got_byte factsS (by rw [base_nat (by omega)]; omega)
      · exact (skipX_off h).2.2.2.1
    · have hq := rgN (A := 0x22014000) (n := 256) hq (by decide)
      exact WarmProve.got_byte factsS (by omega)

end

/-- **The premises of the skip phase's claims hold together on `hostS`**, for two workers and at least one task, with the closure and `Witness::layer` placed. -/
theorem skipIn_joint (rt : Runtime) : ∃ (k kL : Nat) (E : SkipEnv) (M : SkipModel) (V : WitV) (e : DataMem) (S S' : Nat),
    Placed SkipClmulSkipBlockClosure1.code k ∧ Placed WitnessLayer.code kL ∧ M.T = 2 ∧ 0 < M.tasks ∧ SkipIn rt S S' E M V e := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k1, hk1⟩ := placedS (f := Place.KeccakGkr4.fSkipClmulSkipBlockClosure1) (Place.Lists.in_KeccakGkr4 (List.mem_of_getElem?
    (show Place.KeccakGkr4.fns[11]? = some Place.KeccakGkr4.fSkipClmulSkipBlockClosure1 from rfl))) (by decide +kernel)
  obtain ⟨kl, hkl⟩ := placedS (f := Place.KeccakGkr4.fWitnessLayer) (Place.Lists.in_KeccakGkr4 (List.mem_of_getElem?
    (show Place.KeccakGkr4.fns[22]? = some Place.KeccakGkr4.fWitnessLayer from rfl))) (by decide +kernel)
  exact ⟨k1, kl, _, modK, witK, dmK, _, rt.budget + 16, hk1, hkl, rfl, by decide, skipInK (by omega) (by omega)⟩

#guard_axioms skipIn_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
