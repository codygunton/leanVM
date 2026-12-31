import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Transcript.X64Tier.Duplex
import ProverAsm.Transcript.X64Tier.Observe
import ProverAsm.Transcript.X64Tier.AddScalar
import ProverAsm.Transcript.X64Tier.AddRoot
import ProverAsm.Transcript.X64Tier.IntoProof
import ProverAsm.Transcript.X64Tier.Callees

/-!
# The credited rows of C3 on the joint host

Each row's credited theorem, its premises instantiated on `hostS` (`Joint/Host.lean`), for the runtime `wrt 64` and a
stack of 144 bytes: `do_reserve_and_handle`'s contract from its placed code and the allocator's contracts at 64 bytes
(`Callees.reserve_of_runtime`), `free`'s from `stand_contracts` at 144.

- C3.01 `Duplex.duplex_spec`: `DuplexSpec`.
- C3.03 `Observe.observe_spec`: `ObserveSpec`.
- C3.04 `AddScalar.add_scalar_spec`: `AddScalarSpec (wrt 64) 144`.
- C3.05 `AddRoot.add_root_spec`: `AddRootSpec (wrt 64) 144`.
- C3.08 `IntoProof.intoProof_spec`: `IntoProofSpec (wrt 64) 144`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.Stand
open ProverAsm.Statement.TranscriptTier

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- `FiatShamirState::observe` is placed on the host. -/
theorem placed_observe : ∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code k :=
  placedS (f := Place.Transcript1.fFiatShamirStateObserve) (Place.Lists.in_Transcript1 (List.mem_of_getElem?
    (show Place.Transcript1.fns[3]? = some Place.Transcript1.fFiatShamirStateObserve from rfl))) (by decide +kernel)

/-- `ProverState::add_scalar` is placed on the host. -/
theorem placed_addScalar : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code k :=
  placedS (f := Place.Transcript1.fProverStateAddScalar) (Place.Lists.in_Transcript1 (List.mem_of_getElem?
    (show Place.Transcript1.fns[6]? = some Place.Transcript1.fProverStateAddScalar from rfl))) (by decide +kernel)

/-- `ProverState::into_proof` is placed on the host. -/
theorem placed_intoProof : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateIntoProof.code k :=
  placedS (f := Place.Transcript1.fProverStateIntoProof) (Place.Lists.in_Transcript1 (List.mem_of_getElem?
    (show Place.Transcript1.fns[8]? = some Place.Transcript1.fProverStateIntoProof from rfl))) (by decide +kernel)

/-- `do_reserve_and_handle` of `fiat_shamir_prover` meets its contract on the host, for the runtime `wrt 64` at 144
bytes: its two functions are placed, and the allocator meets its contracts at 64 bytes. -/
theorem reserve_144 : ReserveSpec (wrt 64) 144 := by
  obtain ⟨_, hr⟩ := placedS_Runtime_ReserveFiatShamir
  obtain ⟨_, hf⟩ := placedS_Runtime_FinishGrowFiatShamir
  exact ProverAsm.Transcript.X64Tier.Callees.reserve_of_runtime hr hf (stand_contracts (Nat.le_refl 64) 0)
    (by decide)

/-- **C3.01 on the joint host**: `duplex` is placed and meets its contract. -/
example : ∃ k, Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code k ∧ DuplexSpec := by
  obtain ⟨k, hk⟩ := placedS_Transcript_FiatShamirStateDuplex
  exact ⟨k, hk, ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hk⟩

/-- **C3.03 on the joint host**: `observe` and `duplex` are placed, so `observe` meets its contract. -/
example : ∃ k kd, Placed ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code k ∧
    Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd ∧ DuplexSpec ∧ ObserveSpec := by
  obtain ⟨k, hk⟩ := placed_observe
  obtain ⟨kd, hd⟩ := placedS_Transcript_FiatShamirStateDuplex
  have hD := ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hd
  exact ⟨k, kd, hk, hd, hD, ProverAsm.Transcript.X64Tier.Observe.observe_spec hk hD⟩

/-- **C3.04 on the joint host**: `add_scalar` and `duplex` are placed and `do_reserve_and_handle` meets its contract,
so `add_scalar` meets its contract for the runtime `wrt 64` at 144 bytes. -/
example : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code k ∧ ReserveSpec (wrt 64) 144 ∧
    AddScalarSpec (wrt 64) 144 := by
  obtain ⟨k, hk⟩ := placed_addScalar
  obtain ⟨_, hd⟩ := placedS_Transcript_FiatShamirStateDuplex
  exact ⟨k, hk, reserve_144, ProverAsm.Transcript.X64Tier.AddScalar.add_scalar_spec hk (wrt 64) 144
    (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hd) reserve_144⟩

/-- **C3.05 on the joint host**: `add_root` and `duplex` are placed and `do_reserve_and_handle` meets its contract, so
`add_root` meets its contract for the runtime `wrt 64` at 144 bytes. -/
example : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code k ∧ ReserveSpec (wrt 64) 144 ∧
    AddRootSpec (wrt 64) 144 := by
  obtain ⟨k, hk⟩ := placedS_Transcript_ProverStateAddRoot
  obtain ⟨_, hd⟩ := placedS_Transcript_FiatShamirStateDuplex
  exact ⟨k, hk, reserve_144, ProverAsm.Transcript.X64Tier.AddRoot.add_root_spec hk (wrt 64) 144
    (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hd) reserve_144⟩

/-- **C3.08 on the joint host**: `into_proof` is placed, `do_reserve_and_handle` and `free` meet their contracts, so
`into_proof` meets its contract for the runtime `wrt 64` at 144 bytes. -/
example : ∃ k, Placed ProverX64V3Clmul.Transcript.ProverStateIntoProof.code k ∧ ReserveSpec (wrt 64) 144 ∧
    FreeSpec (wrt 64) 144 ∧ IntoProofSpec (wrt 64) 144 := by
  obtain ⟨k, hk⟩ := placed_intoProof
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩, -⟩ := stand_contracts (B := 64) (S := 144) (by decide) 0
  exact ⟨k, hk, reserve_144, hfree,
    ProverAsm.Transcript.X64Tier.IntoProof.intoProof_spec hk (wrt 64) 144 reserve_144 hfree⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
