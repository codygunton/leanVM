import ProverAsm.Witness.AllStates
import ProverAsm.Contract.Bus.Rows.Kit
import ProverX64V3Clmul.Runtime.Witness.Joint.States.Good
import ProverX64V3Clmul.KeccakGkr.Rows.Open
import ProverAsm.Heavy

/-!
# The code and the library of the Keccak rows on one host

`host_two`: a host with the addresses that the two-thread states need (`HostFacts`, `ThreadFacts`), on which `BusCalls` holds, with the codes of `prove_layer`, `open::open` and `Witness::prove` placed. The library is the model library, which is
code on this host. Its contracts hold for a runtime of 2400 bytes and a worker's stack of 71136.
-/

namespace ProverAsm.Witness.BusCallsTwo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All
open ProverAsm.Contract.Bus.Rows (BusCalls)

/-- The codes that the rows name. -/
structure Codes [Host] : Prop where
  layer : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Rows.layerCode k
  open' : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Rows.openCode k
  prove : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessProve.code k

section
attribute [local instance high] instLabelsOfHost
attribute [local instance high] StopLib.hostS

theorem threads_two : ThreadFacts (startOf cellsAt) := ⟨fun l hl ↦ ⟨StopLib.cellsS (Place.Entry.warm_in.1 l hl).1, (Place.Entry.warm_in.1 l hl).2⟩, Place.Entry.warm_in.2⟩

theorem busCalls_two : BusCalls (wrt 2400) 2400 71136 tbP cellW (startOf cellsAt scratchDtpoffLabel) := by
  obtain ⟨kl, hl⟩ := StopLib.loopS
  have hR := StopRun.contractsS (B := 2400) (Sw := 71136) hl (by decide) (by decide) ⟨by decide, by unfold ProverAsm.Runtime.Spawn.threadStack; decide⟩ (startOf cellsAt scratchDtpoffLabel)
  exact ⟨PlacedLists.list_of fun _ h ↦ StopLib.placedS h, PlacedLists.more_of fun _ h ↦ StopLib.placedS h, hR, .of_contracts StopLib.dfKeptS hR, by decide⟩

theorem codes_two : Codes where
  layer := StopLib.placedS (f := Place.KeccakGkr3.fProverProveLayer) (Place.Lists.in_KeccakGkr3 (by simp [Place.KeccakGkr3.fns]))
  open' := StopLib.placedS (f := Place.KeccakGkr1.fOpenOpen) (Place.Lists.in_KeccakGkr1 (by simp [Place.KeccakGkr1.fns]))
  prove := StopLib.placedS (f := Place.KeccakGkr5.fWitnessProve) (Place.Lists.in_KeccakGkr5 (by simp [Place.KeccakGkr5.fns]))

end

/-- **The host.** -/
theorem host_two : ∃ (H : Host), @HostFacts (@instLabelsOfHost H) slotOf (startOf cellsAt) ∧ @ThreadFacts (@instLabelsOfHost H) (startOf cellsAt) ∧
    @BusCalls H (wrt 2400) 2400 71136 tbP (@cellW H) (startOf cellsAt scratchDtpoffLabel) ∧ @Codes H ∧ ∀ a, ¬ H.library.entry a :=
  ⟨StopLib.hostS, StopLib.hostFactsS, threads_two, busCalls_two, codes_two, fun _ h ↦ False.elim h⟩

#guard_axioms host_two

end ProverAsm.Witness.BusCallsTwo
