import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Transcript.X64Tier.GrindSearchTarget

/-!
# C3.06's premises hold together on the joint host

All premises of `Deployment.C3.Target.C306GrindSearch` hold at once on `hostS` (`Joint/Host.lean`): the seven
placements, `RuntimeContracts` at the runtime's 64 bytes, a stack of `144 + grindClaimStack` bytes for the grind
and the workers, `StaticsGot` and `IN_TASK` outside `ThreadRo`. So the row's conclusion is reached on this host:
`grind`'s label is its placed function and `grind` meets `GrindSpec` there.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Statement.TranscriptTier

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **C3.06 on the joint host**: its premises hold together, so `grind`'s label is the placed `grind` and `grind`
meets its contract, on the runtime's stack of 64 bytes and a grind's of `144 + grindClaimStack`. -/
example : ∃ k kg, Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code k ∧
    Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code kg ∧
    (∀ i ∈ ([3209, 7697] : List Nat), Host.prog[k + i]? = some Deployment.C3.grindCall) ∧
    Kraken.label! grindSym = Host.addrOf kg ∧
    GrindSpec (wrt 64) (144 + grindClaimStack) EntryProve.tbP WarmProve.cellW
      (startOf cellsAt scratchDtpoffLabel) := by
  obtain ⟨hC, ⟨k, hk⟩, ⟨kg, hg⟩, ⟨_, hd⟩, ⟨_, hn⟩, ⟨_, hc⟩, ⟨_, hr⟩, ⟨_, hf⟩, -, -, -, -, hA, hB⟩ :=
    joint (Nat.le_refl 64) (144 + grindClaimStack)
  obtain ⟨hcall, hl, hs, -⟩ := Deployment.C3.Target.grindSearch k kg _ _ _ _ _ (wrt 64) 64 (144 + grindClaimStack)
    (144 + grindClaimStack) _ _ _ hk hg hd hn hc hr hf hC (by omega) (Nat.le_refl _) (by omega) hA hB
  exact ⟨k, kg, hk, hg, hcall, hl, hs.spec⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
