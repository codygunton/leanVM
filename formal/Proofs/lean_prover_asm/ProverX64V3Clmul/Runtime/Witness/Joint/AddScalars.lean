import ProverX64V3Clmul.Runtime.Witness.Joint.Grind
import ProverX64V3Clmul.Runtime.Witness.Joint.JointC3
import ProverAsm.Transcript.X64Tier.AddScalars

/-!
# `add_scalars`' premises on the joint host

`AddScalars.poly_spec_model` takes the placed WHIR body, `add_scalar`'s and `grind`'s contracts, the scratches' block
and offset, two stack bounds, the state `PolyPre` at the loop's head and a model state of it. On `hostS` all but
`PolyPre` hold at once: the body is placed (`joint`), `add_scalar` meets its contract for the runtime `wrt 64` at 144
bytes (`JointC3`), `grind` meets its contract at `144 + grindClaimStack` bytes (`Deployment.C3.Target.grindSearch`, as in
`Joint/Grind.lean`), with the stack `addScalarStack 144 + 8` between the two bounds, and the model's `new` state holds the
seed's sponge (`holds_new`). `PolyPre` is the WHIR body's state at 7687, open (C10).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- The scratches of the dispatcher's block, with no lines. -/
def scA : ProverAsm.Statement.Commit.X64.Scratches :=
  ⟨fun _ => EntryProve.tbP, startOf cellsAt scratchDtpoffLabel, fun _ => (0, 0)⟩

/-- **`poly_spec_model`'s premises but `PolyPre` hold together on the joint host**, for any IV and public input. -/
example (iv publicInput : Digest256) : ∃ k, Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code k ∧
    AddScalarSpec (wrt 64) 144 ∧
    GrindSpec (wrt 64) (144 + grindClaimStack) EntryProve.tbP WarmProve.cellW (startOf cellsAt scratchDtpoffLabel) ∧
    scA.tbs 0 = EntryProve.tbP ∧ scA.off = startOf cellsAt scratchDtpoffLabel ∧
    addScalarStack 144 + 8 ≤ addScalarStack 144 + 8 ∧ addScalarStack 144 + 8 ≤ grindStack (144 + grindClaimStack) + 8 ∧
    Holds (ProverState.new keccakF1600 iv publicInput).fs
      ⟨keccakF1600 (seedInput iv publicInput), [], none⟩ := by
  obtain ⟨hC, ⟨k, hk⟩, ⟨kg, hg⟩, ⟨_, hd⟩, ⟨_, hn⟩, ⟨_, hc⟩, ⟨_, hr⟩, ⟨_, hf⟩, -, -, -, -, hA, hB⟩ :=
    joint (Nat.le_refl 64) (144 + grindClaimStack)
  obtain ⟨-, -, hs, -⟩ := Deployment.C3.Target.grindSearch k kg _ _ _ _ _ (wrt 64) 64 (144 + grindClaimStack)
    (144 + grindClaimStack) _ _ _ hk hg hd hn hc hr hf hC (by omega) (Nat.le_refl _) (by omega) hA hB
  obtain ⟨ka, hka⟩ := placed_addScalar
  have hAs : AddScalarSpec (wrt 64) 144 := ProverAsm.Transcript.X64Tier.AddScalar.add_scalar_spec hka (wrt 64) 144
    (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hd) reserve_144
  exact ⟨k, hk, hAs, hs.spec, rfl, rfl, Nat.le_refl _, by simp only [addScalarStack, grindStack, duplexStack]; omega,
    holds_new keccakF1600 iv publicInput⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
