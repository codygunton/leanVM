import ProverX64V3Clmul.Execute.WalkRows
import ProverAsm.Heavy

/-!
# C6.14, C6.15 and C6.16: the opcodes' handlers

`ArithSetOpcodes` (XOR, MUL, SET), `DerefJumpOpcodes` and `KeccakOpcode`: each handler makes the model's step in both walks, with its row.

JUMP's row before its target is `JumpRowBeforeTarget` (`JumpRowTarget.lean`), the order inside KECCAK's handler is `KeccakBodyOrder` (`KeccakOrderTarget.lean`).
**Open**: a serial KECCAK whose write ends in a conflict (`C6.16:LateConflict`).

`Runtime.Witness.Joint.walkRows_joint` shows the premises on one host together, with a claim's table in a state at the entry of `segments::run`; `Joint.Launch.keccak_input_met` has a call of
`keccak_input`. `Joint.Launch.serial_keccak_met` and `Joint.Launch.seg_keccak_met` have a state at the KECCAK handler of each walk, which the machine reaches from the walk's call. The state at
the call of `walk::<Segment>` is built; no run from the claim's entry to it is shown. No state at the handler of another opcode is shown.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

/-- C6.14 (`execute.rs::walk` and `segments.rs::Segment`). XOR, MUL (either backsolve and its zero fault) and SET in both walks, each with its row.
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def ArithSetOpcodes [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : Prop :=
  BothWalks K rt S T ∧ OpHandlers K rt S T [0, 1, 2]

theorem ArithSetOpcodes_holds [Host] K rt S T : ArithSetOpcodes K rt S T := ⟨bothWalks .., opHandlers ..⟩

/-- C6.15 (`runOp`/`runOpS`). DEREF and JUMP in both walks, each with its row or with the model's fault. JUMP's row before its target is resolved is a row of its own
(`JumpRowBeforeTarget`).
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def DerefJumpOpcodes [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : Prop :=
  BothWalks K rt S T ∧ OpHandlers K rt S T [3, 4]

theorem DerefJumpOpcodes_holds [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : DerefJumpOpcodes K rt S T := ⟨bothWalks .., opHandlers ..⟩

/-- C6.16 (`runOp`/`runOpS`). KECCAK in both walks, with its row, its lanes and the model's fault, and `keccak_input` from its placed code. The order inside the handler is a row of its own
(`KeccakBodyOrder`).
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def KeccakOpcode [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : Prop :=
  BothWalks K rt S T ∧ OpHandlers K rt S T [5] ∧ ∀ k, Placed KeccakKeccakInput.code k → 424 ≤ S → SegWalk.KeccakInputSpec rt S

theorem KeccakOpcode_holds [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : KeccakOpcode K rt S T :=
  ⟨bothWalks .., opHandlers .., fun _ h hS ↦ KeccakInput.keccakInput_spec h hS⟩


#guard_axioms ArithSetOpcodes_holds
#guard_axioms DerefJumpOpcodes_holds
#guard_axioms KeccakOpcode_holds

end Deployment.C6.Target
