import ProverAsm.Witness.X64.Tramp.Slice.Spec
import ProverAsm.Witness.X64.BlockLanes.Slice
import ProverAsm.Heavy

/-!
# C9.02: the transposes of round zero

The premises on the state are checked on real runs; `Runtime.Witness.Joint` shows those on the host together. No example of a state inside the call is proved here.
-/

namespace Deployment.C9.Target

open NativeRustcX64 ProverAsm.Runtime

/-- **C9.02: the two transposes of the input states.** In the claims of the `run` job and in `block_lanes_into`, the code that reads up to 512 input states and writes them bit-sliced meets its contract (`SliceSpec`,
`BlSliceSpec`): the whole block is written, zero where there is no state. The contracts have the state at the cut as their premise. -/
def RoundZeroTranspose [Host] (rt : Runtime) (kRun kPad : Nat) : Prop :=
  (Placed ProverAsm.Witness.X64.Tramp.runCode kRun →
    ProverAsm.Witness.X64.Tramp.SliceSpec rt kRun) ∧
  (Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code kPad →
    ProverAsm.Witness.X64.BlockLanes.Into.BlSliceSpec kPad)

theorem RoundZeroTranspose_holds [Host] {rt kRun kPad} : RoundZeroTranspose rt kRun kPad :=
  ⟨ProverAsm.Witness.X64.Tramp.Slice.slice_spec, ProverAsm.Witness.X64.BlockLanes.Into.bl_slice_spec⟩

#guard_axioms RoundZeroTranspose_holds

end Deployment.C9.Target
