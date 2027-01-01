import ProverX64V3Clmul.KeccakGkr.FoldGroup.Statement8
import ProverX64V3Clmul.KeccakGkr.FoldGroup.Statement16
import ProverX64V3Clmul.KeccakGkr.FoldGroup.Statement32
import ProverX64V3Clmul.KeccakGkr.FoldGroup.Statement64
import ProverAsm.Heavy

/-!
# C9.10: the four instances of `fold_group`

The premises on the state are checked on real runs; `Runtime.Witness.Joint` shows those on the host together. No example of a state inside the call is proved here.
-/

namespace Deployment.C9.Target

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr

/-- **C9.10: `fold_group` for groups of 1, 2, 4 and 8 slots** (`N` = 8, 16, 32, 64). Each instance, where it is placed and has its stack and `memset`, folds the slots' columns into whole blocks of 64 steps in `STEP` order
(`FoldGroupSpec`). The fold of a slot's 32 columns in bit order is other code, C9.17. -/
def StepGroupLayouts [Host] (rt : Runtime) (k8 k16 k32 k64 S Sm : Nat) : Prop :=
  FoldGroup.FoldGroupStatement rt 8 k8 S Sm ∧ FoldGroup.FoldGroupStatement rt 16 k16 S Sm ∧
  FoldGroup.FoldGroupStatement rt 32 k32 S Sm ∧ FoldGroup.FoldGroupStatement rt 64 k64 S Sm

theorem StepGroupLayouts_holds [Host] {rt k8 k16 k32 k64 S Sm} : StepGroupLayouts rt k8 k16 k32 k64 S Sm :=
  ⟨FoldGroup.foldGroupStatement8 _ _ _, FoldGroup.foldGroupStatement16 _ _ _, FoldGroup.foldGroupStatement32 _ _ _, FoldGroup.foldGroupStatement64 _ _ _⟩

#guard_axioms StepGroupLayouts_holds

end Deployment.C9.Target
