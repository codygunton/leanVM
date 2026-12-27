module

public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.Trace.Equiv

/-!
# The plan's ops against the program's instructions

`InsMatch`: the two walks' rows are the program's steps' (`walkEmits`, `SegRows`), pushed from the
plan's ops; each op is its instruction's kind.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open LeanVM.Semantics
open ProverAsm.Model.Execute (Plan)

@[expose] public section

/-- An op against the program's instruction: the same kind (which picks the step's table and its
row's shape, `tableOf`, `countsOf`, `rowFields`). -/
def OpIns : ProverAsm.Model.Execute.Op → LeanIsaInstruction → Prop
  | .xor .., .xor .. => True
  | .mul .., .mulNative .. => True
  | .set .., .setConstant .. => True
  | .deref .., .deref .. => True
  | .jump .., .jump .. => True
  | .keccak .., .keccak .. => True
  | _, _ => False

/-- **The plan's ops are the program's instructions' kinds** (`PlanRel.ops` and `Exec.Ctx.of_ops`
give it). -/
def InsMatch (plan : Plan) (prog : LeanIsaProgram) : Prop :=
  ∀ i (h : i < plan.prog.size), OpIns plan.prog[i] (ProverAsm.Model.Trace.insAt prog i)

end

end ProverX64V3Clmul.Execute.WalkMem
