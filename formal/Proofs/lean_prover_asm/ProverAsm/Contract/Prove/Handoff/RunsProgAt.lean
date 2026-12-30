module

public import ProverAsm.Contract.Prove.Handoff.FromEntry

/-!
# The run that `execute_with` returns, with a given memory and given steps

`RunsProgAt`: `RunsProg` with the memory `img` and the steps `steps` of the run as arguments. A theorem from it is about these and not about some memory and some steps.
-/

namespace ProverAsm.Contract.Prove.Handoff

open LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

/-- **The executor's model gives the run of the input's program with the memory `img` and the steps `steps`**: each run that `execute_with` returns has their rows and counters, with
fewer than `2^60` accesses. -/
@[expose] public def RunsProgAt {Block : Type} (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) : Prop :=
  ∀ e ks, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) →
    RunKnownAt x.prog img steps e program ks ∧ ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60

end ProverAsm.Contract.Prove.Handoff
