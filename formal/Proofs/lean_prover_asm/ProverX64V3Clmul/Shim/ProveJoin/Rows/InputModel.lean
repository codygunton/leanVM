import ProverAsm.Contract.Prove.ProveToOod
import ProverAsm.Contract.Prove.RunRowsOf
import ProverAsm.Heavy

/-!
# What the rows of `prove_execution` know of the executor's run

`ProveModel` says that the run that `execute_with` returns is one of some program. The rows speak of the specification's prover on the input, so they need the run of the input's own program: `InputModel`. `runsProg_of_serial` (`ExecOnce/RunsProgOf.lean`) gives it for the published run.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Shim (StartProgram)

/-- **What the executor's model gives on the input `x`**:

- `once`: each run of `execute_with` is one of `execute_once`'s;
- `valid`: the input is valid;
- `run`: a run with no unconstrained read is the one of the specification's executor: this has the execution `t`, the replay of `t` has the steps `R.steps`, and the run has their rows and counters, with fewer than `2^60` accesses. A run with an unconstrained read returns an error, so nothing is said of it. -/
structure InputModel {Block : Type} (C : Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block) (x : ProverAsm.Statement.Input) : Prop where
  once : ∀ program, OnceRuns C Rel x program
  valid : ProverAsm.Statement.ValidInput x
  run : ∀ program e ks, StartProgram x program → C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) → e.unconstrainedReads = [] →
    ∃ t, x.execution = .ok t ∧ ∃ R : ReplayFacts x.prog x.input t, ReplayParts x.prog x.input x.adv t R.steps ∧ RunKnownAt x.prog t.memory R.steps e program ks ∧
      ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60

end ProverX64V3Clmul.Shim.ProveJoin.Rows
