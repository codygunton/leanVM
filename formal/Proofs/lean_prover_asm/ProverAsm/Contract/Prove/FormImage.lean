module

public import ProverAsm.Contract.Prove.FormLaws
public import ProverAsm.Contract.Prove.ProveStatics

/-!
# The one form's words for this line, complete

* `lineVocab`: `poolVocab` with `ProveStatics` for what the link and the loader fix.
* `lineLaws`, `lineImage`: the laws that a walk between two dispatches uses.
-/

namespace ProverAsm.Contract.Prove.Form

public section

/-- **This line's words**: `PoolEnv`'s, with `ProveStatics`. -/
@[expose] def lineVocab [Kraken.Labels] : EnvVocab := poolVocab ProveStatics

theorem lineLaws [Kraken.Labels] : (lineVocab).Laws := poolLaws ProveStatics

/-- **`ProveStatics` holds again at a callee.** -/
theorem lineImage [Kraken.Labels] : (lineVocab).ImageKeeps := fun h hon hst _ hro ↦ ProveStatics.keep h hon hst hro

#guard_axioms lineLaws
#guard_axioms lineImage

end

end ProverAsm.Contract.Prove.Form
