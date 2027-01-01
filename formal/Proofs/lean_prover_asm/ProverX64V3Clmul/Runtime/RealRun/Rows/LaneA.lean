module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit

/-!
# Lane A's rows: the shared pieces

- `placedAt name F sym stop`: the premise `Placed F k` on the record's host (`placedPremise`), with the bytes of `sym` in the
  memory at `stop` (`codeAt`): the host is made of the pinned code, so `Placed` alone would hold by construction.
- `needs name check`: a state premise whose check is not in `Check.lean` yet (C1210Producer adds it), answered `not checked`.
- `contract name`: a premise over all states (a callee's contract, a library's): no run decides it.
- `ghost name how`: a premise on a ghost that the theorem quantifies and the row chooses, with how.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-- **`Placed F k`** on the record's host, and `sym`'s code in the memory at the stop `stop`. -/
def placedAt (name : String) (F : List Directive) (sym stop : String) : List Premise :=
  [placedPremise name F, { codeAt sym stop with name := s!"+ {name}: the code in memory" }]

/-- A state premise whose check `check` is to come (`Check.lean`). -/
def needs (name check : String) : Premise := Premise.notChecked name s!"needs {check} (C1210Producer)"

/-- A contract: a premise over all states, which no run decides. -/
def contract (name : String) : Premise := Premise.notChecked name "a contract over all states: no run decides it"

/-- A premise that holds by the row's choice of the stop or of a ghost: `how` says which. -/
def byChoice (key how : String) : Premise := { name := key, check := fun _ ↦ (.holds, s!"holds by the row's choice: {how}") }

/-- A premise of the model alone (a runtime ghost, a Lean proof), which no record holds. -/
def model (name why : String) : Premise := Premise.notChecked name why

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
