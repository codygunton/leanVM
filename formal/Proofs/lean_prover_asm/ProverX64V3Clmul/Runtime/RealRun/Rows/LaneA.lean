module

public import ProverX64V3Clmul.Runtime.RealRun.Check

/-!
# Lane A's rows: the shared pieces

- `placedP name F`: the premise `Placed F k`, checked on the record's host (`placedB`); it chooses `k`, the directive of `F`'s
  first label, and prints it.
- `needs name check`: a state premise whose check is not in `Check.lean` yet (C1210Producer adds it), answered `not checked`.
- `contract name`: a premise over all states (a callee's contract, a library's): no run decides it.
- `ghost name how`: a premise on a ghost that the theorem quantifies and the row chooses, with how.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-- **`Placed F k`** on the record's host, `k` chosen as the directive of `F`'s first label. -/
def placedP (name : String) (F : List Directive) : Premise :=
  ⟨name, [], fun c ↦ c.onHost fun h ↦
    (verdictOf (@placedB h F) "F is not placed at its first label's directive",
      match @placeOf h F with
      | some k => s!"k = {k}"
      | none => "")⟩

/-- A state premise whose check `check` is to come (`Check.lean`). -/
def needs (name check : String) : Premise := Premise.notChecked name s!"needs {check} (C1210Producer)"

/-- A contract: a premise over all states, which no run decides. -/
def contract (name : String) : Premise := Premise.notChecked name "a contract over all states: no run decides it"

/-- A premise of the model alone (a runtime ghost, a Lean proof), which no record holds. -/
def model (name why : String) : Premise := Premise.notChecked name why

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
