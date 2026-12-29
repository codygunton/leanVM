module

public import ProverAsm.Model.Trace.Counts

/-!
# The trace's rows over `Nat`

A row as `Nat`s (`CountRow`): the step's emit, its reads' access counts in flush order and its pc's bytecode count.
-/

namespace ProverAsm.Model.Trace

@[expose] public section

/-- **A row as `Nat`s**: the step's emit, its reads' access counts in flush order and its pc's
bytecode count. -/
structure CountRow where
  emit : Emit
  reads : List Nat
  br : Nat

/-! ## The rows as `u32`s -/

end

end ProverAsm.Model.Trace
