module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The direct calls of a function, by their ordinals

`directCalls` lists the calls `callq f` in a placed function, and `callIndex` gives the directive of the `n`-th of them. A text that names a call site takes its number from here.
-/

namespace Deployment.C2.Target

open NativeRustcX64

@[expose] public section

/-- The directives of the direct calls of `callee` in `code`, in order: the call `callq callee`. Repeated call sites are told apart by their ordinal
in the *placed function*. -/
def directCalls (code : List Directive) (callee : Label) : List Nat :=
  code.zipIdx.filterMap fun
    | (.instr (.regular _ _ (.call (.rel (.sub (.label name) .after_current_instruction)))), i) =>
        if name = callee then some i else none
    | _ => none

/-- **The directive of the `n`-th direct call of `callee`** in `code`: computed from the pinned code, never written by hand. It is `code.length`, a
directive that does not exist, if there is no such call. A text that names a call site of a function takes this number. -/
def callIndex (code : List Directive) (callee : Label) (n : Nat := 0) : Nat :=
  ((directCalls code callee)[n]?).getD code.length

end

end Deployment.C2.Target
