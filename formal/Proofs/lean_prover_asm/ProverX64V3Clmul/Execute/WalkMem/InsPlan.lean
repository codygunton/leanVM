module

public import ProverX64V3Clmul.Execute.WalkMem.InsMatch
public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Heavy

/-!
# `Plan::new`'s ops are the program's instructions' kinds

`Compiled.Encodes.insMatch`: the producer of `InsMatch` in the model. `Plan::new` keeps the compiled program's ops, and the compiled program encodes
the statement's program op by op (`Compiled.Encodes`, which `Model/Shim/Main.lean`'s `start_okOr` gives for `start`'s program).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open LeanVM.Semantics
open ProverAsm.Model.Execute (Compiled planNew)

public section

/-- An op is of the kind of the instruction that it encodes. -/
theorem opIns_toIsa (op : ProverAsm.Model.Execute.Op) : OpIns op op.toIsa := by
  cases op <;> trivial

/-- **The plan of a compiled program that encodes `prog` has `prog`'s instructions' kinds.** -/
theorem _root_.ProverAsm.Model.Execute.Compiled.Encodes.insMatch {cp : Compiled} {prog : LeanIsaProgram} (h : cp.Encodes prog)
    (witness : List (String × List (List LeanVM.Parameters.E))) : InsMatch (planNew cp witness).1 prog := by
  have e : (planNew cp witness).1.prog = cp.prog := rfl
  intro i hi
  have hi' : i < 2 ^ prog.logSize := by
    rw [e] at hi
    exact h.size ▸ hi
  have ho := h.ops i hi'
  have e2 : (planNew cp witness).1.prog[i] = cp.prog[i]'(h.size ▸ hi') := rfl
  have e3 : ProverAsm.Model.Trace.insAt prog i = prog.instructions ⟨i, hi'⟩ := by
    unfold ProverAsm.Model.Trace.insAt
    simp [hi']
  rw [e2, e3, ho]
  exact opIns_toIsa _

end

end ProverX64V3Clmul.Execute.WalkMem

#guard_axioms ProverAsm.Model.Execute.Compiled.Encodes.insMatch
