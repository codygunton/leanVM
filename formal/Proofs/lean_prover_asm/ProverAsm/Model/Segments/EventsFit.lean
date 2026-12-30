module

public import ProverAsm.Model.Segments.EventCount
public import ProverAsm.Model.Execute.PlanRel
public import ProverAsm.Model.Hints.Advice
import ProverAsm.Heavy

/-!
# The condition on a program's hints under which a segment's events fit

`eventsFit adv`, a Boolean on the advice: no pc's hints look at more than `2 ^ 30 - 8` cells (`hintReads`). `readsAt_le`: then no pc's hints of the plan do. So each state of a
segment's walk has room for its next step (`segFits_of`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover LeanVM.Semantics
open ProverAsm.Model.Execute (WalkState Plan RHint HintRel PlanRel GPowTable destReads startReads maxSteps)

@[expose] public section

/-- The cells whose state a hint of the statement looks at: `RHint.reads` of the prover's hint. -/
def hintReads : Exec.Hint → Nat
  | .frameAddress .. | .cellAddress .. | .alloc .. | .witnessStack .. => 0
  | .allocFrames .. | .allocDyn .. | .allocArm .. | .witnessHeap .. | .fieldLimbs .. | .inverse .. => 1
  | .log2Ceil bits _ nbits _ => nbits + destReads bits
  | .bitDecompose _ bits _ | .bitDecomposeExp _ bits _ => destReads bits + 1
  | .digitDecomposeExp _ dst _ _ _ _ startCell => destReads dst + startReads startCell + 1
  | .windowsExp _ dest _ _ _ _ => destReads dest + 1

/-- **No pc's hints look at more than `2 ^ 30 - 8` cells.**

To meet it, a caller needs only the advice's hints: for each pc, the sum of `hintReads` over its list, which the hints' fields give (kind, `log2Ceil`'s `nbits`, whether a
destination is a heap pointer, whether there is a start cell). The instructions, the witness streams and the run do not enter.

That the statement's executor halts on the input is not known to give it, and by reading (this is not proved) it does not: the executor reads an unwritten cell as zero in a
hint, so a loop whose pc has more `log2Ceil` hints than this, all on cells that nobody writes, halts too. Nor does `ValidInput`, which bounds each hint but not a pc's list. -/
def eventsFit (adv : Exec.Advice) : Bool := adv.hints.all fun e ↦ decide ((e.2.map hintReads).sum ≤ 2 ^ 30 - 8)

end

public section

/-- **The condition depends on the compiled program's hint table alone**, not on the witness streams: a compiled program's advice has the table's hints for every witness. -/
theorem eventsFit_advice (cp : ProverAsm.Model.Execute.Compiled) (w w' : List (String × List (List E))) :
    eventsFit (cp.advice w) = eventsFit (cp.advice w') := rfl

/-- **For every witness**, if the hint table's lists look at few enough cells. -/
theorem eventsFit_of_table {cp : ProverAsm.Model.Execute.Compiled} (h : ∀ e ∈ cp.hints, ((e.2.filterMap RHint.toExec).map hintReads).sum ≤ 2 ^ 30 - 8)
    (w : List (String × List (List E))) : eventsFit (cp.advice w) = true := by
  unfold eventsFit ProverAsm.Model.Execute.Compiled.advice
  rw [List.all_map, List.all_eq_true]
  exact fun e he ↦ decide_eq_true (h e he)

theorem reads_eq {names : Array String} {h : RHint} {sid : Nat} {h' : Exec.Hint} (hr : HintRel names h sid h') : h.reads = hintReads h' := by
  cases hr <;> rfl

private theorem sum_eq {names : Array String} {l : List (RHint × Nat)} {l' : List Exec.Hint}
    (h : List.Forall₂ (fun (hs : RHint × Nat) h' ↦ HintRel names hs.1 hs.2 h') l l') : (l.map fun x ↦ x.1.reads).sum = (l'.map hintReads).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, reads_eq h, ih]

private theorem mem_of_lookup {β : Type} : ∀ {l : List (Nat × β)} {k : Nat} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (k', v') :: l, k, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      cases h
      rw [beq_iff_eq.mp he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- **The plan's hints at a pc look at no more cells than the condition allows.** -/
theorem readsAt_le {names : Array String} {plan : Plan} {C : Exec.Ctx} {prog : LeanIsaProgram} {adv : Exec.Advice} (hP : PlanRel names plan C)
    (hC : Exec.Ctx.of prog adv = .ok C) (hd : (adv.hints.map (·.1)).Nodup) (hf : eventsFit adv = true) {pc : Nat} (hpc : pc < plan.prog.size) :
    plan.readsAt pc ≤ 2 ^ 30 - 8 := by
  have h1 : plan.readsAt pc = ((C.hints[pc]?.getD []).map hintReads).sum := sum_eq (hP.hints pc hpc)
  rw [h1, ProverAsm.Model.Hints.ctxOf_hints hC, ProverAsm.Model.Hints.hintTable_getElem? (List.pairwise_map.mp hd)]
  split
  · rw [Option.getD_some]
    cases hl : adv.hints.lookup pc with
    | none => exact Nat.zero_le _
    | some l => exact of_decide_eq_true (List.all_eq_true.mp hf _ (mem_of_lookup hl))
  · exact Nat.zero_le _

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **From the condition on the advice**, each state of a segment's walk where the loop goes on has room for the events of its next step, and one more. -/
theorem segFits_of {names : Array String} {plan : Plan} {C : Exec.Ctx} {prog : LeanIsaProgram} {adv : Exec.Advice} (hP : PlanRel names plan C)
    (hC : Exec.Ctx.of prog adv = .ok C) (hd : (adv.hints.map (·.1)).Nodup) (hf : eventsFit adv = true) (h0 : 0 < plan.prog.size)
    {si : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat} {t : WalkState T × SegOut}
    (h : Reaches (segInterp (T := T) plan) (segInit si p bs c) t) (hh : (segInterp (T := T) plan).head t = .ok false) (hst : t.2.1.steps < maxSteps) :
    Fits (toSegMem t) (plan.readsAt t.2.1.pc + 6) :=
  segFits (fun _ hpc ↦ readsAt_le hP hC hd hf (Nat.lt_of_le_pred h0 hpc)) h hh hst

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Segments.segFits_of
#guard_axioms ProverAsm.Model.Segments.eventsFit_of_table
