module

public import ProverAsm.Whir.Rec.Weights.FoldRow
public import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith

/-!
# The obligations of a walk over the frame, from the hypotheses (x86-64)

`seg_walk` asks for the registers and the words of its template. `seg_regs A` proves the former for a template `A` whose values are hypotheses of the context, `seg_words A` the latter from a list of facts. `eq_dec` and `ult_dec` read a comparison of two numbers.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Whir.Rec.Commit

/-- The registers of the template `A`: each is a hypothesis. -/
macro "seg_regs " A:ident : tactic => `(tactic| (
  intro p hp'
  simp only [$A:ident, List.mem_cons, List.not_mem_nil, or_false] at hp'
  repeat' (first | (rcases hp' with hp' | hp') | subst hp')
  all_goals first | exact .inl rfl | exact .inr (.inr (by assumption))))

/-- One word of a template: its fact is `t`. -/
macro "seg_word " t:term : tactic => `(tactic| first
  | exact ⟨rfl, .inl ⟨rfl, by decide, $t⟩⟩
  | exact ⟨rfl, .inr ⟨0, _, rfl, rfl, $t⟩⟩
  | exact ⟨rfl, .inr ⟨1, _, rfl, rfl, $t⟩⟩
  | exact ⟨rfl, .inr ⟨2, _, rfl, rfl, $t⟩⟩)

/-- The words of the template `A`, which `ds` unfold (`List.nil_append` if there is nothing to unfold): `ts` are their facts, in order, each of the frame or of a region. -/
macro "seg_words " A:ident "[" ds:ident,* "]" "[" ts:term,* "]" : tactic => do
  let ts ← ts.getElems.mapM fun t ↦ `(tactic| · seg_word $t)
  `(tactic| (
    intro w' hw'
    simp only [$A:ident, $[$ds:ident],*, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    repeat' (first | (rcases hw' with hw' | hw') | subst hw')
    $[$ts:tactic]*))

public section

/-- A comparison of two numbers, as the walk has it. -/
theorem eq_dec {x y : Nat} {z : Bool} (h1 : x < 2 ^ 64) (h2 : y < 2 ^ 64) (h : CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = z) : (x = y) ↔ z = true := by
  rw [← h, ProverAsm.Commit.X64.Keep.eq_nat h1 h2, decide_eq_true_iff]

theorem ult_dec {x y : Nat} {z : Bool} (h1 : x < 2 ^ 64) (h2 : y < 2 ^ 64) (h : CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = z) : (x < y) ↔ z = true := by
  rw [← h, ProverAsm.Commit.X64.Keep.ult_nat h1 h2, decide_eq_true_iff]

/-- The negated comparison, as a jump on "not equal" has it. -/
theorem ne_dec {x y : Nat} {z : Bool} (h1 : x < 2 ^ 64) (h2 : y < 2 ^ 64) (h : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) = z) : (x = y) ↔ z = false := by
  rw [← h, eq_dec h1 h2 rfl, Bool.not_eq_false']

end

end ProverAsm.Whir.Rec.Weights
