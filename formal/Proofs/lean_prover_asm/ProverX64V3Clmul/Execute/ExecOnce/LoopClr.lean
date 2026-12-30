module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopMatch
import ProverX64V3Clmul.Execute.ExecOnce.LoopKit
import ProverX64V3Clmul.Pool.Fixups.GroupScan
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the lowest match cleared (543 and 551)

- `and_pred_testBit`: `m & (m - 1)` is `m` without its lowest bit;
- `clrS_eval`, `clrZ_eval`: the code's form of it (`lea -1`, `and` on 16 bits) and its test for zero;
- `BktG.drop`: the match's bucket holds another key: the matches left are the others.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- `m - 1` on 32 bits, `m` ghost 125. -/
def predS : Sym := .un .trunc .W32 (.bin .add .W64 (.var 125) (.lit 18446744073709551615))

/-- The matches left after the lowest. -/
def clrS : Sym := .un .trunc .W32 (.bin .merge .W16 predS (.bin .and .W16 predS (.var 125)))

/-- Some are left. -/
def clrZ : SBool := .not (.cmp .eq .W16 (.bin .and .W16 predS (.var 125)) (.lit 0))

end

public section

/-- **`m & (m - 1)`** clears the lowest bit. -/
theorem and_pred_testBit {m b : Nat} (hb : m.testBit b = true) (hlow : ∀ j < b, m.testBit j = false) (i : Nat) :
    (m &&& (m - 1)).testBit i = (m.testBit i && decide (i ≠ b)) := by
  have hr : m % 2 ^ (b + 1) = 2 ^ b := by
    refine Nat.eq_of_testBit_eq fun j ↦ ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy j b with h | rfl | h
    · rw [hlow j h, Bool.and_false, decide_eq_false (by omega)]
    · rw [hb, Bool.and_true, decide_eq_true (Nat.lt_succ_self _), decide_eq_true rfl]
    · rw [decide_eq_false (by omega), Bool.false_and, decide_eq_false (by omega)]
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hlt : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b)
  have hm : m = 2 ^ (b + 1) * (m / 2 ^ (b + 1)) + 2 ^ b := by
    have := Nat.div_add_mod m (2 ^ (b + 1))
    rw [hr] at this
    exact this.symm
  have hp : m - 1 = 2 ^ (b + 1) * (m / 2 ^ (b + 1)) + (2 ^ b - 1) := by omega
  rw [Nat.testBit_and]
  rcases Nat.lt_trichotomy i b with h | rfl | h
  · rw [hlow i h, Bool.false_and, Bool.false_and]
  · rw [hp, Nat.testBit_two_pow_mul_add _ (by omega), ite_eq_left (Nat.lt_succ_self _), Nat.testBit_two_pow_sub_one,
      decide_eq_false (Nat.lt_irrefl _), Bool.and_false, decide_eq_false (fun h ↦ h rfl), Bool.and_false]
  · have he : (m - 1).testBit i = m.testBit i := by
      have h1 := congrArg (Nat.testBit · i) hp
      have h2 := congrArg (Nat.testBit · i) hm
      simp only [Nat.testBit_two_pow_mul_add _ (show 2 ^ b - 1 < 2 ^ (b + 1) by omega),
        Nat.testBit_two_pow_mul_add _ hlt, show ¬ i < b + 1 by omega, ite_false] at h1 h2
      exact h1.trans h2.symm
    rw [he, Bool.and_self, decide_eq_true (show i ≠ b by omega), Bool.and_true]

section
variable [Kraken.Labels] {E : Env} {m : Nat}

theorem clrS_eval (h : E.vars 125 = BitVec.ofNat 64 m) (h0 : m ≠ 0) (hm : m < 2 ^ 16) :
    clrS.eval E = BitVec.ofNat 64 (m &&& (m - 1)) := by
  have h1 := ProverX64V3Clmul.Pool.Fixups.eval_clrLowOf (b := .r10)
    (env := { E with regs := fun _ ↦ E.vars 125 }) h (Nat.pos_of_ne_zero h0) hm
  exact h1

theorem clrZ_eval (h : E.vars 125 = BitVec.ofNat 64 m) (h0 : m ≠ 0) (hm : m < 2 ^ 16) :
    clrZ.eval E = !decide (m &&& (m - 1) = 0) := by
  have h1 := ProverX64V3Clmul.Pool.Fixups.eval_zBOf (b := .r10)
    (env := { E with regs := fun _ ↦ E.vars 125 }) h (Nat.pos_of_ne_zero h0) hm
  exact h1

end

variable {g1 g : Nat → BitVec 64} {e p ctrl : BitVec 64} {s : String} {v n m b : Nat}
  {t : HashTable.RawTable String Nat}

/-- **The bucket holds another key**: the matches left are the others. -/
theorem BktG.drop (hG : BktG g1 e p s v ctrl t n m b g) (hL : Left t s n m) (hk : t.key (grpI t s n b) ≠ s) :
    Left t s n (m &&& (m - 1)) :=
  hL.drop hk (and_pred_testBit hG.bit hG.low)

#guard_axioms BktG.drop
#guard_axioms clrS_eval
#guard_axioms clrZ_eval

end

end ProverX64V3Clmul.Execute.ExecOnce
