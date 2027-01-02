module

public import ProverAsm.Bus.X64.Rms.Acc
public import ProverAsm.Bus.X64.Rms.EndArith
import ProverAsm.Heavy

/-!
# The odd last row of a first message: its arithmetic

The last row has no partner, so the code takes the identity for it: in `round_message_scalar`'s arithmetic of a pair (`Rms.arith`) the scalars 4 to 7 are one, as the one atom `.v 4`, whose limbs 1 and 2 are zero and are left out of the
code's products. `odd_summand`: the pair's summand is `Rms.incr` of this arithmetic. `odd_sum`: `SplitEq::sum` over the one pair.
-/

namespace ProverAsm.Bus.X64.Products.Two.Odd

open LeanVM.Parameters ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products.Closure ProverAsm.Bus.X64.Rms
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)

@[expose] public section

/-- A product's operands. -/
def ops : Nat → List RD × List RD
  | 0 => ([.w], [.v 0])
  | 1 => ([.w], [.v 0, .v 4])
  | 2 => ([.v 2], [.v 3])
  | 3 => ([.v 2, .v 4], [.v 3, .v 4])
  | 4 => ([.p 0], [.v 1])
  | 5 => ([.p 1], [.v 1, .v 4])
  | 6 => ([.p 0, .p 1], [.v 4])
  | _ => ([.v 4], [.v 4])

/-- An atom's value, for the row `x` and the low factor `e`. -/
def val (x : Nat → E) (e : E) (a : RD) : E := atVal (fun k ↦ if k < 4 then x k else 1) e a

theorem one_limbs : ∀ m < 3, m ≠ 0 → lwk m (1 : E) = 0#64 := by decide +kernel

/-- **The arithmetic of the odd row**: scalar `k`'s limb `m` is at `24 k + 8 m` of the region `rowR`, and the low factor is the region `wR`. -/
def arith (rowR wR : Nat) (x : Nat → E) (e : E) : Arith RD where
  val a _ := val x e a
  ops a := match a with
    | .p n => if n < 8 then some (ops n) else none
    | _ => none
  load r off := if r = rowR ∧ off < 96 ∧ off % 8 = 0 then some (.v (off / 24), off % 24 / 8, 0)
    else if r = wR ∧ off < 24 ∧ off % 8 = 0 then some (.w, off / 8, 0) else none
  lane _ _ := 0
  zero a m := match a with
    | .v k => decide (4 ≤ k ∧ 0 < m ∧ m < 3)
    | _ => false
  zero_val a m i h := by
    cases a with
    | v k =>
      have h := of_decide_eq_true h
      show lwk m (if k < 4 then x k else 1) = _
      rw [ite_eq_right (by omega)]
      exact one_limbs m h.2.2 (by omega)
    | w => cases h
    | p n => cases h

theorem arith_ok (rowR wR : Nat) (x : Nat → E) (e : E) : (arith rowR wR x e).Ok := by
  intro P X Y h i
  cases P with
  | w => cases h
  | v k => cases h
  | p n =>
    simp only [arith] at h
    split at h
    · rename_i hn
      simp only [Option.some.injEq] at h
      rw [show X = (ops n).1 by rw [h], show Y = (ops n).2 by rw [h]]
      rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
      all_goals first | omega | simp [ops, Arith.sum, arith, val, atVal, add_mul, mul_add]
    · cases h

/-- The checks' arithmetic: every atom zero, but the identity. -/
def R0 : Arith RD := arith 1 2 (fun _ ↦ 0) 0

/-- Scalar `k` of the row. -/
def rowX (values : Array E) (pair k : Nat) : E := values.getD (8 * pair + k) 0

/-- **The row's summand is `formula`'s products.** -/
theorem odd_summand (rowR wR : Nat) (values : Array E) (pair : Nat) (e : E) (k : Fin 4) :
    quarticSummand (LayerState.lines values pair fun _ ↦ 1) e k = incr (arith rowR wR (rowX values pair) e) k.val := by
  fin_cases k <;> simp [quarticSummand, LayerState.lines, incr, formula, Arith.sum, arith, val, atVal, rowX] <;> ring2

/-- **`SplitEq::sum` over one pair.** -/
theorem odd_sum (eq : SplitEq) (p : Nat) (f : Nat → E → Msg) (k : Fin 4) : eq.sum (p, p + 1) f k = eq.hi.getD (p / 2 ^ eq.loBits) 0 * f p (eq.lo.getD (p % 2 ^ eq.loBits) 0) k := by
  have h1 : p + 1 ≤ (p / 2 ^ eq.loBits + 1) * 2 ^ eq.loBits := by
    have := Nat.lt_div_mul_add (a := p) (Nat.two_pow_pos eq.loBits)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  unfold SplitEq.sum
  simp only [Nat.add_sub_cancel_left]
  unfold SplitEq.sumFrom
  simp only [Nat.lt_succ_self, ↓reduceIte, Nat.min_eq_left h1, Nat.add_sub_cancel_left]
  unfold SplitEq.sumFrom
  simp [List.range', add4]

end

end ProverAsm.Bus.X64.Products.Two.Odd

#guard_axioms ProverAsm.Bus.X64.Products.Two.Odd.odd_summand
#guard_axioms ProverAsm.Bus.X64.Products.Two.Odd.odd_sum
#guard_axioms ProverAsm.Bus.X64.Products.Two.Odd.arith_ok
