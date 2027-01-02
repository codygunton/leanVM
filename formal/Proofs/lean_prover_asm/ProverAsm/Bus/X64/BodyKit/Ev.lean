module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.BodyKit.Arith
public meta import Lean.Elab.Tactic.Simp
public meta import Lean.Elab.Tactic.Simproc
import ProverAsm.Heavy

/-!
# The value of a symbolic expression at a template

- `ev`: a `Sym` or a `SBool` at the environment of a template becomes an expression of words, its ghosts the entries of the template's list.
- `word`: an equation of words by `omega`, each side a number or a place `off p n`.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

public meta section
open Lean Meta Simp

/-- Entry `n` of a list that is explicit up to reduction. -/
def nthEntry : Nat → Expr → MetaM (Option Expr)
  | n, l => do
    let l ← withDefault (whnf l)
    let some (_, h, t) := l.app3? ``List.cons | return none
    match n with
    | 0 => return some h.headBeta
    | n + 1 => nthEntry n t

/-- Ghost `n` of `ghosts m0 vs`. -/
def ghostAt (g : Expr) (n : Nat) : MetaM (Option Expr) := do
  let g ← whnfR g
  let_expr ghosts _ m0 vs := g | return none
  if n = 17 then return some (← mkAppM ``frameBase #[m0])
  if n < 18 then return none
  nthEntry (n - 18) vs

/-- A ghost of a template. -/
dsimproc_decl evVar (Env.vars _ _) := fun e ↦ do
  let env := e.appFn!.appArg!
  let some n ← getNatValue? e.appArg! | return .continue
  let env ← instantiateMVars env
  let env ← if env.isFVar then (do match ← env.fvarId!.getValue? with | some v => pure v | none => pure env) else pure env
  let g := env.getAppArgs
  unless env.isAppOf ``Cut.envAt do return .continue
  for a in g do
    if let some v ← (try ghostAt a n catch _ => pure none) then return .done v
  return .continue

/-- The base of a region of a template. -/
dsimproc_decl evBase (Env.base _ _) := fun e ↦ do
  let env := e.appFn!.appArg!
  let some n ← getNatValue? e.appArg! | return .continue
  let env ← if env.isFVar then (do match ← env.fvarId!.getValue? with | some v => pure v | none => pure env) else pure env
  unless env.isAppOf ``Cut.envAt do return .continue
  let g := env.getAppArgs
  for a in g do
    if (← inferType a).isConstOf ``Cut then
      let some r ← nthEntry n (← mkAppM ``Cut.rs #[a]) | return .continue
      let r ← withDefault (whnf r)
      let some (_, _, i, _) := r.app4? ``Prod.mk | return .continue
      let some i := (← getNatValue? i) <|> (← withDefault (whnf i)).rawNatLit? | return .continue
      for b in g do
        if let some v ← (try ghostAt b i catch _ => pure none) then return .done v
  return .continue

end

public section

theorem or64 (x y : BitVec 64) : BinOp.or.apply .W64 x y = x ||| y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x ||| BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

section
variable {p : BitVec 64} {a b : Nat}
open ProverAsm.Statement.Commit (off)

theorem num_eq (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h ↦ by rw [← ofNat_word ha, h, ofNat_word hb], fun h ↦ by rw [h]⟩

theorem off_eq (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : off p a = off p b ↔ a = b :=
  ⟨fun h ↦ (num_eq ha hb).mp (by unfold off at h; exact add_left_cancel h), fun h ↦ by rw [h]⟩

theorem off_add : off p a + BitVec.ofNat 64 b = off p (a + b) := by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add_off : BitVec.ofNat 64 b + off p a = off p (a + b) := by rw [BitVec.add_comm, off_add]

theorem add_num : BitVec.ofNat 64 b + p = off p b := BitVec.add_comm _ _

theorem off_zero : off p 0 = p := BitVec.add_zero p

theorem num_sub (h : b ≤ a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [ofNat_word (by omega), ofNat_word ha]; exact h), ofNat_word ha, ofNat_word (by omega), ofNat_word (by omega)]

/-- A number less `k`, by adding `2 ^ 64 - k`. -/
theorem num_dec {k : Nat} (hc : b + k = 2 ^ 64) (h : k ≤ a) : BitVec.ofNat 64 b + BitVec.ofNat 64 a = BitVec.ofNat 64 (a - k) := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show b + a = 2 ^ 64 + (a - k) by omega, Nat.add_mod_left]

/-- A number less another and one, by the complement. -/
theorem num_not (h : b < a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a + UnOp.not.apply .W64 (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b - 1) := by
  have e : UnOp.not.apply .W64 (BitVec.ofNat 64 b) = ~~~BitVec.ofNat 64 b := by
    show BitVec.setWidth 64 (~~~BitVec.setWidth 64 (BitVec.ofNat 64 b)) = _
    simp only [BitVec.setWidth_eq]
  have e2 : ~~~BitVec.ofNat 64 b = BitVec.ofNat 64 (2 ^ 64 - 1 - b) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_not, ofNat_word (by omega), ofNat_word (by omega)]
  rw [e, e2, BitVec.add_comm, num_dec (k := b + 1) (by omega) (by omega)]
  congr 1

/-- The code's test of a number's last bit. -/
theorem even8 (n : Nat) : CmpOp.eq.apply .W8 (BinOp.and.apply .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (n % 2 = 0) := by
  show (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 n) &&& BitVec.setWidth 8 (BitVec.ofNat 64 1))) == BitVec.setWidth 8 (BitVec.ofNat 64 0)) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  have e : (BitVec.setWidth 8 (BitVec.ofNat 64 n) &&& BitVec.setWidth 8 (BitVec.ofNat 64 1)).toNat = n % 2 := by
    rw [BitVec.toNat_and, show (BitVec.setWidth 8 (BitVec.ofNat 64 1)).toNat = 1 from rfl, Nat.and_one_is_mod, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, e, show (BitVec.setWidth 8 (BitVec.ofNat 64 0)).toNat = 0 from rfl]
  omega

/-- A mask of the bits from `i` up to `j`. -/
theorem and_mask {x y : BitVec 64} {i j : Nat} (hab : i ≤ j) (hy : y.toNat = (2 ^ (j - i) - 1) * 2 ^ i) (hx : x.toNat < 2 ^ j) : (x &&& y).toNat = x.toNat / 2 ^ i * 2 ^ i := by
  rw [BitVec.toNat_and, hy]
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h1 : i ≤ k
  · rw [Nat.sub_add_cancel h1]
    by_cases h2 : k < j
    · simp [h1, show k - i < j - i by omega]
    · have : x.toNat.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h1]

theorem num_shl : BitVec.ofNat 64 a <<< b = BitVec.ofNat 64 (a * 2 ^ b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod]

theorem num_congr (h : a = b) : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by rw [h]

theorem off_congr (h : a = b) : off p a = off p b := by rw [h]

end

end

/-- A symbolic value at a template, as words. -/
macro "ev" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    simp only [Sym.eval, SBool.eval, evVar, evBase, add64, sub64, mul64, and64, or64, xor64, eq64, ult64, shl64, shr64, Nat.reduceLT, BitVec.and_self, add_ofInt_zero, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.or_eq_false_iff] $(loc)?
    try simp only [BitVec.ofInt_natCast, BitVec.ofInt_ofNat] $(loc)?))

/-- An equation of words, as one of numbers. -/
macro "word" : tactic =>
  `(tactic| first
    | (simp only [off_add, add_off, num_shl, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]; done)
    | (simp only [off_add, add_off, num_shl, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]; first | rfl | (apply num_congr; omega) | (apply off_congr; omega))
    | (first | (apply num_congr; omega) | (apply off_congr; omega)))

end ProverAsm.Bus.X64.BodyKit
