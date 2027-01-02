module

public import ProverX64V3Clmul.Whir.LanesDot.Contract
public import ProverX64V3Clmul.Whir.AdjacentDots.Terms
public import ProverX64V3Clmul.Whir.Slots.Vals

/-!
# The words of `dot`'s sum as terms

`uW u i`: word `i < 6` of an unreduced element; `Acc6`: six ghosts hold them. `dotT`: the terms of the words of `dotU` (`den_dotT`), the elements named; `endC6`: the
check that a table's ghosts hold them (`endC6_sound`).
-/

namespace ProverX64V3Clmul.Whir.LanesDot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.RowsSums

@[expose] public section

/-- Word `i` of an unreduced element: the low and the high word of each coefficient. -/
def uW (u : F192Unreduced) (i : Nat) : BitVec 64 := half (decide (i % 2 = 1)) (coef u (i / 2))

/-- The ghosts from `b` on are the words of `u`. -/
def Acc6 (g : Nat → BitVec 64) (b : Nat) (u : F192Unreduced) : Prop := ∀ i < 6, g (b + i) = uW u i

/-- The check of six ghosts' values. -/
def accC6 (σ : List (Nat × Sym)) (b : Nat) (f : Nat → Sym) : Bool := (List.range 6).all fun i ↦ decide (sv σ (b + i) = f i)

/-- The terms of the word `i` after `n` products more: the elements of `a` are named from `0`, those of `p` from `b`, the words before from `w`. -/
def dotT (b w i : Nat) : Nat → List Term
  | 0 => [(0, .v (w + i))]
  | n + 1 => addT (coefT (decide (i % 2 = 1)) [n] [b + n] (i / 2)) (dotT b w i n)

/-- Word `i` of the ghosts from `a` on has the terms `ts i`. -/
def endC6 (a : Nat) (ts : Nat → List Term) (e : Tab) : Bool :=
  (List.range 6).all fun i ↦ match List.lookup (a + i) e with
    | some l => decide (addT l (ts i) = [])
    | none => false

end

public section

theorem uW_xor (u v : F192Unreduced) (i : Nat) : uW (u.xor v) i = uW u i ^^^ uW v i := by
  unfold uW
  rw [coef_xor, half_xor]

theorem uW_zero {i : Nat} (hi : i < 6) : uW unredZero i = 0#64 := by interval_cases i <;> rfl

theorem accC6_get [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {b : Nat} {f : Nat → Sym} (h : accC6 σ b f = true) {i : Nat} (hi : i < 6) :
    gOf σ env (b + i) = (f i).eval env := by
  have := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  unfold gOf
  rw [this]

variable {el : Nat → F192}

/-- **The words of the sum with `n` products more.** -/
theorem den_dotT {b w : Nat} {u : F192Unreduced} {i : Nat} (hw : limbN el (w + i) = uW u i) (hi : i < 6) :
    ∀ n, den (limbN el) (dotT b w i n) = uW (u.xor (dotU (fun j ↦ el j) (fun j ↦ el (b + j)) n)) i
  | 0 => by
    show den _ [(0, .v (w + i))] = _
    rw [uW_xor, show dotU _ _ 0 = unredZero from rfl, uW_zero hi, BitVec.xor_zero, ← hw]
    simp [den, opV, Atom.val]
  | n + 1 => by
    show den _ (addT _ _) = uW (F192Unreduced.xor u (F192Unreduced.xor _ _)) i
    rw [den_addT, den_coefT _ _ _ (by omega), sumE_one, sumE_one, den_dotT hw hi n, uW_xor, uW_xor, uW_xor, BitVec.xor_comm, BitVec.xor_assoc]
    rfl

theorem endC6_sound {a : Nat} {ts : Nat → List Term} {e : Tab} (h : endC6 a ts e = true) {i : Nat} (hi : i < 6) :
    ∃ l, List.lookup (a + i) e = some l ∧ ∀ b, den b l = den b (ts i) := by
  have h := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  split at h
  · rename_i l hl
    exact ⟨l, hl, fun b ↦ eq_of_addT (of_decide_eq_true h)⟩
  · cases h

end

end ProverX64V3Clmul.Whir.LanesDot
