module

public import ProverX64V3Clmul.Whir.AdjacentDots.Contract
public import ProverX64V3Clmul.Whir.Slots.Terms

/-!
# The words of `adjacent_dots`' sums as terms

`pairT`, `pairsT`: the terms of the sums' words of `dots` (`den_pairsT`), the elements named; `endC`: the check that a table's ghosts hold them (`endC_sound`).
-/

namespace ProverX64V3Clmul.Whir.AdjacentDots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.RowsSums

@[expose] public section

/-- The terms of the sums' word `i` for one pair: the elements named `f`, `f + 1` and `b`, `b + 1`. -/
def pairT (f b i : Nat) : List Term :=
  coefT (decide (i % 2 = 1)) (if i < 6 then [f] else [f, f + 1]) (if i < 6 then [b] else [b, b + 1]) (i % 6 / 2)

/-- The terms of the word `i` after `p` pairs more: the elements of `f` are named from `0`, those of `b` from `b`, the words before from `w`. -/
def pairsT (b w i : Nat) : Nat → List Term
  | 0 => [(0, .v (w + i))]
  | p + 1 => addT (pairT (2 * p) (b + 2 * p) i) (pairsT b w i p)

/-- Word `i` of the ghosts `ga` has the terms `ts i`. -/
def endC (ga : Nat → Nat) (ts : Nat → List Term) (e : Tab) : Bool :=
  (List.range 12).all fun i ↦ match List.lookup (ga i) e with
    | some l => decide (addT l (ts i) = [])
    | none => false

end

public section

/-! ## The sums' words -/

theorem half_sxor (s t : Sums) (i : Nat) : accW (sxor s t) i = accW s i ^^^ accW t i := by
  unfold accW sxor
  split <;> rw [coef_xor, half_xor]

theorem accW_zero {i : Nat} (hi : i < 12) : accW szero i = 0#64 := by interval_cases i <;> rfl

variable {el : Nat → F192}

theorem den_pairT (f b : Nat) (i : Nat) : den (limbN el) (pairT f b i) = accW (pairU (el f) (el (f + 1)) (el b) (el (b + 1))) i := by
  have hk : i % 6 / 2 < 3 := by omega
  unfold pairT accW pairU
  rw [den_coefT _ _ _ hk]
  by_cases h : i < 6
  · simp only [h, ite_true, sumE_one]
  · simp only [h, ite_false, sumE_two]

/-- **The words of the sums with `p` pairs more.** -/
theorem den_pairsT {b w : Nat} {s : Sums} {i : Nat} (hw : limbN el (w + i) = accW s i) (hi : i < 12) :
    ∀ p, den (limbN el) (pairsT b w i p) = accW (sxor s (dots (fun j ↦ el j) (fun j ↦ el (b + j)) p)) i
  | 0 => by
    show den _ [(0, .v (w + i))] = _
    rw [half_sxor, show dots _ _ 0 = szero from rfl, accW_zero hi, BitVec.xor_zero, ← hw]
    simp [den, opV, Atom.val]
  | p + 1 => by
    show den _ (addT _ _) = accW (sxor s (sxor _ _)) i
    rw [den_addT, den_pairT, den_pairsT hw hi p, half_sxor, half_sxor, half_sxor, BitVec.xor_comm, BitVec.xor_assoc]
    rfl

theorem endC_sound {ga : Nat → Nat} {ts : Nat → List Term} {e : Tab} (h : endC ga ts e = true) {i : Nat} (hi : i < 12) :
    ∃ l, List.lookup (ga i) e = some l ∧ ∀ b, den b l = den b (ts i) := by
  have h := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  split at h
  · rename_i l hl
    exact ⟨l, hl, fun b ↦ eq_of_addT (of_decide_eq_true h)⟩
  · cases h

end

end ProverX64V3Clmul.Whir.AdjacentDots
