module

public import ProverAsm.Bus.X64.Products.Defs

/-!
# `prove_products_with`: the shape facts its callees' contracts take

The closures' and the jobs' contracts (`Products/Defs.lean`) take facts that the body's own data
gives by construction:

- the identity's runs, and those coarsened, are sorted (`sorted_identity`): the runs the leaves
  hold are, and `coarsen` keeps them so (`sorted_coarsen`);
- a `SplitEq` that `SplitEq::new` builds over at least three variables has `3 ≤ loBits < 67`, its
  `lo8` covers any groups' low indices (`LoFits.of_new`), and its
  `hi` table covers every block of groups the vertical kernels flush (`splitEq_shape`).
-/

namespace ProverAsm.Bus.X64.Products

open ProverAsm.Model.Gkr

@[expose] public section

/-- **Coarsened runs stay sorted**, any number of times. -/
theorem sorted_identity {ones : List (Nat × Nat)} (h : Sorted ones) (s t : Nat) :
    Sorted (coarsen ones s) ∧ Sorted (coarsen (coarsen ones s) t) :=
  ⟨sorted_coarsen h s, sorted_coarsen (sorted_coarsen h s) t⟩

/-- **`SplitEq::new` fits the groups** (`EqFits`): over `3 ≤ |vars| < 67` variables, when the `G`
groups of eight pairs are at most `2^|vars| / 8`. -/
theorem splitEq_shape {vars : List LeanVM.Parameters.E} (h3 : 3 ≤ vars.length) (h67 : vars.length < 67)
    {G : Nat} (hG : 8 * G ≤ 2 ^ vars.length) : EqFits (SplitEq.new vars) G := by
  have hlo := SplitEq.three_le_loBits h3
  have hle := SplitEq.loBits_le vars
  refine ⟨hlo, by omega, ?_⟩
  generalize hL : (SplitEq.new vars).loBits = L at hlo hle
  have hhi : (SplitEq.new vars).hi.size = 2 ^ (vars.length - L) := by
    rw [← hL]; simp only [SplitEq.new, size_eqTable, List.length_drop]
  rw [hhi]
  have e : 2 ^ vars.length = 8 * (2 ^ (L - 3) * 2 ^ (vars.length - L)) := by
    rw [← Nat.pow_add, show 8 = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega
  have hp : 0 < 2 ^ (L - 3) := Nat.two_pow_pos _
  have hq : 0 < 2 ^ (vars.length - L) := Nat.two_pow_pos _
  rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]
  rw [e] at hG
  have hX := Nat.mul_pos hp hq
  generalize 2 ^ (L - 3) * 2 ^ (vars.length - L) = X at hG hX ⊢
  omega

/-- **`SplitEq::new`'s `lo8` covers any groups' low indices** (`LoFits`): over at least three
variables, `lo` has `2^loBits` entries, `loBits ≥ 3`. Below three variables `loBits` is their count and
`lo8` is empty, so `LoFits` holds only of no groups. -/
theorem LoFits.of_new {vars : List LeanVM.Parameters.E} (h3 : 3 ≤ vars.length) (G : Nat) :
    LoFits (SplitEq.new vars) G := by
  have hlo := SplitEq.three_le_loBits h3
  have hs : (SplitEq.new vars).lo.size = 2 ^ (SplitEq.new vars).loBits := by
    have hle := SplitEq.loBits_le vars
    simp only [SplitEq.new, size_eqTable, List.length_take] at hle ⊢
    rw [Nat.min_eq_left hle]
  unfold LoFits
  rw [hs]
  generalize (SplitEq.new vars).loBits = L at hlo ⊢
  rw [show 2 ^ L = 2 ^ (L - 3) * 8 by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega,
    Nat.mul_div_cancel _ (by decide)]
  exact Nat.min_le_right _ _

end

end ProverAsm.Bus.X64.Products
