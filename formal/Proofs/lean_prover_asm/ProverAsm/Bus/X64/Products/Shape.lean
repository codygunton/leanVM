module

public import ProverAsm.Bus.X64.Products.Defs

/-!
# `prove_products_with`: the shape facts its callees' contracts take

The closures' and the jobs' contracts (`Products/Defs.lean`) take facts that the body's own data
gives by construction:

- the identity's runs, and those coarsened, are sorted (`sorted_identity`): the runs the leaves
  hold are, and `coarsen` keeps them so (`sorted_coarsen`);
- a `SplitEq` that `SplitEq::new` builds over at least three variables has `3 ≤ loBits < 67` and its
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

/-- **`SplitEq::new` has a factor of each table for every pair** (`EqCovers`) below `2^|vars|`. -/
theorem splitEq_covers {vars : List LeanVM.Parameters.E} {n : Nat} (hn : n ≤ 2 ^ vars.length) :
    EqCovers (SplitEq.new vars) n := by
  have hle := SplitEq.loBits_le vars
  have hlo : (SplitEq.new vars).lo.size = 2 ^ (SplitEq.new vars).loBits := by
    simp only [SplitEq.new, size_eqTable, List.length_take]
    congr 1
    exact Nat.min_eq_left hle
  have hhi : (SplitEq.new vars).hi.size = 2 ^ (vars.length - (SplitEq.new vars).loBits) := by
    simp only [SplitEq.new, size_eqTable, List.length_drop]
  intro p hp
  rw [hlo, hhi]
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hle]
  exact lt_of_lt_of_le hp hn

/-- **`SplitEq::new`'s `lo8` covers the groups' low indices** (`LoFits`), over at least three variables. -/
theorem splitEq_loFits {vars : List LeanVM.Parameters.E} (h3 : 3 ≤ vars.length) (G : Nat) :
    LoFits (SplitEq.new vars) G := by
  have hle := SplitEq.loBits_le vars
  have h3' := SplitEq.three_le_loBits h3
  have hlo : (SplitEq.new vars).lo.size = 2 ^ (SplitEq.new vars).loBits := by
    simp only [SplitEq.new, size_eqTable, List.length_take]
    congr 1
    exact Nat.min_eq_left hle
  unfold LoFits
  rw [hlo]
  generalize (SplitEq.new vars).loBits = L at h3' ⊢
  have e : 2 ^ L = 2 ^ (L - 3) * 8 := by
    rw [show 8 = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mul_div_cancel _ (by decide)]
  exact Nat.min_le_right _ _

end

end ProverAsm.Bus.X64.Products
