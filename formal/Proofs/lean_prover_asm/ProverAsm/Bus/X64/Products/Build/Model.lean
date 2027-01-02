module

public import ProverAsm.Bus.X64.Products.Build.State
public import ProverAsm.Model.Gkr.Products.Levels
public import ProverAsm.Model.Gkr.Products.Build
import ProverAsm.Heavy

/-!
# A tree's levels: what the next level holds

`nextOf xs`: the products of the four-tuples of a stored level, the scalars past its end being ones. It is the stored level two up (`next_stores`). Its full rows are `rowsOf xs` (`nextOf_split`), which the job and `products_into` compute (`two_pairs`, `vals_eq`).
-/

namespace ProverAsm.Bus.X64.Products.Build

open ProverAsm.Model.Gkr ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The next level of a stored level. -/
def nextOf (xs : List E) : List E := (List.range ((xs.length + 3) / 4)).map (prod4One xs.toArray)

/-- The products of its full rows. -/
def rowsOf (xs : List E) : List E := (List.range (xs.length / 4)).map (prod4 xs.toArray)

end

public section

theorem length_nextOf (xs : List E) : (nextOf xs).length = (xs.length + 3) / 4 := by simp [nextOf]
theorem length_rowsOf (xs : List E) : (rowsOf xs).length = xs.length / 4 := by simp [rowsOf]

/-- `products_into`'s and the job's form of the products. -/
theorem two_pairs (c : Array E) : (mulPairsA (mulPairsA c)).toList = (List.range (c.size / 4)).map (prod4 c) := by
  have hs : (mulPairsA (mulPairsA c)).size = c.size / 4 := by rw [size_mulPairsA, size_mulPairsA]; omega
  refine List.ext_getElem (by simp [hs]) fun i h1 h2 ↦ ?_
  rw [Array.length_toList, hs] at h1
  have e : (mulPairsA (mulPairsA c)).toList[i]'(by rw [Array.length_toList, hs]; exact h1) = (mulPairsA (mulPairsA c)).getD i 0 := by
    simp [Array.getD_eq_getD_getElem?, hs, h1]
  rw [e, getD_mulPairsA _ (by rw [size_mulPairsA]; omega), getD_mulPairsA _ (by omega), getD_mulPairsA _ (by omega), List.getElem_map, List.getElem_range, prod4]
  congr 2 <;> congr 1 <;> omega

theorem rowsOf_eq (xs : List E) : rowsOf xs = (mulPairsA (mulPairsA xs.toArray)).toList := by rw [two_pairs]; rfl

/-- A chunk's products are those of its rows. -/
theorem vals_eq (xs : List E) {a n : Nat} (h : 4 * (a + n) ≤ xs.length) : (mulPairsA (mulPairsA (xs.toArray.extract (4 * a) (4 * (a + n))))).toList = (List.range n).map fun i ↦ prod4 xs.toArray (a + i) := by
  rw [two_pairs, Array.size_extract, List.size_toArray, Nat.min_eq_left h, show (4 * (a + n) - 4 * a) / 4 = n by omega]
  refine List.map_congr_left fun i hi ↦ ?_
  have := List.mem_range.mp hi
  rw [prod4_extract xs.toArray h (by omega) (by omega), Nat.mul_div_cancel_left _ (by decide)]

/-- **The next level** is its full rows and the last one, if there is a last row that is not full. -/
theorem nextOf_split (xs : List E) : nextOf xs = rowsOf xs ++ if xs.length % 4 = 0 then [] else [prod4One xs.toArray (xs.length / 4)] := by
  have h : (List.range (xs.length / 4)).map (prod4One xs.toArray) = rowsOf xs := List.map_congr_left fun i hi ↦ by
    have := List.mem_range.mp hi
    exact (prod4_eq_prod4One (by rw [List.size_toArray]; omega)).symm
  rw [nextOf, ← h]
  split
  · rw [show (xs.length + 3) / 4 = xs.length / 4 by omega, List.append_nil]
  · rw [show (xs.length + 3) / 4 = xs.length / 4 + 1 by omega, List.range_succ, List.map_append]; rfl

/-- **The next level is the stored level two up.** -/
theorem next_stores {xs : List E} {T : Array E} (h : StoresLevel xs T) (h4 : T.size % 4 = 0) : StoresLevel (nextOf xs) (mulPairsA (mulPairsA T)) := by
  obtain ⟨h0, hle, hv⟩ := h
  have hs : (mulPairsA (mulPairsA T)).size = T.size / 4 := by rw [size_mulPairsA, size_mulPairsA]; omega
  have e1 : ∀ i, xs.toArray.getD i 1 = xs.getD i 1 := fun i ↦ by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  refine ⟨by rw [length_nextOf]; omega, by rw [length_nextOf, hs]; omega, fun i hi ↦ ?_⟩
  rw [hs] at hi
  rw [getD_mulPairsA _ (by rw [size_mulPairsA]; omega), getD_mulPairsA _ (by omega), getD_mulPairsA _ (by omega), hv _ (by omega), hv _ (by omega), hv _ (by omega), hv _ (by omega)]
  have e : (nextOf xs).getD i 1 = prod4One xs.toArray i := by
    rw [nextOf, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases h : i < (xs.length + 3) / 4
    · rw [List.getElem?_range h]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
      have g : ∀ j, xs.length ≤ j → xs.toArray.getD j 1 = 1 := fun j hj ↦ by rw [e1, List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]; rfl
      rw [prod4One, g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega)]
      simp
  rw [e, prod4One, e1, e1, e1, e1]
  congr 2 <;> congr 1 <;> omega

section
variable {g : ProductsArgs} {u : Fin 3}

theorem layer_get {i : Nat} (hi : i ≤ g.D) : (layersOf g u).getD i #[] = treeLevel (g.P u) i := by rw [layersOf, getD_treeLayers _ _ _ hi]

theorem layer_size (hP : (g.P u).size = 2 ^ g.D) {i : Nat} (hi : i ≤ g.D) : ((layersOf g u).getD i #[]).size = 2 ^ (g.D - i) := by
  rw [layer_get hi, size_treeLevel, hP, Nat.pow_div hi (by decide)]

/-- The level two up. -/
theorem layer_next (hP : (g.P u).size = 2 ^ g.D) {i : Nat} (hi : i + 2 ≤ g.D) {xs : List E} (h : StoresLevel xs ((layersOf g u).getD i #[])) : StoresLevel (nextOf xs) ((layersOf g u).getD (i + 2) #[]) := by
  have hs := layer_size (u := u) hP (i := i) (by omega)
  rw [layer_get (by omega)] at h hs ⊢
  refine next_stores h ?_
  rw [hs, show g.D - i = (g.D - i - 2) + 2 by omega, Nat.pow_add]
  omega

/-- The level under the root has one scalar or two; the root is their product. -/
theorem layer_root (hP : (g.P u).size = 2 ^ g.D) {i : Nat} (hi : i + 1 = g.D) {xs : List E} (h : StoresLevel xs ((layersOf g u).getD i #[])) :
    (xs.length = 1 ∨ xs.length = 2) ∧ StoresLevel [if xs.length = 1 then xs.getD 0 0 else xs.getD 0 0 * xs.getD 1 0] ((layersOf g u).getD g.D #[]) := by
  have hs := layer_size (u := u) hP (i := i) (by omega)
  rw [show g.D - i = 1 by omega] at hs
  have h0 := h.1
  have h1 := h.2.1
  refine ⟨by omega, ?_⟩
  rw [layer_get (by omega)] at h hs
  rw [layer_get le_rfl, ← hi]
  obtain ⟨a, b, c⟩ := h
  have e1 : ∀ i x, xs.toArray.getD i x = xs.getD i x := fun i x ↦ by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have := levelRep_root (s := xs.toArray) ⟨a, b, fun i hi ↦ by rw [e1]; exact c i hi⟩ hs
  obtain ⟨d1, d2, d3⟩ := this
  refine ⟨Nat.one_pos, ?_, fun i hi ↦ ?_⟩
  · have hm : (treeLevel (g.P u) (i + 1)).size = 1 := by rw [treeLevel, size_mulPairsA, hs]; rfl
    rw [hm]; exact le_rfl
  · rw [treeLevel, d3 i hi]
    rw [List.size_toArray, e1, e1]
    split <;> simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

end

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.layer_next
#guard_axioms ProverAsm.Bus.X64.Products.Build.layer_root
#guard_axioms ProverAsm.Bus.X64.Products.Build.nextOf_split
