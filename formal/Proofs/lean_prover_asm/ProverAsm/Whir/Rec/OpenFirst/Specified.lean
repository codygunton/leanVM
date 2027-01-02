module

public import ProverAsm.Whir.Rec.OpenFirst.PathEnd
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Whir.Rec.OpenFirst.LocalModel
import ProverAsm.Model.Merkle.Ood.Commit
import ProverAsm.Contract.Commit.Layout
import ProverAsm.Commit.X64.Keep.SegArriveRep
import ProverAsm.Heavy

/-!
# The openings of level 0: the bytes and the scalars are the specification's

- `openingOf_eq`: the opening that the code makes from the cut tree and the rows of the opened groups is the canonical opening of the stack's tree at the queries.
- `zeroRows_eq`: the opened rows as scalars are the live lanes of the tree's leaves.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle (CutTree rowWordsOf_bounds stackWord_eq buildTreeM_node opening_eq)
open ProverAsm.Contract.Commit (length_flatMap_toBytes)
open ProverAsm.Model.Whir.Recursive (rowLanes0)

public section

variable {a : RecArgs} {qs : List Nat}

/-- The opened rows as scalars, from the leaves of the stack's tree. -/
theorem zeroRows_eq : zeroRows a qs = qs.flatMap fun q ↦ rowLanes0 a.nLanes 64 ((stackTree a.μ a.ρ a.stack).word q) := rfl

/-- **A leaf of the stack's tree**: zeros, then the words of the codeword's row. -/
theorem leaf_word (hd : dom a ≤ 63) (h2 : a.nLanes ≤ 64) (hlen : a.stack.length = a.nLanes * 2 ^ (a.μ - 6)) {q : Nat} (hq : q < 2 ^ dom a) :
    stackWordFast a.μ a.ρ a.stack.toArray q = List.replicate (64 - rowWordsOf a.nLanes) 0 ++
      (List.range (rowWordsOf a.nLanes)).map (codewordAt (dom a) a.ρ (laneMsg a.stack a.nLanes (rowWordsOf a.nLanes) (2 ^ (a.μ - 6))) q) := by
  obtain ⟨r1, r2⟩ := rowWordsOf_bounds h2
  exact (stackWord_eq (μ := a.μ) (R := a.ρ) (stack := a.stack.toArray) (message := a.stack.toArray) (nLanes := a.nLanes) (rowWords := rowWordsOf a.nLanes) (p := q)
    (by rw [List.size_toArray]; exact hlen) (fun _ ↦ rfl) hd r1 r2 hq).trans (congrArg _ (List.map_congr_left fun l _ ↦ ProverAsm.Commit.X64.Keep.encodeBuf_codeword hd a.stack _ _ q l hq))

/-- The row of a leaf as the opening has it is the end of the leaf. -/
theorem rowK_eq (hd : dom a ≤ 63) (h2 : a.nLanes ≤ 64) (hlen : a.stack.length = a.nLanes * 2 ^ (a.μ - 6)) {q : Nat} (hq : q < 2 ^ dom a) :
    rowK a q = (stackWordFast a.μ a.ρ a.stack.toArray q).drop ((stackWordFast a.μ a.ρ a.stack.toArray q).length - a.nLanes) := by
  obtain ⟨r1, r2⟩ : a.nLanes ≤ rowWordsOf a.nLanes ∧ rowWordsOf a.nLanes ≤ 64 := rowWordsOf_bounds h2
  rw [leaf_word hd h2 hlen hq]
  unfold rowK
  generalize codewordAt (dom a) a.ρ (laneMsg a.stack a.nLanes (rowWordsOf a.nLanes) (2 ^ (a.μ - 6))) q = c
  refine List.ext_getElem (by simp; omega) fun i i1 i2 ↦ ?_
  simp only [List.length_map, List.length_range] at i1
  rw [List.getElem_map, List.getElem_range, List.getElem_drop, List.getElem_append_right (by simp only [List.length_append, List.length_replicate, List.length_map, List.length_range]; omega), List.getElem_map, List.getElem_range]
  congr 1
  simp
  omega

/-- The bytes of the row of an opened leaf. -/
theorem rowsB_at (h1 : 1 ≤ a.nLanes) (h2 : a.nLanes ≤ 64) {s : Nat} (hs : s < (leaves a qs).length) :
    (rowsB a qs).getD s [] = ((List.range (rowWordsOf a.nLanes)).map (codewordAt (dom a) a.ρ (laneMsg a.stack a.nLanes (rowWordsOf a.nLanes) (2 ^ (a.μ - 6))) (leaves a qs)[s])).flatMap K.toBytes := by
  obtain ⟨j, j1, -, hj, -⟩ := row_bounds h1 h2
  have hg : groupWords a qs = (List.range ((leaves a qs).length * rowWordsOf a.nLanes)).map fun i ↦ (groupWords a qs).getD i 0 := by
    refine List.ext_getElem (by rw [List.length_map, List.length_range, groupWords_length, Nat.mul_comm]) fun i i1 i2 ↦ ?_
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ i1]
  unfold rowsB
  rw [hg, ProverAsm.Commit.X64.Keep.rowsOf_range (by omega), List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hs), List.getElem_map, List.getElem_range]
  congr 1
  refine List.map_congr_left fun l hl ↦ ?_
  rw [Nat.mul_comm s, groupWords_at hs (List.mem_range.mp hl)]

/-- **The opening is the specification's**: the canonical opening of the stack's tree at the queries. -/
theorem openingOf_eq (hd : dom a ≤ 63) (h1 : 1 ≤ a.nLanes) (h2 : a.nLanes ≤ 64) (hlen : a.stack.length = a.nLanes * 2 ^ (a.μ - 6)) (hqs : ∀ q ∈ qs, q < 2 ^ dom a) :
    openingOf a qs = (stackTree a.μ a.ρ a.stack).openingBytes a.nLanes qs := by
  obtain ⟨r1, r2⟩ := rowWordsOf_bounds h2
  have hl := rowsB_length (qs := qs) h1 h2
  have hg : (leaves a qs).length = (groupsOf a qs).length * 2 ^ cutOf (dom a) := leaves_length
  have hcut : cutOf (dom a) ≤ dom a := by rcases cut_cases a with ⟨e, h⟩ | ⟨e, h⟩ <;> omega
  have hin : ∀ q ∈ leaves a qs, q < 2 ^ dom a := fun q hq ↦ by
    obtain ⟨p, hp, e⟩ := (CutTree.mem_groupPositions (treeOf a) qs q).mp hq
    have h1 := hqs p hp
    have e : p >>> cutOf (dom a) = q >>> cutOf (dom a) := e.symm
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at e
    have h2 : p / 2 ^ cutOf (dom a) < 2 ^ (dom a - cutOf (dom a)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hcut]; exact h1
    rw [e, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hcut] at h2
    exact h2
  exact (opening_eq keccakF1600 (treeOf a) (stackWordFast a.μ a.ρ a.stack.toArray) (dom a) rfl (fun j i _ hj hi ↦ buildTreeM_node keccakF1600 _ _ j i hj hi) qs hqs (rowWordsOf a.nLanes) 64 a.nLanes r2
    (rowsB a qs) (hl.trans hg) (fun k hk ↦ by rw [rowsB_at h1 h2 (hl ▸ hk), length_flatMap_toBytes]; simp)
    (fun k hk ↦ by
      have hk : k < (leaves a qs).length := hl ▸ hk
      have e : ((treeOf a).groupPositions qs).getD k 0 = (leaves a qs)[k] := List.getD_eq_getElem (leaves a qs) 0 hk
      rw [e, rowsB_at h1 h2 hk, leaf_word hd h2 hlen (hin _ (List.getElem_mem hk)), List.flatMap_append, ProverAsm.Model.Merkle.flatMap_toBytes_replicate_zero]
      congr 2
      omega) (rowK a) fun p hp ↦ rowK_eq hd h2 hlen (hqs p hp))

end

#guard_axioms openingOf_eq

end ProverAsm.Whir.Rec.OpenFirst
