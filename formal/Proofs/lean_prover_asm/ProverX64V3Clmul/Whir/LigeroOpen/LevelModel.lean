module

public import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public import ProverAsm.Whir.Rec.OpenFirst.PathModel
public import ProverAsm.Model.Merkle.Open.Cut
public import ProverAsm.Model.Merkle.Complete.Groups
import ProverAsm.Whir.Rec.OpenFirst.PathTree
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the nodes that the loop over the levels reads

- `Vw.node`: the node that the opening reads at a level. `tree_dig`, `loc_dig`: its digest is in the tree's list, or in the local tree, where the code looks for it.
- `Vw.toksAt`: the tokens and the known nodes after some levels. `opening_all`: after all levels they are the canonical opening.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Statement.Commit (cutOf cutNodes treeNode)
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.CutTree
open ProverAsm.Whir.Rec.OpenFirst
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-- The nodes of the local tree, as the opening has them. -/
def Vw.locN (v : Vw) : Nat → Nat → Option Digest256 := if v.tree.cut = 0 ∨ (v.tree.groups v.a.qs).length * 2 ^ v.tree.cut = 0 then fun _ _ ↦ none else v.loc.nodes
/-- **The node that the opening reads.** -/
def Vw.node (v : Vw) : Nat → Nat → Digest256 := v.tree.openNode (v.tree.groups v.a.qs) v.locN
/-- The rows' tokens. -/
def Vw.rowTs (v : Vw) : List (List UInt8) := v.once.map fun q ↦ (v.a.word q).flatMap LeanVM.Parameters.K.toBytes
/-- **The tokens and the known nodes after `l` levels.** -/
def Vw.acc (v : Vw) (l : Nat) : List (List UInt8) × List Nat := (List.range l).foldl (openLevel v.node) (v.rowTs, v.once)

end

public section

theorem cut_sizes (N : Nat) : (cutOf N = 0 ∧ N < 12) ∨ (cutOf N = 4 ∧ 12 ≤ N) := by unfold cutOf; split <;> omega

theorem cut_le (N : Nat) : cutOf N ≤ N := by have := cut_sizes N; omega

variable {v : Vw}

theorem Vw.acc_succ (v : Vw) (l : Nat) : v.acc (l + 1) = openLevel v.node (v.acc l) l := by
  unfold Vw.acc
  rw [List.range_succ, List.foldl_append]
  rfl

theorem known_once : Known v.a.qs 0 v.once := by
  refine ⟨dedupAdjacent_sorted (sorted_mergeSort _), fun x ↦ ?_⟩
  unfold Vw.once
  rw [mem_dedupAdjacent, List.mem_mergeSort]
  simp

theorem known_step {ks : List Nat} {l : Nat} {ts : List (List UInt8)} (h : Known v.a.qs l ks) : Known v.a.qs (l + 1) (openLevel v.node (ts, ks) l).2 := by
  refine ⟨?_, fun x ↦ ?_⟩
  · show ((dedupByKey (· >>> 1) ks).map (· >>> 1)).Pairwise _
    rw [map_dedupByKey]
    refine dedupAdjacent_sorted ?_
    have := sorted_map_div h.1
    simpa only [Nat.shiftRight_eq_div_pow, Nat.pow_one] using this
  · show x ∈ (dedupByKey (· >>> 1) ks).map (· >>> 1) ↔ _
    rw [map_dedupByKey, mem_dedupAdjacent]
    have := known_up h x
    simpa only [Nat.shiftRight_eq_div_pow, Nat.pow_one] using this

theorem known_acc : ∀ l, Known v.a.qs l (v.acc l).2
  | 0 => known_once
  | l + 1 => by rw [Vw.acc_succ]; exact known_step (known_acc l)

theorem known_le {ks : List Nat} {l : Nat} (h : Known v.a.qs l ks) : ks.length ≤ v.nq := by
  have h1 : ks.Nodup := h.1.imp fun h ↦ Nat.ne_of_lt h
  have h2 : ∀ k ∈ ks, k ∈ v.a.qs.map (· >>> l) := fun k hk ↦ List.mem_map.mpr ((h.2 k).mp hk)
  simpa using (h1.subperm h2).length_le

theorem known_some {ks : List Nat} {l : Nat} (h : Known v.a.qs l ks) (h0 : 0 < v.nq) : 0 < ks.length := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos h0
  exact List.length_pos_of_mem ((h.2 _).mpr ⟨q, hq, rfl⟩)

theorem known_mono {ks : List Nat} {l : Nat} (h : Known v.a.qs l ks) : ∀ i j, i < j → j < ks.length → ks.getD i 0 < ks.getD j 0 := fun i j hij hj ↦ by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.mp h.1 i j (by omega) hj hij

section
variable [Kraken.Labels] {x : Fx}

/-- **The counts of the trees.** -/
theorem Tr.counts (h : Tr x v) (h0 : 0 < v.nq) : 0 < v.gs.length ∧ v.gs.length ≤ v.nq ∧ v.ps.length = v.gs.length * 2 ^ cutOf v.a.N ∧
    (cutNodes v.a.N (cutOf v.a.N) v.a.word).length = 2 ^ (v.a.N + 1 - cutOf v.a.N) - 1 ∧ 2 ^ v.a.N ≤ 2 ^ 56 := by
  refine ⟨?_, ?_, ?_, cut_len (cut_le _) _, Nat.pow_le_pow_right (by decide) h.dim.2⟩
  · obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos h0
    exact List.length_pos_of_mem ((CutTree.mem_groups v.tree v.a.qs _).mpr ⟨q, hq, rfl⟩)
  · have h1 : v.gs.Nodup := (CutTree.groups_sorted v.tree v.a.qs).imp fun h ↦ Nat.ne_of_lt h
    have h2 : ∀ g ∈ v.gs, g ∈ v.a.qs.map (· >>> cutOf v.a.N) := fun g hg ↦ List.mem_map.mpr ((CutTree.mem_groups v.tree v.a.qs g).mp hg)
    simpa using (h1.subperm h2).length_le
  · rw [h.ps]
    exact CutTree.length_groupPositions v.tree v.a.qs

/-- **A node from the cut up** is in the tree's list. -/
theorem tree_dig (h : Tr x v) {l q : Nat} (hl : l < v.a.N) (hc : cutOf v.a.N ≤ l) (hq : q ∈ v.a.qs) :
    2 * 2 ^ v.a.N / 2 ^ cutOf v.a.N - 2 * 2 ^ v.a.N / 2 ^ l + (q >>> l ^^^ 1) < (cutNodes v.a.N (cutOf v.a.N) v.a.word).length ∧
      BytesAt x.m0.dmem (v.a.b.nodes + BitVec.ofNat 64 (32 * (2 * 2 ^ v.a.N / 2 ^ cutOf v.a.N - 2 * 2 ^ v.a.N / 2 ^ l + (q >>> l ^^^ 1)))) (digestBytes (v.node l (q >>> l ^^^ 1))) := by
  obtain ⟨h1, h2⟩ := cut_node hc (Nat.le_of_lt hl) v.a.word (sib_lt hl (h.rows q hq))
  refine ⟨h1, ?_⟩
  have e : v.node l (q >>> l ^^^ 1) = treeNode v.a.N v.a.word l (q >>> l ^^^ 1) := by
    unfold Vw.node CutTree.openNode
    exact ite_eq_left hc
  rw [e]
  exact digest_at h.digests.2 h2

/-- **A node below the cut** is in the local tree, in the group that the search finds. -/
theorem loc_dig (h : Tr x v) {l q : Nat} (hl : l < cutOf v.a.N) (hq : q ∈ v.a.qs) :
    ∃ j, j < v.gs.length ∧ v.gs.getD j 0 = (q >>> l ^^^ 1) / 2 ^ (cutOf v.a.N - l) ∧ ∀ (lp : BitVec 64) (d : DataMem), (v.locO lp v.lc).P d →
      j * 2 ^ (cutOf v.a.N - l) + (2 * v.ps.length - 2 * v.ps.length / 2 ^ l + (q >>> l ^^^ 1) % 2 ^ (cutOf v.a.N - l)) < v.lc ∧
      BytesAt d (lp + BitVec.ofNat 64 (32 * (j * 2 ^ (cutOf v.a.N - l) + (2 * v.ps.length - 2 * v.ps.length / 2 ^ l + (q >>> l ^^^ 1) % 2 ^ (cutOf v.a.N - l))))) (digestBytes (v.node l (q >>> l ^^^ 1))) := by
  have h0 : 0 < v.nq := List.length_pos_of_mem hq
  have hf := openNode_found v.tree v.a.qs (show l < v.tree.cut from hl) hq
  rw [← xor_one_eq_sibling] at hf
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨j1, j2, -⟩ := List.idxOf?_eq_some_iff.mp hj
  have j1 : j < v.gs.length := j1
  have hn := (h.counts h0).2.2.1
  generalize hy : q >>> l ^^^ 1 = y at hj j2 ⊢
  generalize hw : 2 ^ (cutOf v.a.N - l) = w
  have hw0 : 0 < w := hw ▸ Nat.two_pow_pos _
  have hwl : 2 ^ cutOf v.a.N = w * 2 ^ l := by rw [← hw, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hl)]
  have hdiv : v.ps.length / 2 ^ l = v.gs.length * w := by rw [hn, hwl, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hm : y % w < w := Nat.mod_lt _ hw0
  have hi : j * w + y % w < v.ps.length / 2 ^ l := by
    rw [hdiv]
    have : (j + 1) * w ≤ v.gs.length * w := Nat.mul_le_mul_right _ j1
    rw [Nat.succ_mul] at this
    omega
  have hst : flatStart v.ps.length l = 2 * v.ps.length - 2 * v.ps.length / 2 ^ l := by unfold flatStart; rw [Nat.shiftRight_eq_div_pow]
  have hjx : j * w + (flatStart v.ps.length l + y % w) = flatStart v.ps.length l + (j * w + y % w) := by omega
  rw [← hst]
  refine ⟨j, j1, ?_, fun lp d hL ↦ ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j1]
    exact hw ▸ j2
  · obtain ⟨hlt, n, hv, hb⟩ := hL l hl _ hi
    refine ⟨by omega, hjx ▸ ?_⟩
    have e : v.node l y = n := by
      unfold Vw.node CutTree.openNode
      rw [ite_eq_right (show ¬ v.tree.cut ≤ l from Nat.not_le_of_lt hl)]
      simp only [hj]
      have hw' : 2 ^ (v.tree.cut - l) = w := hw
      rw [hw']
      unfold Vw.locN
      have hg : 0 < (v.tree.groups v.a.qs).length := (h.counts h0).1
      have hn0 : ¬ (v.tree.cut = 0 ∨ (v.tree.groups v.a.qs).length * 2 ^ v.tree.cut = 0) :=
        not_or.mpr ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hl), Nat.mul_ne_zero (Nat.ne_of_gt hg) (Nat.ne_of_gt (Nat.two_pow_pos _))⟩
      rw [ite_eq_right hn0, hv]
      rfl
    rw [e]
    exact hb

/-- The digest of a node is at `bp`, place `i`: in the tree, or in the local tree's block. -/
@[expose] def Src (x : Fx) (v : Vw) (lp bp : BitVec 64) (i : Nat) (dg : Digest256) : Prop :=
  (bp = v.a.b.nodes ∧ i < (cutNodes v.a.N (cutOf v.a.N) v.a.word).length ∧ BytesAt x.m0.dmem (bp + BitVec.ofNat 64 (32 * i)) (digestBytes dg)) ∨
    (bp = lp ∧ 0 < cutOf v.a.N ∧ ∀ d : DataMem, (v.locO lp v.lc).P d → i < v.lc ∧ BytesAt d (bp + BitVec.ofNat 64 (32 * i)) (digestBytes dg))

omit [Kraken.Labels] in
theorem once_len : v.once.length ≤ v.nq := known_le known_once

omit [Kraken.Labels] in
theorem flat_le {α : Type} {n : Nat} : ∀ {l : List (List α)}, (∀ t ∈ l, t.length ≤ n) → l.flatten.length ≤ n * l.length
  | [], _ => by simp
  | t :: l, h => by
    have h1 := h t List.mem_cons_self
    have h2 := flat_le fun u hu ↦ h u (List.mem_cons_of_mem _ hu)
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

omit [Kraken.Labels] in
/-- **The tokens after `l` levels**: none is empty; how many they are, and how many bytes. -/
theorem acc_len (hq : ∀ q ∈ v.a.qs, q < 2 ^ v.a.N) (hw : ∀ q < 2 ^ v.a.N, (v.a.word q).length = 48) :
    ∀ l, (∀ t ∈ (v.acc l).1, 0 < t.length) ∧ v.once.length ≤ (v.acc l).1.length ∧ (v.acc l).1.length ≤ v.nq * (l + 1) ∧ (v.acc l).1.flatten.length ≤ v.nq * (384 + 32 * l)
  | 0 => by
    have h : ∀ t ∈ v.rowTs, t.length = 384 := fun t ht ↦ by
      obtain ⟨q, hq', rfl⟩ := List.mem_map.mp ht
      obtain ⟨p, hp, e⟩ := (known_once.2 q).mp hq'
      have e : p = q := e
      rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hw q (e ▸ hq p hp)]
    have hl : v.rowTs.length = v.once.length := List.length_map ..
    have h1 := once_len (v := v)
    refine ⟨fun t ht ↦ by rw [h t ht]; decide, Nat.le_of_eq hl.symm, by show v.rowTs.length ≤ _; omega, ?_⟩
    have := flat_le fun t ht ↦ Nat.le_of_eq (h t ht)
    rw [hl] at this
    show v.rowTs.flatten.length ≤ _
    omega
  | l + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := acc_len hq hw l
    rw [Vw.acc_succ]
    generalize hT : (((v.acc l).2.filter fun i ↦ i ^^^ 1 ∉ (v.acc l).2).map fun i ↦ KeccakHash.digestBytes (v.node l (i ^^^ 1))) = T
    have hd : ∀ t ∈ T, t.length = 32 := fun t ht ↦ by
      rw [← hT] at ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
      exact ProverAsm.Commit.X64.Finish.length_digestBytes _
    have hn : T.length ≤ v.nq := by
      rw [← hT, List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (known_le (known_acc l))
    have hf := flat_le fun t ht ↦ Nat.le_of_eq (hd t ht)
    have e : (openLevel v.node (v.acc l) l).1 = (v.acc l).1 ++ T := by rw [← hT]; rfl
    rw [e, List.flatten_append, List.length_append, List.length_append]
    refine ⟨fun t ht ↦ (List.mem_append.mp ht).elim (h1 t) fun ht ↦ by rw [hd t ht]; decide, by omega, by rw [Nat.mul_succ]; omega, ?_⟩
    rw [show 384 + 32 * (l + 1) = 384 + 32 * l + 32 by omega, Nat.mul_add v.nq _ 32]
    omega

/-- **All levels' tokens are the canonical opening.** -/
theorem opening_all (h : Tr x v) : (v.acc v.a.N).1.reverse.flatten =
    (Id.run (buildTreeM (m := Id) keccakF1600 v.a.N v.a.word)).openingBytes ProverX64V3Clmul.Whir.Open.rowWords v.a.qs := by
  have hc := cut_le v.a.N
  have hin : ∀ q ∈ v.ps, q < 2 ^ v.a.N := fun q hq ↦ by
    rw [h.ps] at hq
    obtain ⟨p, hp, e⟩ := (CutTree.mem_groupPositions v.tree v.a.qs q).mp hq
    have h1 := h.rows p hp
    have e : p >>> cutOf v.a.N = q >>> cutOf v.a.N := e.symm
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at e
    have h2 : p / 2 ^ cutOf v.a.N < 2 ^ (v.a.N - cutOf v.a.N) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hc]; exact h1
    rw [e, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hc] at h2
    exact h2
  have hln : v.rowsB.length = v.ps.length := List.length_map ..
  have hget : ∀ i (hi : i < v.rowsB.length), v.rowsB.getD i [] = (v.a.word (v.ps.getD i 0)).flatMap K.toBytes := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_map _
  have H := opening_eq keccakF1600 v.tree v.a.word v.a.N rfl (fun j i _ h2 h3 ↦ buildTreeM_node keccakF1600 v.a.N v.a.word j i h2 h3) v.a.qs h.rows 48 48 48 (Nat.le_refl _) v.rowsB
    (by rw [hln, h.ps]; exact CutTree.length_groupPositions v.tree v.a.qs)
    (fun i hi ↦ by
      rw [hget i hi, ProverAsm.Contract.Commit.length_flatMap_toBytes, h.len]
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hin _ (List.getElem_mem _))
    (fun i hi ↦ by rw [hget i hi, ← h.ps]; rfl)
    v.a.word (fun p hp ↦ by rw [h.len p (h.rows p hp), Nat.sub_self, List.drop_zero])
  rw [← H]
  have hlg : Nat.log2 (2 ^ v.a.N) = v.a.N := Nat.log2_two_pow
  show _ = (openTokens (2 ^ v.a.N) v.a.qs v.node v.a.word).reverse.flatten
  unfold openTokens
  rw [hlg]
  rfl

end

end

end ProverX64V3Clmul.Whir.LigeroOpen
