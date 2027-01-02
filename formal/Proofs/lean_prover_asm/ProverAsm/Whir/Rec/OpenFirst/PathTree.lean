module

public import ProverAsm.Whir.Rec.OpenFirst.PathLevel
public import ProverAsm.Whir.Rec.OpenFirst.RowList
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Whir.Rec.OpenFirst.LocalClimb
import ProverAsm.Heavy

/-!
# The openings of level 0: the nodes that the opening reads are in memory

- `cut_node`: a node of the tree in the list of the nodes that it keeps. `digest_at`: one of a list of digests.
- `nodeOf`: the node that the model's opening reads. `tree_digest`, `local_digest`: its bytes, from the cut up and below it.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime hiding digestBytes
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Merkle
open LeanVM.Protocol.KeccakHash (digestBytes)

@[expose] public section

/-- The nodes of the local tree, as the opening has them. -/
def localNodesOf (a : RecArgs) (qs : List Nat) : Nat → Nat → Option Digest256 :=
  if cutOf (dom a) = 0 ∨ (groupsOf a qs).length * 2 ^ cutOf (dom a) = 0 then fun _ _ ↦ none else (localOf a qs).nodes

/-- The node that the opening reads. -/
def nodeOf (a : RecArgs) (qs : List Nat) : Nat → Nat → Digest256 := (treeOf a).openNode (groupsOf a qs) (localNodesOf a qs)

end

public section

theorem flat_at {α : Type} (g : Nat → List α) : ∀ (N d : Nat), d < N → ∀ i, i < (g d).length → ((List.range N).flatMap g)[((List.range d).flatMap g).length + i]? = (g d)[i]?
  | 0, _, hd, _, _ => absurd hd (Nat.not_lt_zero _)
  | N + 1, d, hd, i, hi => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases e : d = N
    · subst e
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    · have ih := flat_at g N d (by omega) i hi
      rw [List.getElem?_append_left, ih]
      refine Nat.lt_of_not_le fun hc ↦ ?_
      rw [List.getElem?_eq_none hc, List.getElem?_eq_getElem hi] at ih
      exact absurd ih (by simp)

/-- The number of the nodes of the first `m` levels of a tree of `2 ^ H` leaves. -/
theorem levels_len {α : Type} (f : Nat → Nat → α) (H : Nat) : ∀ m, m ≤ H + 1 → ((List.range m).flatMap fun l ↦ (List.range (2 ^ (H - l))).map (f l)).length = 2 ^ (H + 1) - 2 ^ (H + 1 - m)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.length_append, levels_len f H m (by omega), List.flatMap_singleton, List.length_map, List.length_range]
    have h1 : 2 ^ (H + 1 - m) = 2 * 2 ^ (H - m) := by rw [← Nat.pow_succ']; congr 1; omega
    have h2 : 2 ^ (H + 1 - m) ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show H + 1 - (m + 1) = H - m by omega]
    omega

theorem pow_div {h l : Nat} (hl : l ≤ h + 1) : 2 * 2 ^ h / 2 ^ l = 2 ^ (h + 1 - l) := by rw [← Nat.pow_succ', Nat.pow_div hl (by decide)]

theorem cut_len {h c : Nat} (hc : c ≤ h) (w : Word) : (cutNodes h c w).length = 2 ^ (h + 1 - c) - 1 := by
  have := levels_len (fun l i ↦ treeNode h w (c + l) i) (h - c) (h + 1 - c) (by omega)
  rw [show h - c + 1 = h + 1 - c by omega, Nat.sub_self, Nat.pow_zero] at this
  unfold cutNodes
  rw [← this]
  refine congrArg _ (List.flatMap_congr fun l hl ↦ ?_)
  rw [show h - (c + l) = h - c - l by omega]

/-- **Node `i` of level `l` in the list of the tree's nodes.** -/
theorem cut_node {h c l i : Nat} (hc : c ≤ l) (hl : l ≤ h) (w : Word) (hi : i < 2 ^ (h - l)) :
    2 * 2 ^ h / 2 ^ c - 2 * 2 ^ h / 2 ^ l + i < (cutNodes h c w).length ∧ (cutNodes h c w)[2 * 2 ^ h / 2 ^ c - 2 * 2 ^ h / 2 ^ l + i]? = some (treeNode h w l i) := by
  have hlen := levels_len (fun l i ↦ treeNode h w (c + l) i) (h - c) (l - c) (by omega)
  have e : ((List.range (l - c)).flatMap fun t ↦ (List.range (2 ^ (h - (c + t)))).map fun i ↦ treeNode h w (c + t) i).length = 2 * 2 ^ h / 2 ^ c - 2 * 2 ^ h / 2 ^ l := by
    rw [pow_div (by omega), pow_div (by omega), show h + 1 - c = h - c + 1 by omega, show h + 1 - l = h - c + 1 - (l - c) by omega, ← hlen]
    refine congrArg _ (List.flatMap_congr fun t ht ↦ ?_)
    rw [show h - (c + t) = h - c - t by omega]
  have hn := flat_at (fun t ↦ (List.range (2 ^ (h - (c + t)))).map fun i ↦ treeNode h w (c + t) i) (h + 1 - c) (l - c) (by omega) i (by
    show i < ((List.range (2 ^ (h - (c + (l - c))))).map _).length
    rw [List.length_map, List.length_range, Nat.add_sub_cancel' hc]
    exact hi)
  rw [e] at hn
  have hv : ((List.range (2 ^ (h - (c + (l - c))))).map fun i ↦ treeNode h w (c + (l - c)) i)[i]? = some (treeNode h w l i) := by
    rw [Nat.add_sub_cancel' hc, List.getElem?_map, List.getElem?_range hi]
    rfl
  have hn : (cutNodes h c w)[2 * 2 ^ h / 2 ^ c - 2 * 2 ^ h / 2 ^ l + i]? = some (treeNode h w l i) := hn.trans hv
  exact ⟨(List.getElem?_eq_some_iff.mp hn).choose, hn⟩

/-- **One of a list of digests.** -/
theorem digest_at {d : DataMem} : ∀ {xs : List Digest256} {p : BitVec 64} {i : Nat} {v : Digest256}, BytesAt d p (xs.flatMap digestBytes) → xs[i]? = some v → BytesAt d (p + BitVec.ofNat 64 (32 * i)) (digestBytes v)
  | [], _, _, _, _, hv => by simp at hv
  | x :: xs, p, 0, v, h, hv => fun j hj ↦ by
    obtain rfl : x = v := by simpa using hv
    have := h j (by rw [List.flatMap_cons, List.length_append]; omega)
    rw [show p + BitVec.ofNat 64 (32 * 0) = p from BitVec.add_zero p, this]
    simp only [List.flatMap_cons]
    rw [List.getElem_append_left hj]
  | x :: xs, p, i + 1, v, h, hv => by
    have h1 : BytesAt d (p + BitVec.ofNat 64 32) (xs.flatMap digestBytes) := fun j hj ↦ by
      have hx := ProverAsm.Commit.X64.Finish.length_digestBytes x
      have := h (32 + j) (by rw [List.flatMap_cons, List.length_append]; omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
      simp only [List.flatMap_cons]
      rw [List.getElem_append_right (by omega)]
      simp only [hx, Nat.add_sub_cancel_left]
    have := digest_at h1 (i := i) (v := v) (by simpa using hv)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + 32 * i = 32 * (i + 1) by omega] at this

variable {a : RecArgs} {qs : List Nat}

theorem sib_lt {h l p : Nat} (hl : l < h) (hp : p < 2 ^ h) : p >>> l ^^^ 1 < 2 ^ (h - l) := by
  rw [xor_one_eq_sibling]
  refine sibling_lt (by omega) ?_
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hl)]
  exact hp

/-- **A node from the cut up** is in the tree's list. -/
theorem tree_digest {d : DataMem} {np : BitVec 64} (h : BytesAt d np ((cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).flatMap digestBytes)) {l p : Nat} (hl : l < dom a) (hc : cutOf (dom a) ≤ l) (hp : p < 2 ^ dom a) :
    2 * 2 ^ dom a / 2 ^ cutOf (dom a) - 2 * 2 ^ dom a / 2 ^ l + (p >>> l ^^^ 1) < (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length ∧
      BytesAt d (np + BitVec.ofNat 64 (32 * (2 * 2 ^ dom a / 2 ^ cutOf (dom a) - 2 * 2 ^ dom a / 2 ^ l + (p >>> l ^^^ 1)))) (digestBytes (nodeOf a qs l (p >>> l ^^^ 1))) := by
  obtain ⟨h1, h2⟩ := cut_node hc (Nat.le_of_lt hl) (committedWord a.μ a.ρ a.stack) (sib_lt hl hp)
  refine ⟨h1, ?_⟩
  have e : nodeOf a qs l (p >>> l ^^^ 1) = treeNode (dom a) (committedWord a.μ a.ρ a.stack) l (p >>> l ^^^ 1) := by
    unfold nodeOf CutTree.openNode
    exact ite_eq_left hc
  rw [e]
  exact digest_at h h2

/-- **A node below the cut** is in the local tree, in the group that the search finds. -/
theorem local_digest {d : DataMem} {lp : BitVec 64} (h : LocalAt a qs lp d) {l p : Nat} (hl : l < cutOf (dom a)) (hp : p ∈ qs) :
    ∃ j, j < (groupsOf a qs).length ∧ (groupsOf a qs).getD j 0 = (p >>> l ^^^ 1) / 2 ^ (cutOf (dom a) - l) ∧
      j * 2 ^ (cutOf (dom a) - l) + (2 * (leaves a qs).length - 2 * (leaves a qs).length / 2 ^ l + (p >>> l ^^^ 1) % 2 ^ (cutOf (dom a) - l)) < flatStart (leaves a qs).length (cutOf (dom a)) ∧
      BytesAt d (lp + BitVec.ofNat 64 (32 * (j * 2 ^ (cutOf (dom a) - l) + (2 * (leaves a qs).length - 2 * (leaves a qs).length / 2 ^ l + (p >>> l ^^^ 1) % 2 ^ (cutOf (dom a) - l))))) (digestBytes (nodeOf a qs l (p >>> l ^^^ 1))) := by
  have hc4 : cutOf (dom a) = 4 := ((cut_cases a).resolve_left fun h ↦ by omega).1
  have hf := openNode_found (treeOf a) qs (show l < (treeOf a).cut from hl) hp
  rw [← xor_one_eq_sibling] at hf
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨j1, j2, -⟩ := List.idxOf?_eq_some_iff.mp hj
  have j1 : j < (groupsOf a qs).length := j1
  have hn := leaves_length (a := a) (qs := qs)
  generalize hy : p >>> l ^^^ 1 = y at hj j2 ⊢
  generalize hw : 2 ^ (cutOf (dom a) - l) = w
  have hw0 : 0 < w := hw ▸ Nat.two_pow_pos _
  have hwl : 2 ^ cutOf (dom a) = w * 2 ^ l := by rw [← hw, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hl)]
  have hdiv : (leaves a qs).length / 2 ^ l = (groupsOf a qs).length * w := by rw [hn, hwl, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hm : y % w < w := Nat.mod_lt _ hw0
  have hi : j * w + y % w < (leaves a qs).length / 2 ^ l := by
    rw [hdiv]
    have : (j + 1) * w ≤ (groupsOf a qs).length * w := Nat.mul_le_mul_right _ j1
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨v, hv, hb⟩ := h l hl _ hi
  have hst : flatStart (leaves a qs).length l = 2 * (leaves a qs).length - 2 * (leaves a qs).length / 2 ^ l := by unfold flatStart; rw [Nat.shiftRight_eq_div_pow]
  have hbf := climb_before (n := (leaves a qs).length) (g := (groupsOf a qs).length) (l := l) (t := 3) (by rw [hn, hc4]; omega) (by omega) (by decide)
  rw [show 3 + 1 = cutOf (dom a) from hc4.symm] at hbf
  have hjx : j * w + (flatStart (leaves a qs).length l + y % w) = flatStart (leaves a qs).length l + (j * w + y % w) := by omega
  rw [← hst]
  refine ⟨j, j1, ?_, by omega, hjx ▸ ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j1]
    exact hw ▸ j2
  · have e : nodeOf a qs l y = v := by
      unfold nodeOf CutTree.openNode
      rw [ite_eq_right (show ¬ (treeOf a).cut ≤ l from Nat.not_le_of_lt hl)]
      have hj : (groupsOf a qs).idxOf? (y / 2 ^ ((treeOf a).cut - l)) = some j := hj
      simp only [hj]
      have hw' : 2 ^ ((treeOf a).cut - l) = w := hw
      rw [hw']
      unfold localNodesOf
      rw [ite_eq_right (not_or.mpr ⟨by omega, Nat.mul_ne_zero (by omega) (Nat.ne_of_gt (Nat.two_pow_pos _))⟩), hv]
      rfl
    rw [e]
    exact hb

end

end ProverAsm.Whir.Rec.OpenFirst
