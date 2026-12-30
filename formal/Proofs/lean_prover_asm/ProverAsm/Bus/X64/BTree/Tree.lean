module

public import ProverAsm.Bus.X64.BTree.Model

/-!
# A `BTreeMap`'s front: its path

A walk over the tree by its links needs the model's recursive definitions as the path from the
front's leaf up to the root (`path`, leaf first): each node's address, the edge the path takes from
it (at the leaf, the front's index), its key count and its bytes. In memory each node's `parent` and
`parent_idx` are the next one's address and edge (`Chain`).

- `path_split`: with an entry left, the path is the nodes the front climbs out of (none with an
  entry after the edge), then the entry's node: `kvAt` and `climbed` read off it; the next leaf
  edge is after the entry in a leaf, or the first of the subtree right of it.
- `path_bad`: with none left, no node has one: `pathBlocks` is the whole path.
- `frontAt_succ`, `rest_perm`: after the step, the live shape holds at `k + 1` and its blocks are
  the climbed nodes' fewer.
- `frontAt_zero`: at `0` the live shape is the whole shape; `descend`: a step down the first edge.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.BTree

open NativeRustcX64 ProverAsm.Statement.Commit
open BNode
open ProverAsm.Bus.X64.LayoutOf.DyingNext (pick pick_zero pick_lt pick_le pick_succ_in pick_succ_next lt_total_iff)

variable {T : Type} [SizeOf T] [BNode T] {G : NodeGeom}

/-! ## Counts and sizes -/

/-- A leaf's count is its keys'. -/
theorem count_leaf {t : T} (he : edges t = []) : count t = len t := by
  rw [count_eq, he]; simp

theorem size_leaf {t : T} (he : edges t = []) : size G t = G.leafSize := by
  simp [size, he]

theorem size_internal {t : T} (he : edges t ≠ []) : size G t = G.internalSize := by
  simp [size, he]

/-- A node's own block is at least a leaf's bytes. -/
theorem size_ge (t : T) : G.leafSize ≤ size G t := by
  have := G.leaf_le
  unfold size; split <;> omega

theorem getD_count {t : T} {i : Nat} (hi : i < (edges t).length) :
    ((edges t).map count).getD i 0 = count (edges t)[i] := by
  simp [hi]

/-! ## The path -/

/-- A node on the front's path: its address, the edge the path takes from it (at the leaf, the
front's index), its key count and its bytes. -/
structure Step where
  addr : BitVec 64
  idx : Nat
  len : Nat
  size : Nat

/-- The node's block. -/
def Step.blk (s : Step) : BitVec 64 × Nat := (s.addr, s.size)

/-- **The front's path** after `k` of the subtree's entries, leaf first. -/
def path (G : NodeGeom) (t : T) (k : Nat) : List Step :=
  let p := pick ((edges t).map count) k
  if hp : p.1 < (edges t).length then
    path G (edges t)[p.1] p.2 ++ [⟨addr t, p.1, len t, size G t⟩]
  else [⟨addr t, k, len t, size G t⟩]
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- **The path in memory** below the parent `par`: each node's links, its parent the next node
(at the edge the path takes from it); the edge at most the key count; every node above the first
an internal node. -/
def Chain (G : NodeGeom) (d : DataMem) (par : Option (BitVec 64 × Nat)) : List Step → Prop
  | [] => True
  | [s] => HeadAt G d par s.addr s.len ∧ s.idx ≤ s.len
  | s :: s' :: t => HeadAt G d (some (s'.addr, s'.idx)) s.addr s.len ∧ s.idx ≤ s.len ∧
      s'.size = G.internalSize ∧ Chain G d par (s' :: t)

theorem chain_append {d : DataMem} {par : Option (BitVec 64 × Nat)} {s : Step}
    (hs : HeadAt G d par s.addr s.len) (hi : s.idx ≤ s.len) (hz : s.size = G.internalSize) :
    ∀ {L : List Step}, L ≠ [] → Chain G d (some (s.addr, s.idx)) L → Chain G d par (L ++ [s])
  | [], h, _ => absurd rfl h
  | [x], _, hL => ⟨hL.1, hL.2, hz, hs, hi⟩
  | x :: y :: t, _, hL =>
    ⟨hL.1, hL.2.1, hL.2.2.1, chain_append hs hi hz (L := y :: t) (by simp) hL.2.2.2⟩

theorem path_unfold (t : T) (k : Nat) :
    path G t k =
      if hp : (pick ((edges t).map count) k).1 < (edges t).length then
        path G (edges t)[(pick ((edges t).map count) k).1] (pick ((edges t).map count) k).2 ++
          [⟨addr t, (pick ((edges t).map count) k).1, len t, size G t⟩]
      else [⟨addr t, k, len t, size G t⟩] := by
  rw [path]

variable {d : DataMem}

theorem pathBlocks_eq (t : T) (k : Nat) : pathBlocks G t k = (path G t k).map Step.blk := by
  rw [pathBlocks_unfold, path_unfold]
  split
  · rw [pathBlocks_eq (edges t)[_] _]
    simp [Step.blk]
  · simp [Step.blk]
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- A node's facts from its live shape: a leaf at height `0`, an internal node above. -/
theorem frontAt_leaf {h k : Nat} {par : Option (BitVec 64 × Nat)} {t : T}
    (hF : FrontAt G d h par t k) : edges t = [] ↔ h = 0 := by
  rw [frontAt_unfold] at hF
  constructor
  · intro he
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · exact h0
    · have := (hF.2.2 h0).1
      rw [he] at this
      simp at this
  · intro h0
    exact (hF.2.1 h0).1

/-- **The path in memory**: its links (`Chain`), `h + 1` nodes, the leaf the front edge's, the
root last. -/
theorem path_chain (t : T) (h k : Nat) (par : Option (BitVec 64 × Nat))
    (hF : FrontAt G d h par t k) :
    Chain G d par (path G t k) ∧ (path G t k).length = h + 1 ∧
      (path G t k).head?.map (fun s ↦ (s.addr, s.idx, s.size)) =
        some ((frontEdge t k).1, (frontEdge t k).2, G.leafSize) ∧
      (path G t k).getLast?.map Step.addr = some (addr t) := by
  have hl := frontAt_leaf hF
  rw [frontAt_unfold] at hF
  rw [path_unfold, frontEdge_unfold]
  by_cases he : edges t = []
  · have h0 := hl.mp he
    obtain ⟨-, hk⟩ := hF.2.1 h0
    have hp : ¬(pick ((edges t).map count) k).1 < (edges t).length := by simp [he]
    simp only [hp, ↓reduceDIte]
    exact ⟨⟨hF.1, hk⟩, by simp [h0], by simp [size_leaf he], rfl⟩
  · have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => he (hl.mpr h0)
    obtain ⟨hlen, hj⟩ := hF.2.2 hh
    have hp := pick_lt (cs := (edges t).map count) (by simpa using he) k
    rw [List.length_map] at hp
    obtain ⟨-, hc, -⟩ := hj _ hp
    obtain ⟨ih1, ih2, ih3, ih4⟩ := path_chain _ _ _ _ (hc rfl)
    simp only [hp, ↓reduceDIte]
    have hne : path G (edges t)[(pick ((edges t).map count) k).1]
        (pick ((edges t).map count) k).2 ≠ [] := by
      intro h0; rw [h0] at ih2; simp at ih2
    have hi : (pick ((edges t).map count) k).1 ≤ len t := by omega
    refine ⟨chain_append (s := ⟨addr t, (pick ((edges t).map count) k).1, len t, size G t⟩)
      hF.1 hi (size_internal he) hne ih1, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil hne
      rw [hxl] at ih3 ⊢
      simpa using ih3
    · simp
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- At `0` the live shape is the whole shape. -/
theorem frontAt_zero (t : T) (h : Nat) (par : Option (BitVec 64 × Nat)) :
    FrontAt G d h par t 0 ↔ ShapeAt G d h par t := by
  rw [frontAt_unfold, shapeAt_unfold, pick_zero]
  simp only [Nat.zero_le, and_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun hh => ⟨(h3 hh).1, fun j hj => ⟨((h3 hh).2 j hj).1, ?_⟩⟩⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact (frontAt_zero _ _ _).mp (((h3 hh).2 0 hj).2.1 rfl)
    · exact ((h3 hh).2 j hj).2.2 hj0
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun hh => ⟨(h3 hh).1, fun j hj => ⟨((h3 hh).2 j hj).1, fun hj0 => ?_,
      fun _ => ((h3 hh).2 j hj).2⟩⟩⟩
    subst hj0
    exact (frontAt_zero _ _ _).mpr ((h3 hh).2 0 hj).2
termination_by sizeOf t
decreasing_by all_goals exact sizeOf_lt _ _ (List.getElem_mem _)

/-- At `0` every node is live. -/
theorem restBlocks_zero (t : T) : restBlocks G t 0 = nodeBlocks G t := by
  rw [restBlocks_unfold, nodeBlocks_unfold, pick_zero]
  by_cases he : edges t = []
  · simp [he]
  · have h0 : 0 < (edges t).length := List.length_pos_iff.mpr he
    simp only [h0, ↓reduceDIte]
    rw [restBlocks_zero (edges t)[0]]
    obtain ⟨e, es, hes⟩ := List.exists_cons_of_ne_nil he
    simp [hes]
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- **No entry left**: no node of the path has an entry after its edge. -/
theorem path_bad (t : T) (h k : Nat) (par : Option (BitVec 64 × Nat))
    (hF : FrontAt G d h par t k) (hk : count t ≤ k) : ∀ x ∈ path G t k, x.len ≤ x.idx := by
  have hl := frontAt_leaf hF
  rw [frontAt_unfold] at hF
  rw [path_unfold]
  by_cases he : edges t = []
  · rw [count_leaf he] at hk
    have hp : ¬(pick ((edges t).map count) k).1 < (edges t).length := by simp [he]
    simp only [hp, ↓reduceDIte, List.mem_singleton]
    rintro x rfl
    simpa using hk
  · have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => he (hl.mpr h0)
    obtain ⟨hlen, hj⟩ := hF.2.2 hh
    have hne : (edges t).map count ≠ [] := by simpa using he
    have hp := pick_lt hne k
    rw [List.length_map] at hp
    rw [count_eq] at hk
    have ht := mt (lt_total_iff hne k).mpr (by rw [List.length_map]; omega)
    simp only [List.length_map, not_or, Nat.not_lt] at ht
    rw [getD_count hp] at ht
    simp only [hp, ↓reduceDIte, List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    · exact path_bad _ _ _ _ ((hj _ hp).2.1 rfl) ht.1 x hx
    · show len t ≤ (pick ((edges t).map count) k).1
      omega
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- **An entry left: the path's split.** The nodes the front climbs out of (`pre`, none with an
entry after its edge), then the entry's node `s`: the entry's handle, the nodes climbed and the
next leaf edge: after the entry in a leaf, otherwise the first of the subtree `c` at the edge after
it, whose nodes are live after the step. -/
theorem path_split (t : T) (h k : Nat) (par : Option (BitVec 64 × Nat))
    (hF : FrontAt G d h par t k) (hk : k < count t) :
    ∃ pre s post, path G t k = pre ++ s :: post ∧ (∀ x ∈ pre, x.len ≤ x.idx) ∧ s.idx < s.len ∧
      kvAt t h k = (s.addr, pre.length, s.idx) ∧ climbed G t k = pre.map Step.blk ∧
      (pre = [] → frontEdge t (k + 1) = (s.addr, s.idx + 1)) ∧
      (pre ≠ [] → ∃ c : T,
        UsizeAt d (off s.addr (G.edges + 8 * (s.idx + 1))) (addr c).toNat ∧
        ShapeAt G d (pre.length - 1) (some (s.addr, s.idx + 1)) c ∧
        frontEdge t (k + 1) = frontEdge c 0 ∧ ∀ b ∈ nodeBlocks G c, b ∈ restBlocks G t (k + 1)) := by
  have hl := frontAt_leaf hF
  rw [frontAt_unfold] at hF
  by_cases he : edges t = []
  · have h0 := hl.mp he
    rw [count_leaf he] at hk
    have hp : ∀ k', ¬(pick ((edges t).map count) k').1 < (edges t).length := by simp [he]
    refine ⟨[], ⟨addr t, k, len t, size G t⟩, [], ?_, by simp, hk, ?_, ?_, fun _ => ?_,
      fun h => absurd rfl h⟩
    · rw [path_unfold]; simp [hp]
    · rw [kvAt_unfold]; simp [hp, h0]
    · rw [climbed_unfold]; simp [hp]
    · rw [frontEdge_unfold]; simp [hp]
  · have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => he (hl.mpr h0)
    obtain ⟨hlen, hj⟩ := hF.2.2 hh
    have hne : (edges t).map count ≠ [] := by simpa using he
    have ht0 := (lt_total_iff hne k).mp (by
      rw [count_eq] at hk
      rw [List.length_map]; omega)
    have hp0 := pick_lt hne k
    rcases hpk : pick ((edges t).map count) k with ⟨i, r⟩
    have hp : i < (edges t).length := by simpa only [hpk, List.length_map] using hp0
    have ht : r < count (edges t)[i] ∨ i + 1 < (edges t).length := by
      simpa only [hpk, getD_count hp, List.length_map] using ht0
    simp only [hpk] at hj
    by_cases hr : r < count (edges t)[i]
    · obtain ⟨pre, s, post, h1, h2, h3, h4, h5, h6, h7⟩ :=
        path_split _ _ _ _ ((hj i hp).2.1 rfl) hr
      have hsucc : pick ((edges t).map count) (k + 1) = (i, r + 1) := by
        rw [pick_succ_in k hne (by rw [hpk, getD_count hp]; exact .inl hr), hpk]
      refine ⟨pre, s, post ++ [⟨addr t, i, len t, size G t⟩], ?_, h2, h3, ?_, ?_,
        fun h0 => ?_, fun h0 => ?_⟩
      · rw [path_unfold]; simp only [hpk, hp, ↓reduceDIte, h1]; simp
      · rw [kvAt_unfold]; simp only [hpk, hp, ↓reduceDIte, hr, ↓reduceIte, h4]
      · rw [climbed_unfold]; simp only [hpk, hp, ↓reduceDIte, hr, ↓reduceIte, h5]
      · rw [frontEdge_unfold]; simp only [hsucc, hp, ↓reduceDIte]; exact h6 h0
      · obtain ⟨c, c1, c2, c3, c4⟩ := h7 h0
        refine ⟨c, c1, c2, ?_, fun b hb => ?_⟩
        · rw [frontEdge_unfold]; simp only [hsucc, hp, ↓reduceDIte]; exact c3
        · rw [restBlocks_unfold]; simp only [hsucc, hp, ↓reduceDIte]; simp [c4 b hb]
    · have hi1 : i + 1 < (edges t).length := by omega
      have hrle := pick_le (cs := (edges t).map count) k
        (by rw [List.length_map, hpk]; exact hi1)
      simp only [hpk, List.getElem_map] at hrle
      have hreq : r = count (edges t)[i] := by omega
      have hFc := (hj i hp).2.1 rfl
      have hbad := path_bad _ _ _ _ hFc (by omega)
      obtain ⟨-, hlenc, -, -⟩ := path_chain _ _ _ _ hFc
      have hsucc : pick ((edges t).map count) (k + 1) = (i + 1, 0) := by
        rw [pick_succ_next k (by rw [hpk, List.length_map]; exact hi1)
          (by rw [hpk, getD_count hp]; exact hreq), hpk]
      refine ⟨path G (edges t)[i] r, ⟨addr t, i, len t, size G t⟩, [], ?_, hbad,
        by show i < len t; omega, ?_, ?_, fun h0 => ?_, fun _ => ?_⟩
      · rw [path_unfold]; simp only [hpk, hp, ↓reduceDIte]
      · rw [kvAt_unfold]; simp only [hpk, hp, ↓reduceDIte, hr, ↓reduceIte, hlenc]
        congr 2; omega
      · rw [climbed_unfold]; simp only [hpk, hp, ↓reduceDIte, hr, ↓reduceIte, pathBlocks_eq]
      · rw [h0] at hlenc; simp at hlenc
      · refine ⟨(edges t)[i + 1], (hj (i + 1) hi1).1, ?_, ?_, fun b hb => ?_⟩
        · rw [hlenc, show h - 1 + 1 - 1 = h - 1 by omega]
          exact (hj (i + 1) hi1).2.2 (by omega)
        · rw [frontEdge_unfold]; simp only [hsucc, hi1, ↓reduceDIte]
        · rw [restBlocks_unfold]; simp only [hsucc, hi1, ↓reduceDIte, restBlocks_zero]; simp [hb]
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- **The live shape after the step.** -/
theorem frontAt_succ (t : T) (h k : Nat) (par : Option (BitVec 64 × Nat))
    (hF : FrontAt G d h par t k) (hk : k < count t) : FrontAt G d h par t (k + 1) := by
  have hl := frontAt_leaf hF
  rw [frontAt_unfold] at hF ⊢
  by_cases he : edges t = []
  · have h0 := hl.mp he
    rw [count_leaf he] at hk
    exact ⟨hF.1, fun _ => ⟨he, hk⟩, fun hh => absurd h0 (by omega)⟩
  · have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => he (hl.mpr h0)
    obtain ⟨hlen, hj⟩ := hF.2.2 hh
    have hne : (edges t).map count ≠ [] := by simpa using he
    have ht0 := (lt_total_iff hne k).mp (by
      rw [count_eq] at hk
      rw [List.length_map]; omega)
    have hp0 := pick_lt hne k
    rcases hpk : pick ((edges t).map count) k with ⟨i, r⟩
    have hp : i < (edges t).length := by simpa only [hpk, List.length_map] using hp0
    have ht : r < count (edges t)[i] ∨ i + 1 < (edges t).length := by
      simpa only [hpk, getD_count hp, List.length_map] using ht0
    simp only [hpk] at hj
    refine ⟨hF.1, fun h0 => absurd h0 (by omega), fun _ => ⟨hlen, ?_⟩⟩
    by_cases hr : r < count (edges t)[i]
    · have hsucc : pick ((edges t).map count) (k + 1) = (i, r + 1) := by
        rw [pick_succ_in k hne (by rw [hpk, getD_count hp]; exact .inl hr), hpk]
      simp only [hsucc]
      intro j hj'
      refine ⟨(hj j hj').1, fun hji => ?_, fun hlt => (hj j hj').2.2 hlt⟩
      subst hji
      exact frontAt_succ _ _ _ _ ((hj j hp).2.1 rfl) hr
    · have hi1 : i + 1 < (edges t).length := by omega
      have hrle := pick_le (cs := (edges t).map count) k
        (by rw [List.length_map, hpk]; exact hi1)
      simp only [hpk, List.getElem_map] at hrle
      have hsucc : pick ((edges t).map count) (k + 1) = (i + 1, 0) := by
        rw [pick_succ_next k (by rw [hpk, List.length_map]; exact hi1)
          (by rw [hpk, getD_count hp]; omega), hpk]
      simp only [hsucc]
      intro j hj'
      refine ⟨(hj j hj').1, fun hji => ?_, fun hlt => (hj j hj').2.2 (by omega)⟩
      subst hji
      exact (frontAt_zero _ _ _).mpr ((hj (i + 1) hj').2.2 (by omega))
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- **No entry left**: the live blocks are the path's. -/
theorem rest_end (t : T) (h k : Nat) (par : Option (BitVec 64 × Nat))
    (hF : FrontAt G d h par t k) (hk : count t ≤ k) :
    (restBlocks G t k).Perm (pathBlocks G t k) := by
  have hl := frontAt_leaf hF
  rw [frontAt_unfold] at hF
  rw [restBlocks_unfold, pathBlocks_unfold]
  by_cases he : edges t = []
  · simp [he]
  · have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => he (hl.mpr h0)
    obtain ⟨hlen, hj⟩ := hF.2.2 hh
    have hne : (edges t).map count ≠ [] := by simpa using he
    have ht0 := mt (lt_total_iff hne k).mpr (by
      rw [count_eq] at hk
      rw [List.length_map]; omega)
    have hp0 := pick_lt hne k
    rcases hpk : pick ((edges t).map count) k with ⟨i, r⟩
    have hp : i < (edges t).length := by simpa only [hpk, List.length_map] using hp0
    have ht : ¬(r < count (edges t)[i] ∨ i + 1 < (edges t).length) := by
      simpa only [hpk, getD_count hp, List.length_map] using ht0
    simp only [hpk] at hj
    simp only [not_or, Nat.not_lt] at ht
    simp only [hp, ↓reduceDIte,
      List.drop_eq_nil_of_le (show (edges t).length ≤ i + 1 by omega), List.flatMap_nil,
      List.append_nil]
    exact ((rest_end _ _ _ _ ((hj i hp).2.1 rfl) ht.1).cons _).trans
      (List.perm_append_comm (l₁ := [_]))
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- **The live blocks after the step**: the climbed nodes' fewer. -/
theorem rest_perm (t : T) (h k : Nat) (par : Option (BitVec 64 × Nat))
    (hF : FrontAt G d h par t k) (hk : k < count t) :
    (restBlocks G t k).Perm (climbed G t k ++ restBlocks G t (k + 1)) := by
  have hl := frontAt_leaf hF
  rw [frontAt_unfold] at hF
  rw [restBlocks_unfold, restBlocks_unfold G t (k + 1), climbed_unfold]
  by_cases he : edges t = []
  · simp [he]
  · have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => he (hl.mpr h0)
    obtain ⟨hlen, hj⟩ := hF.2.2 hh
    have hne : (edges t).map count ≠ [] := by simpa using he
    have ht0 := (lt_total_iff hne k).mp (by
      rw [count_eq] at hk
      rw [List.length_map]; omega)
    have hp0 := pick_lt hne k
    rcases hpk : pick ((edges t).map count) k with ⟨i, r⟩
    have hp : i < (edges t).length := by simpa only [hpk, List.length_map] using hp0
    have ht : r < count (edges t)[i] ∨ i + 1 < (edges t).length := by
      simpa only [hpk, getD_count hp, List.length_map] using ht0
    simp only [hpk] at hj
    by_cases hr : r < count (edges t)[i]
    · have hsucc : pick ((edges t).map count) (k + 1) = (i, r + 1) := by
        rw [pick_succ_in k hne (by rw [hpk, getD_count hp]; exact .inl hr), hpk]
      simp only [hsucc, hp, ↓reduceDIte, hr, ↓reduceIte]
      refine (((rest_perm _ _ _ _ ((hj i hp).2.1 rfl) hr).append_right _).cons _).trans ?_
      rw [List.append_assoc]
      exact List.perm_middle.symm
    · have hi1 : i + 1 < (edges t).length := by omega
      have hrle := pick_le (cs := (edges t).map count) k
        (by rw [List.length_map, hpk]; exact hi1)
      simp only [hpk, List.getElem_map] at hrle
      have hsucc : pick ((edges t).map count) (k + 1) = (i + 1, 0) := by
        rw [pick_succ_next k (by rw [hpk, List.length_map]; exact hi1)
          (by rw [hpk, getD_count hp]; omega), hpk]
      simp only [hsucc, hp, hi1, ↓reduceDIte, hr, ↓reduceIte, restBlocks_zero]
      have hd : (edges t).drop (i + 1) = (edges t)[i + 1] :: (edges t).drop (i + 2) :=
        List.drop_eq_getElem_cons hi1
      rw [hd, List.flatMap_cons]
      refine (((rest_end _ _ _ _ ((hj i hp).2.1 rfl) (by omega)).append_right _).cons _).trans ?_
      exact List.perm_middle.symm
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- The path's nodes are live. -/
theorem path_sub (t : T) (k : Nat) : ∀ b ∈ pathBlocks G t k, b ∈ restBlocks G t k := by
  rw [pathBlocks_unfold, restBlocks_unfold]
  split
  · intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (path_sub _ _ b hb))
    · exact List.mem_cons_self
  · simp
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- **A step down the first edge**: a leaf is the first edge's; above, the first child, its
nodes the node's. -/
theorem descend {h : Nat} {par : Option (BitVec 64 × Nat)} {c : T} (hS : ShapeAt G d h par c) :
    (h = 0 → frontEdge c 0 = (addr c, 0) ∧ (addr c, G.leafSize) ∈ nodeBlocks G c) ∧
    (0 < h → ∃ c' : T, UsizeAt d (off (addr c) G.edges) (addr c').toNat ∧
      ShapeAt G d (h - 1) (some (addr c, 0)) c' ∧ frontEdge c 0 = frontEdge c' 0 ∧
      (∀ b ∈ nodeBlocks G c', b ∈ nodeBlocks G c) ∧
      (addr c, G.internalSize) ∈ nodeBlocks G c) := by
  rw [shapeAt_unfold] at hS
  rw [frontEdge_unfold, nodeBlocks_unfold, pick_zero]
  refine ⟨fun h0 => ?_, fun hh => ?_⟩
  · have he := hS.2.1 h0
    simp [he, size_leaf he]
  · obtain ⟨hlen, hj⟩ := hS.2.2 hh
    have h0 : 0 < (edges c).length := by omega
    have he : edges c ≠ [] := List.ne_nil_of_length_pos h0
    refine ⟨(edges c)[0], by simpa using (hj 0 h0).1, (hj 0 h0).2, by simp [h0],
      fun b hb => ?_, by simp [size_internal he]⟩
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem h0, hb⟩)

end ProverAsm.Bus.X64.BTree

end
