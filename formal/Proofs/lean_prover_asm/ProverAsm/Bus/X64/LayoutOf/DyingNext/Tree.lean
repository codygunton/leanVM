module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Pick
public import ProverAsm.Bus.X64.BTree.Tree

/-!
# `dying_next`'s model: the front's path

The model's lemmas (`BTree/Tree.lean`) at `formGeom`, for the `Node` tree.

The code walks the tree by its links, so its proof needs the contract's recursive definitions as
the path from the front's leaf up to the root (`path`, leaf first): each node's address, the edge
the path takes from it (at the leaf, the front's index), its key count and its bytes. In memory
each node's `parent` and `parent_idx` are the next one's address and edge (`Chain`).

- `path_split`: with an entry left, the path is the nodes the front climbs out of (none with an
  entry after the edge), then the entry's node: `kvAt` and `climbed` read off it; the next leaf
  edge is after the entry in a leaf, or the first of the subtree right of it (`next_edge`).
- `path_bad`: with none left, no node has one: `pathBlocks` is the whole path.
- `frontAt_succ`, `rest_perm`: after the step, the live shape holds at `k + 1` and its blocks are
  the climbed nodes' fewer.
- `frontAt_zero`: at `0` the live shape is the whole shape; `descend`: a step down the first edge.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Bus.X64.LayoutTables

/-! ## Counts -/

theorem weave_length {α : Type} : ∀ (cs : List (List α)) (ks : List α),
    cs.length = ks.length + 1 → (Node.weave cs ks).length = (cs.map List.length).sum + ks.length
  | [c], [], _ => by simp [Node.weave]
  | c :: cs, k :: ks, h => by
    simp only [Node.weave, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    rw [weave_length cs ks (by simp at h; omega)]
    omega
  | [], _, h => by simp at h
  | _ :: _ :: _, [], h => by simp at h

theorem entries_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) :
    (Node.mk a keys edges).entries = Node.weave (edges.map Node.entries) (keys.map (·.2)) := by
  rw [Node.entries]
  congr 1
  simp

/-- A node's count: a leaf's keys; an internal node's children's and its keys. -/
theorem count_mk {a : BitVec 64} {keys : List (Buf × List Nat × LeanVM.Parameters.E)}
    {edges : List Node} (h : edges = [] ∨ edges.length = keys.length + 1) :
    count (.mk a keys edges) =
      if edges = [] then keys.length else (edges.map count).sum + keys.length := by
  unfold count
  rw [entries_mk]
  rcases h with rfl | h
  · simp [Node.weave]
  · have hne : edges ≠ [] := by rintro rfl; simp at h
    simp only [hne, ↓reduceIte]
    rw [weave_length _ _ (by simpa using h)]
    simp [List.map_map, Function.comp_def]

/-! ## The path -/

export BTree (Step Step.mk Step.addr Step.idx Step.len Step.size Step.blk)

/-- **The front's path** after `k` of the subtree's entries, leaf first (`BTree.path`). -/
abbrev path (n : Node) (k : Nat) : List Step := BTree.path formGeom n k

/-- **The path in memory** below the parent `par` (`BTree.Chain`). -/
abbrev Chain (d : DataMem) (par : Option (BitVec 64 × Nat)) (L : List Step) : Prop :=
  BTree.Chain formGeom d par L

theorem chain_append {d : DataMem} {par : Option (BitVec 64 × Nat)} {s : Step}
    (hs : HeadAt d par s.addr s.len) (hi : s.idx ≤ s.len) (hz : s.size = 640) :
    ∀ {L : List Step}, L ≠ [] → Chain d (some (s.addr, s.idx)) L → Chain d par (L ++ [s]) :=
  BTree.chain_append (headAt_iff.mp hs) hi hz

variable {d : DataMem}

theorem frontAt_mk {h k : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {keys : List (Buf × List Nat × LeanVM.Parameters.E)} {edges : List Node} :
    FrontAt d h par (.mk a keys edges) k ↔
      HeadAt d par a keys.length ∧ (h = 0 → edges = [] ∧ k ≤ keys.length) ∧
      (0 < h → edges.length = keys.length + 1 ∧
        ∀ j (hj : j < edges.length), UsizeAt d (off a (544 + 8 * j)) edges[j].addr.toNat ∧
          (j = (pick (edges.map count) k).1 →
            FrontAt d (h - 1) (some (a, j)) edges[j] (pick (edges.map count) k).2) ∧
          ((pick (edges.map count) k).1 < j → ShapeAt d (h - 1) (some (a, j)) edges[j])) :=
  (BTree.frontAt_unfold formGeom d h par (Node.mk a keys edges) k).trans
    (and_congr headAt_iff.symm Iff.rfl)

theorem shapeAt_mk {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {keys : List (Buf × List Nat × LeanVM.Parameters.E)} {edges : List Node} :
    ShapeAt d h par (.mk a keys edges) ↔
      HeadAt d par a keys.length ∧ (h = 0 → edges = []) ∧
      (0 < h → edges.length = keys.length + 1 ∧
        ∀ j (hj : j < edges.length), UsizeAt d (off a (544 + 8 * j)) edges[j].addr.toNat ∧
          ShapeAt d (h - 1) (some (a, j)) edges[j]) :=
  (BTree.shapeAt_unfold formGeom d h par (Node.mk a keys edges)).trans
    (and_congr headAt_iff.symm Iff.rfl)

theorem path_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) (k : Nat) :
    path (.mk a keys edges) k =
      if hp : (pick (edges.map count) k).1 < edges.length then
        path edges[(pick (edges.map count) k).1] (pick (edges.map count) k).2 ++
          [⟨a, (pick (edges.map count) k).1, keys.length, Node.size edges⟩]
      else [⟨a, k, keys.length, Node.size edges⟩] :=
  BTree.path_unfold (G := formGeom) (Node.mk a keys edges) k

theorem frontEdge_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) (k : Nat) :
    frontEdge (.mk a keys edges) k =
      if hp : (pick (edges.map count) k).1 < edges.length then
        frontEdge edges[(pick (edges.map count) k).1] (pick (edges.map count) k).2
      else (a, k) :=
  BTree.frontEdge_unfold (t := Node.mk a keys edges) (k := k)

theorem pathBlocks_eq : ∀ (n : Node) (k : Nat), pathBlocks n k = (path n k).map Step.blk :=
  fun n k => BTree.pathBlocks_eq n k

/-- A node's facts from its live shape: a leaf at height `0`, an internal node above. -/
theorem frontAt_leaf {h k : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {keys : List (Buf × List Nat × LeanVM.Parameters.E)} {edges : List Node}
    (hF : FrontAt d h par (.mk a keys edges) k) : edges = [] ↔ h = 0 :=
  BTree.frontAt_leaf hF

/-- **The path in memory**: its links (`Chain`), `h + 1` nodes, the leaf the front edge's, the
root last. -/
theorem path_chain : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k →
    Chain d par (path n k) ∧ (path n k).length = h + 1 ∧
      (path n k).head?.map (fun s ↦ (s.addr, s.idx, s.size)) =
        some ((frontEdge n k).1, (frontEdge n k).2, 544) ∧
      (path n k).getLast?.map Step.addr = some n.addr :=
  fun n h k par hF => BTree.path_chain n h k par hF

theorem kvAt_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) (h k : Nat) :
    kvAt (.mk a keys edges) h k =
      if hp : (pick (edges.map count) k).1 < edges.length then
        if (pick (edges.map count) k).2 < count edges[(pick (edges.map count) k).1] then
          kvAt edges[(pick (edges.map count) k).1] (h - 1) (pick (edges.map count) k).2
        else (a, h, (pick (edges.map count) k).1)
      else (a, h, k) :=
  BTree.kvAt_unfold (t := Node.mk a keys edges) (h := h) (k := k)

theorem climbed_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) (k : Nat) :
    climbed (.mk a keys edges) k =
      if hp : (pick (edges.map count) k).1 < edges.length then
        if (pick (edges.map count) k).2 < count edges[(pick (edges.map count) k).1] then
          climbed edges[(pick (edges.map count) k).1] (pick (edges.map count) k).2
        else pathBlocks edges[(pick (edges.map count) k).1] (pick (edges.map count) k).2
      else [] :=
  BTree.climbed_unfold (G := formGeom) (t := Node.mk a keys edges) (k := k)

theorem restBlocks_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) (k : Nat) :
    restBlocks (.mk a keys edges) k =
      (a, Node.size edges) :: if hp : (pick (edges.map count) k).1 < edges.length then
        restBlocks edges[(pick (edges.map count) k).1] (pick (edges.map count) k).2 ++
          (edges.drop ((pick (edges.map count) k).1 + 1)).flatMap nodeBlocks
      else [] :=
  BTree.restBlocks_unfold (G := formGeom) (t := Node.mk a keys edges) (k := k)

theorem nodeBlocks_mk (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) :
    nodeBlocks (.mk a keys edges) = (a, Node.size edges) :: edges.flatMap nodeBlocks :=
  BTree.nodeBlocks_unfold (G := formGeom) (t := Node.mk a keys edges)

theorem getD_count {edges : List Node} {i : Nat} (hi : i < edges.length) :
    (edges.map count).getD i 0 = count edges[i] := by
  simp [hi]

/-- At `0` the live shape is the whole shape. -/
theorem frontAt_zero : ∀ (n : Node) (h : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n 0 ↔ ShapeAt d h par n :=
  fun n h par => BTree.frontAt_zero n h par

/-- At `0` every node is live. -/
theorem restBlocks_zero : ∀ n : Node, restBlocks n 0 = nodeBlocks n :=
  fun n => BTree.restBlocks_zero n

/-- **No entry left**: no node of the path has an entry after its edge. -/
theorem path_bad : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k → count n ≤ k → ∀ x ∈ path n k, x.len ≤ x.idx :=
  fun n h k par hF hk => BTree.path_bad n h k par hF hk

/-- **An entry left: the path's split.** The nodes the front climbs out of (`pre`, none with an
entry after its edge), then the entry's node `s`: the entry's handle, the nodes climbed and the
next leaf edge: after the entry in a leaf, otherwise the first of the subtree `c` at the edge after
it, whose nodes are live after the step. -/
theorem path_split : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k → k < count n →
    ∃ pre s post, path n k = pre ++ s :: post ∧ (∀ x ∈ pre, x.len ≤ x.idx) ∧ s.idx < s.len ∧
      kvAt n h k = (s.addr, pre.length, s.idx) ∧ climbed n k = pre.map Step.blk ∧
      (pre = [] → frontEdge n (k + 1) = (s.addr, s.idx + 1)) ∧
      (pre ≠ [] → ∃ c : Node, UsizeAt d (off s.addr (544 + 8 * (s.idx + 1))) c.addr.toNat ∧
        ShapeAt d (pre.length - 1) (some (s.addr, s.idx + 1)) c ∧
        frontEdge n (k + 1) = frontEdge c 0 ∧ ∀ b ∈ nodeBlocks c, b ∈ restBlocks n (k + 1)) :=
  fun n h k par hF hk => BTree.path_split n h k par hF hk

/-- **The live shape after the step.** -/
theorem frontAt_succ : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k → k < count n → FrontAt d h par n (k + 1) :=
  fun n h k par hF hk => BTree.frontAt_succ n h k par hF hk

/-- **No entry left**: the live blocks are the path's. -/
theorem rest_end : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k → count n ≤ k → (restBlocks n k).Perm (pathBlocks n k) :=
  fun n h k par hF hk => BTree.rest_end n h k par hF hk

/-- **The live blocks after the step**: the climbed nodes' fewer. -/
theorem rest_perm : ∀ (n : Node) (h k : Nat) (par : Option (BitVec 64 × Nat)),
    FrontAt d h par n k → k < count n →
    (restBlocks n k).Perm (climbed n k ++ restBlocks n (k + 1)) :=
  fun n h k par hF hk => BTree.rest_perm n h k par hF hk

/-- The path's nodes are live. -/
theorem path_sub : ∀ (n : Node) (k : Nat), ∀ b ∈ pathBlocks n k, b ∈ restBlocks n k :=
  fun n k => BTree.path_sub n k

/-- **A step down the first edge**: a leaf is the first edge's; above, the first child, its
nodes the node's. -/
theorem descend {h : Nat} {par : Option (BitVec 64 × Nat)} {c : Node} (hS : ShapeAt d h par c) :
    (h = 0 → frontEdge c 0 = (c.addr, 0) ∧ (c.addr, 544) ∈ nodeBlocks c) ∧
    (0 < h → ∃ c' : Node, UsizeAt d (off c.addr 544) c'.addr.toNat ∧
      ShapeAt d (h - 1) (some (c.addr, 0)) c' ∧ frontEdge c 0 = frontEdge c' 0 ∧
      (∀ b ∈ nodeBlocks c', b ∈ nodeBlocks c) ∧ (c.addr, 640) ∈ nodeBlocks c) :=
  BTree.descend hS

/-! ## A check on a small tree -/

/-- A root at `0x100` with the keys `b`, `d` over the leaves at `0x200` (`a`), `0x300` (`c`) and
`0x400` (`e`, `f`). -/
private def ex : Node :=
  let key (x : Nat) : Buf × List Nat × LeanVM.Parameters.E := (⟨0, 0⟩, [x], default)
  .mk 0x100 [key 2, key 4] [.mk 0x200 [key 1] [], .mk 0x300 [key 3] [], .mk 0x400 [key 5, key 6] []]

/-- Entry `0` is the first leaf's key; leaving that leaf after it deallocates nothing yet. Entry
`1` is the root's first key, reached by climbing out of the first leaf, and the front then is the
second leaf's first edge. Entry `5` is the last leaf's last key; after it the path is the last
leaf and the root. -/
example : kvAt ex 1 0 = (0x200, 0, 0) ∧ climbed ex 0 = [] ∧ frontEdge ex 1 = (0x200, 1) ∧
    kvAt ex 1 1 = (0x100, 1, 0) ∧ climbed ex 1 = [(0x200, 544)] ∧ frontEdge ex 2 = (0x300, 0) ∧
    kvAt ex 1 5 = (0x400, 0, 1) ∧ count ex = 6 ∧ pathBlocks ex 6 = [(0x400, 544), (0x100, 640)] ∧
    restBlocks ex 2 = [(0x100, 640), (0x300, 544), (0x400, 544)] := by
  simp [ex, kvAt_mk, climbed_mk, frontEdge_mk, count, pathBlocks_eq, path_mk, restBlocks_mk,
    nodeBlocks_mk, BTree.pick, Node.entries, Node.weave, Node.size, Step.blk]

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
