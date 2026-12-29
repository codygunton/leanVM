module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# A `BTreeMap`'s front, by its nodes' links

`alloc::collections::btree::map::IntoIter::dying_next` hands out the entries of a `BTreeMap` consumed
by value, front to back, and deallocates each node it leaves for good, and at the end the nodes from
the front up to the root. It reads only the nodes' links (`parent`, `parent_idx`, `len`, `edges`),
never a key or a value, so its model is on the tree's shape. The model is stated once, for every map:

- the node type `T` is the caller's (`BNode`): a node's address, its key count, its children, its
  subtree's count of entries;
- the node's geometry (`NodeGeom`) is the map's: the offsets of `parent`, `parent_idx`, `len` and
  `edges`, the leaf's and the internal node's bytes, as rustc lays out `LeafNode<K, V>` and
  `InternalNode<K, V>` for the map's key and value types.

The front after `k` of a tree's entries is the leaf edge after the `k`th entry (`frontEdge`); the
nodes left of the path from the root to that edge are deallocated, the path's and those right of it
are live (`restBlocks`) and hold their links (`FrontAt`). One step (`Front.step`):

- `k` below the count: the result is the `k`th entry's handle (`kvAt`), the nodes the front climbs
  out of on its way to it are deallocated, leaf first (`climbed`), and the front moves to the edge
  after it;
- otherwise: the path's nodes are deallocated, leaf first (`pathBlocks`), the front is taken
  (`Front.taken`), and the result is none.

The lazy root (`Front.root`) is the state before the first step. Its tree is as at `k = 0`.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.BTree

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit

/-! ## The node's geometry -/

/-- **A map's node geometry**: the byte offsets of a node's links (`parent`, a `u16` `parent_idx`, a
`u16` `len`, the internal node's twelve `edges`) and the leaf's and the internal node's bytes. The
links lie within the node. -/
structure NodeGeom where
  parent : Nat
  parentIdx : Nat
  len : Nat
  edges : Nat
  leafSize : Nat
  internalSize : Nat
  parent_le : parent + 8 ≤ leafSize
  parentIdx_le : parentIdx + 2 ≤ leafSize
  len_le : len + 2 ≤ leafSize
  leaf_le : leafSize ≤ internalSize
  edges_le : edges + 8 * 12 ≤ internalSize

/-- **A B-tree's node**, as the model reads it: its address, its key count, its children (none for a
leaf) and its subtree's count of entries, the children's and its keys'. A child is smaller. -/
class BNode (T : Type) [SizeOf T] where
  addr : T → BitVec 64
  len : T → Nat
  edges : T → List T
  count : T → Nat
  sizeOf_lt : ∀ t, ∀ c ∈ edges t, sizeOf c < sizeOf t
  count_eq : ∀ t, count t = ((edges t).map count).sum + len t

open BNode

variable {T : Type} [SizeOf T] [BNode T]

/-- The node's bytes: a leaf's, or an internal node's. -/
def size (G : NodeGeom) (t : T) : Nat := if edges t = [] then G.leafSize else G.internalSize

/-! ## The tree's shape -/

/-- Where the front is after `k` entries of a node whose children have the counts `cs`: the child
`i` it is in, and how many of that child's entries it has consumed. A child's entries are
followed by the node's key, so the front stays in a child until that key is consumed; past the
last child it stays in the last. -/
def pick : List Nat → Nat → Nat × Nat
  | c :: cs@(_ :: _), k =>
    if k ≤ c then (0, k) else ((pick cs (k - c - 1)).1 + 1, (pick cs (k - c - 1)).2)
  | _, k => (0, k)

/-- A node's links at `a`, its parent `par` (its address and the edge's index, none for the
root): at most eleven keys, `len`, `parent` (`0` at the root) and, below the root, `parent_idx`. -/
def HeadAt (G : NodeGeom) (d : DataMem) (par : Option (BitVec 64 × Nat)) (a : BitVec 64)
    (len : Nat) : Prop :=
  len ≤ 11 ∧ WordAt d (off a G.len) 2 len ∧
    match par with
    | none => UsizeAt d (off a G.parent) 0
    | some (p, j) => UsizeAt d (off a G.parent) p.toNat ∧ WordAt d (off a G.parentIdx) 2 j

/-- **The subtree's shape** at height `h`, its parent `par`: each node's links (`HeadAt`); a leaf
at height `0`, otherwise one more child than keys, each at its edge, at height `h - 1`. -/
def ShapeAt (G : NodeGeom) (d : DataMem) (h : Nat) (par : Option (BitVec 64 × Nat)) (t : T) :
    Prop :=
  HeadAt G d par (addr t) (len t) ∧ (h = 0 → edges t = []) ∧
    (0 < h → (edges t).length = len t + 1 ∧
      ∀ j (hj : j < (edges t).length),
        UsizeAt d (off (addr t) (G.edges + 8 * j)) (addr (edges t)[j]).toNat ∧
          ShapeAt G d (h - 1) (some (addr t, j)) (edges t)[j])
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem hj)

/-- **The subtree's live shape after `k` of its entries**: as `ShapeAt` for the node, its links
and every edge; the child the front is in (`pick`) after its own entries consumed, the children
right of it whole; nothing of the children left of it, which are deallocated. At a leaf, `k` is
at most its key count. -/
def FrontAt (G : NodeGeom) (d : DataMem) (h : Nat) (par : Option (BitVec 64 × Nat)) (t : T)
    (k : Nat) : Prop :=
  HeadAt G d par (addr t) (len t) ∧ (h = 0 → edges t = [] ∧ k ≤ len t) ∧
    (0 < h → (edges t).length = len t + 1 ∧
      ∀ j (hj : j < (edges t).length),
        UsizeAt d (off (addr t) (G.edges + 8 * j)) (addr (edges t)[j]).toNat ∧
          (j = (pick ((edges t).map count) k).1 →
            FrontAt G d (h - 1) (some (addr t, j)) (edges t)[j] (pick ((edges t).map count) k).2) ∧
          ((pick ((edges t).map count) k).1 < j →
            ShapeAt G d (h - 1) (some (addr t, j)) (edges t)[j]))
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem hj)

/-- The subtree's nodes' blocks. -/
def nodeBlocks (G : NodeGeom) (t : T) : List (BitVec 64 × Nat) :=
  (addr t, size G t) :: (edges t).attach.flatMap fun c => nodeBlocks G c.1
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ c.2

/-- The blocks still live after `k` of the subtree's entries: the front's path's nodes and those
right of it. -/
def restBlocks (G : NodeGeom) (t : T) (k : Nat) : List (BitVec 64 × Nat) :=
  let p := pick ((edges t).map count) k
  (addr t, size G t) :: if hp : p.1 < (edges t).length then
    restBlocks G (edges t)[p.1] p.2 ++ ((edges t).drop (p.1 + 1)).flatMap (nodeBlocks G)
  else []
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- The blocks of the front's path's nodes after `k` of the subtree's entries, leaf first. -/
def pathBlocks (G : NodeGeom) (t : T) (k : Nat) : List (BitVec 64 × Nat) :=
  let p := pick ((edges t).map count) k
  (if hp : p.1 < (edges t).length then pathBlocks G (edges t)[p.1] p.2 else []) ++
    [(addr t, size G t)]
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- The blocks of the nodes the front climbs out of, leaf first, on its way from the edge after
`k` of the subtree's entries to the next entry (`k` below the count): the path's nodes below the
node that holds that entry. -/
def climbed (G : NodeGeom) (t : T) (k : Nat) : List (BitVec 64 × Nat) :=
  let p := pick ((edges t).map count) k
  if hp : p.1 < (edges t).length then
    if p.2 < count (edges t)[p.1] then climbed G (edges t)[p.1] p.2
    else pathBlocks G (edges t)[p.1] p.2
  else []
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- **The handle of the subtree's entry `k`** (counted from `0`), the subtree at height `h`: the
node that holds it, its height and the key's index. -/
def kvAt (t : T) (h k : Nat) : BitVec 64 × Nat × Nat :=
  let p := pick ((edges t).map count) k
  if hp : p.1 < (edges t).length then
    if p.2 < count (edges t)[p.1] then kvAt (edges t)[p.1] (h - 1) p.2 else (addr t, h, p.1)
  else (addr t, h, k)
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-- **The leaf edge after `k` of the subtree's entries**: its leaf and its index. -/
def frontEdge (t : T) (k : Nat) : BitVec 64 × Nat :=
  let p := pick ((edges t).map count) k
  if hp : p.1 < (edges t).length then frontEdge (edges t)[p.1] p.2 else (addr t, k)
termination_by sizeOf t
decreasing_by exact sizeOf_lt _ _ (List.getElem_mem _)

/-! ## The iterator's front -/

/-- The iterator's front: taken, the lazy root of the tree `n` at height `h`, or the edge after `k`
of its entries. -/
inductive Front (T : Type) where
  | taken
  | root (n : T) (h : Nat)
  | edge (n : T) (h : Nat) (k : Nat)

/-- The blocks of the tree still live. -/
def Front.blocks (G : NodeGeom) : Front T → List (BitVec 64 × Nat)
  | .taken => []
  | .root n _ => restBlocks G n 0
  | .edge n _ k => restBlocks G n k

/-- **One step**: the next state, the result's handle (none at the end) and the blocks
deallocated, in order. -/
def Front.step (G : NodeGeom) :
    Front T → Front T × Option (BitVec 64 × Nat × Nat) × List (BitVec 64 × Nat)
  | .taken => (.taken, none, [])
  | .root n h =>
    if 0 < count n then (.edge n h 1, some (kvAt n h 0), climbed G n 0)
    else (.taken, none, pathBlocks G n 0)
  | .edge n h k =>
    if k < count n then (.edge n h (k + 1), some (kvAt n h k), climbed G n k)
    else (.taken, none, pathBlocks G n k)

/-! ## Unfolding -/

section
variable (G : NodeGeom) (d : DataMem) (h : Nat) (par : Option (BitVec 64 × Nat)) (t : T) (k : Nat)

theorem shapeAt_unfold : ShapeAt G d h par t ↔
    HeadAt G d par (addr t) (len t) ∧ (h = 0 → edges t = []) ∧
      (0 < h → (edges t).length = len t + 1 ∧
        ∀ j (hj : j < (edges t).length),
          UsizeAt d (off (addr t) (G.edges + 8 * j)) (addr (edges t)[j]).toNat ∧
            ShapeAt G d (h - 1) (some (addr t, j)) (edges t)[j]) := by
  rw [ShapeAt]

theorem frontAt_unfold : FrontAt G d h par t k ↔
    HeadAt G d par (addr t) (len t) ∧ (h = 0 → edges t = [] ∧ k ≤ len t) ∧
      (0 < h → (edges t).length = len t + 1 ∧
        ∀ j (hj : j < (edges t).length),
          UsizeAt d (off (addr t) (G.edges + 8 * j)) (addr (edges t)[j]).toNat ∧
            (j = (pick ((edges t).map count) k).1 →
              FrontAt G d (h - 1) (some (addr t, j)) (edges t)[j] (pick ((edges t).map count) k).2) ∧
            ((pick ((edges t).map count) k).1 < j →
              ShapeAt G d (h - 1) (some (addr t, j)) (edges t)[j])) := by
  rw [FrontAt]

theorem nodeBlocks_unfold : nodeBlocks G t = (addr t, size G t) :: (edges t).flatMap (nodeBlocks G) := by
  rw [nodeBlocks]
  simp [List.flatMap]

theorem restBlocks_unfold : restBlocks G t k =
    (addr t, size G t) :: if hp : (pick ((edges t).map count) k).1 < (edges t).length then
      restBlocks G (edges t)[(pick ((edges t).map count) k).1] (pick ((edges t).map count) k).2 ++
        ((edges t).drop ((pick ((edges t).map count) k).1 + 1)).flatMap (nodeBlocks G)
    else [] := by
  rw [restBlocks]

theorem pathBlocks_unfold : pathBlocks G t k =
    (if hp : (pick ((edges t).map count) k).1 < (edges t).length then
      pathBlocks G (edges t)[(pick ((edges t).map count) k).1] (pick ((edges t).map count) k).2
    else []) ++ [(addr t, size G t)] := by
  rw [pathBlocks]

theorem climbed_unfold : climbed G t k =
    if hp : (pick ((edges t).map count) k).1 < (edges t).length then
      if (pick ((edges t).map count) k).2 < count (edges t)[(pick ((edges t).map count) k).1] then
        climbed G (edges t)[(pick ((edges t).map count) k).1] (pick ((edges t).map count) k).2
      else pathBlocks G (edges t)[(pick ((edges t).map count) k).1] (pick ((edges t).map count) k).2
    else [] := by
  rw [climbed]

theorem kvAt_unfold : kvAt t h k =
    if hp : (pick ((edges t).map count) k).1 < (edges t).length then
      if (pick ((edges t).map count) k).2 < count (edges t)[(pick ((edges t).map count) k).1] then
        kvAt (edges t)[(pick ((edges t).map count) k).1] (h - 1) (pick ((edges t).map count) k).2
      else (addr t, h, (pick ((edges t).map count) k).1)
    else (addr t, h, k) := by
  rw [kvAt]

theorem frontEdge_unfold : frontEdge t k =
    if hp : (pick ((edges t).map count) k).1 < (edges t).length then
      frontEdge (edges t)[(pick ((edges t).map count) k).1] (pick ((edges t).map count) k).2
    else (addr t, k) := by
  rw [frontEdge]

end

end ProverAsm.Bus.X64.BTree

end
