module

public import ProverX64V3Clmul.Shim.ProgramNew.Iface
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Keys
public import ProverAsm.Bus.X64.BTree.Model

/-!
# `Program::new`'s block maps as the generic B-tree

The collect loop (`.LBB188_227` to `.LBB188_309`) consumes a block's `BTreeMap<u64, Vec<u16>>` by
value through an inline `IntoIter::dying_next`, whose model is `BTree/Model.lean`'s. Here the map's
nodes (`PNode`, `Iface.lean`) are that model's (`BTree.BNode PNode`) at `Program::new`'s node
geometry (`progGeom`: `parent` 0, `parent_idx` 360, `len` 362, `edges` 368; a leaf 368 bytes, an
internal node 464), and `PShape` gives the model's shape (`shapeAt_of_pshape`).

The loop moves the entries out in key order (`PNode.entries`, woven as `Node.weave` weaves): the
entry `k` is at its index in the node `kvAt` names (`val_at`). A tree's blocks are its nodes' and
its values' buffers', up to order (`blocks_perm`).
-/

@[expose] public section

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Model.End
open ProverAsm.Bus.X64
open ProverAsm.Bus.X64.LayoutTables (Node.weave)
open ProverAsm.Bus.X64.LayoutOf.DropForms (weave_getElem? weave_perm)

/-! ## The node -/

namespace PNode

/-- The node's entries: each key, its `Vec<u16>`'s capacity, buffer and length. -/
def vals : PNode → List (Nat × Nat × Nat × Nat)
  | .mk _ v _ => v

/-- The node's children. -/
def edges : PNode → List PNode
  | .mk _ _ e => e

theorem count_mk (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (edges : List PNode) :
    (PNode.mk a vals edges).count = (edges.map PNode.count).sum + vals.length := by
  rw [PNode.count, Nat.add_comm]
  congr 2
  simp

/-- The subtree's entries in key order. -/
def entries : PNode → List (Nat × Nat × Nat × Nat)
  | .mk _ vals edges => Node.weave (edges.attach.map fun ⟨c, _⟩ ↦ c.entries) vals

theorem entries_mk (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (edges : List PNode) :
    (PNode.mk a vals edges).entries = Node.weave (edges.map PNode.entries) vals := by
  rw [PNode.entries]
  congr 1
  simp

theorem blocks_mk (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (edges : List PNode) :
    (PNode.mk a vals edges).blocks = (a, if edges = [] then 368 else 464) ::
      (vals.flatMap (fun v ↦ vecBlock 2 v.2.1 v.2.2.1) ++ edges.flatMap PNode.blocks) := by
  rw [PNode.blocks]
  have he : edges.isEmpty = decide (edges = []) := by cases edges <;> rfl
  simp [he, List.flatMap_def]

end PNode

/-- **A block map's node as the model's**: its address, its key count, its children and its
subtree's count of entries. -/
instance instBNodePNode : BTree.BNode PNode where
  addr := PNode.addr
  len t := t.vals.length
  edges := PNode.edges
  count := PNode.count
  sizeOf_lt := by
    rintro ⟨a, vals, edges⟩ c hc
    have := List.sizeOf_lt_of_mem (show c ∈ edges from hc)
    simp only [PNode.mk.sizeOf_spec]
    omega
  count_eq := by
    rintro ⟨a, vals, edges⟩
    exact PNode.count_mk a vals edges

@[simp] theorem bnode_count (t : PNode) : BTree.BNode.count t = t.count := rfl

@[simp] theorem bnode_addr (t : PNode) : BTree.BNode.addr t = t.addr := rfl

@[simp] theorem bnode_len (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (edges : List PNode) :
    BTree.BNode.len (PNode.mk a vals edges) = vals.length := rfl

@[simp] theorem bnode_edges (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (edges : List PNode) :
    BTree.BNode.edges (PNode.mk a vals edges) = edges := rfl

@[simp] theorem pnode_addr_mk (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (edges : List PNode) :
    (PNode.mk a vals edges).addr = a := rfl

/-- **`Program::new`'s node geometry** (`LeafNode<u64, Vec<u16>>`, `InternalNode<u64, Vec<u16>>`):
`parent` 0, `parent_idx` 360, `len` 362, `edges` 368; a leaf 368 bytes, an internal node 464. -/
def progGeom : BTree.NodeGeom where
  parent := 0
  parentIdx := 360
  len := 362
  edges := 368
  leafSize := 368
  internalSize := 464
  parent_le := by decide
  parentIdx_le := by decide
  len_le := by decide
  leaf_le := by decide
  edges_le := by decide

theorem size_mk (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (edges : List PNode) :
    BTree.size progGeom (PNode.mk a vals edges) = if edges = [] then 368 else 464 := rfl

theorem nodeBlocks_mk (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (edges : List PNode) :
    BTree.nodeBlocks progGeom (PNode.mk a vals edges) =
      (a, if edges = [] then 368 else 464) :: edges.flatMap (BTree.nodeBlocks progGeom) :=
  BTree.nodeBlocks_unfold progGeom (PNode.mk a vals edges)

theorem kvAt_mk (a : BitVec 64) (vals : List (Nat × Nat × Nat × Nat)) (edges : List PNode)
    (h k : Nat) :
    BTree.kvAt (PNode.mk a vals edges) h k =
      if hp : (LayoutOf.DyingNext.pick (edges.map PNode.count) k).1 < edges.length then
        if (LayoutOf.DyingNext.pick (edges.map PNode.count) k).2 <
            edges[(LayoutOf.DyingNext.pick (edges.map PNode.count) k).1].count then
          BTree.kvAt edges[(LayoutOf.DyingNext.pick (edges.map PNode.count) k).1] (h - 1)
            (LayoutOf.DyingNext.pick (edges.map PNode.count) k).2
        else (a, h, (LayoutOf.DyingNext.pick (edges.map PNode.count) k).1)
      else (a, h, k) :=
  BTree.kvAt_unfold (t := PNode.mk a vals edges) (h := h) (k := k)

/-! ## The shape -/

/-- **A block map's tree has the model's shape** at `progGeom`. -/
theorem shapeAt_of_pshape {d : DataMem} : ∀ (t : PNode) (h : Nat) (par : Option (BitVec 64 × Nat)),
    PShape d h par t → BTree.ShapeAt progGeom d h par t
  | .mk a vals edges, h, par, hS => by
    rw [PShape.eq_def] at hS
    obtain ⟨h11, hlen, hpar, -, h0, hint⟩ := hS
    rw [BTree.shapeAt_unfold]
    simp only [bnode_addr, bnode_len, bnode_edges, pnode_addr_mk]
    refine ⟨⟨h11, hlen, ?_⟩, h0, fun hh => ⟨(hint hh).1, fun j hj =>
      ⟨((hint hh).2 j hj).1, shapeAt_of_pshape edges[j] (h - 1) (some (a, j)) ((hint hh).2 j hj).2⟩⟩⟩
    have h0 : off a progGeom.parent = a := by simp [progGeom]
    rw [h0]
    exact hpar
termination_by t => t
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [PNode.mk.sizeOf_spec]
  omega

/-! ## The entries -/

theorem weave_length_all {α : Type} :
    ∀ (cs : List (List α)) (ks : List α), (Node.weave cs ks).length = (cs.map List.length).sum + ks.length
  | c :: cs, k :: ks => by
    simp only [Node.weave, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    rw [weave_length_all cs ks]
    omega
  | [], ks => by simp [Node.weave]
  | c :: cs, [] => by simp [Node.weave, List.length_flatten]

/-- One entry per key of the subtree. -/
theorem entries_length : ∀ t : PNode, t.entries.length = t.count
  | .mk a vals edges => by
    rw [PNode.entries_mk, PNode.count_mk, weave_length_all, List.map_map]
    congr 2
    exact List.map_congr_left fun c hc => entries_length c
termination_by t => t
decreasing_by
  simp only [PNode.mk.sizeOf_spec]
  have := List.sizeOf_lt_of_mem hc
  omega

/-- An entry's value in memory: at index `i` of the node at `a`, the key at `8 + 8 i`, the
`Vec<u16>`'s capacity, buffer and length at `96 + 24 i`; its length within its capacity, below
`2^63`. -/
def ValAt (d : DataMem) (a : BitVec 64) (i : Nat) (v : Nat × Nat × Nat × Nat) : Prop :=
  UsizeAt d (off a (8 + 8 * i)) v.1 ∧ UsizeAt d (off a (96 + 24 * i)) v.2.1 ∧
    UsizeAt d (off a (104 + 24 * i)) v.2.2.1 ∧ UsizeAt d (off a (112 + 24 * i)) v.2.2.2 ∧
    v.2.2.2 ≤ v.2.1 ∧ v.2.1 < 2 ^ 63

/-- **The entry `k`** (counted from `0`) is at its index in the node `kvAt` names, a node of at most
eleven entries. -/
theorem val_at {d : DataMem} : ∀ (t : PNode) (h : Nat) (par : Option (BitVec 64 × Nat)) (k : Nat),
    PShape d h par t → k < t.count →
    ∃ v, t.entries[k]? = some v ∧ (BTree.kvAt t h k).2.2 < 11 ∧
      ValAt d (BTree.kvAt t h k).1 (BTree.kvAt t h k).2.2 v
  | .mk a vals edges, h, par, k, hS, hk => by
    rw [PShape.eq_def] at hS
    obtain ⟨h11, -, -, hvals, h0, hint⟩ := hS
    rw [kvAt_mk, PNode.entries_mk]
    by_cases he : edges = []
    · subst he
      rw [PNode.count_mk] at hk
      simp only [List.map_nil, List.sum_nil, Nat.zero_add] at hk
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte, List.map_nil, Node.weave]
      exact ⟨vals[k], by simp [hk], by omega, hvals k hk⟩
    · have hh : 0 < h := by
        rcases Nat.eq_zero_or_pos h with h0' | h0'
        · exact absurd (h0 h0') he
        · exact h0'
      obtain ⟨hlen, hj⟩ := hint hh
      have hne : edges.map PNode.count ≠ [] := by simpa using he
      have hcnt := hk
      rw [PNode.count_mk] at hcnt
      have ht0 := (LayoutOf.DyingNext.lt_total_iff hne k).mp (by rw [List.length_map]; omega)
      have hp0 := LayoutOf.DyingNext.pick_lt hne k
      have hcs : (edges.map PNode.entries).map List.length = edges.map PNode.count := by
        simp only [List.map_map]
        exact List.map_congr_left fun c _ => entries_length c
      rw [weave_getElem? _ _ k (by simp [hlen]), hcs]
      rcases hpk : LayoutOf.DyingNext.pick (edges.map PNode.count) k with ⟨i, r⟩
      have hp : i < edges.length := by simpa only [hpk, List.length_map] using hp0
      have ht : r < edges[i].count ∨ i + 1 < edges.length := by
        have hg : (edges.map PNode.count).getD i 0 = edges[i].count := by simp [hp]
        simpa only [hpk, hg, List.length_map] using ht0
      have hgd : (edges.map PNode.entries).getD i [] = edges[i].entries := by simp [hp]
      simp only [hp, ↓reduceDIte, hgd, entries_length]
      by_cases hr : r < edges[i].count
      · simp only [hr, ↓reduceIte]
        exact val_at edges[i] (h - 1) (some (a, i)) r (hj i hp).2 hr
      · simp only [hr, ↓reduceIte]
        have hi : i < vals.length := by omega
        exact ⟨vals[i], by simp [hi], by omega, hvals i hi⟩
termination_by t => t
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [PNode.mk.sizeOf_spec]
  omega

/-! ## The blocks -/

/-- An entry's `Vec<u16>`'s buffer. -/
def valBlock (v : Nat × Nat × Nat × Nat) : List HeapBlock := vecBlock 2 v.2.1 v.2.2.1

/-- **A tree's blocks**: its nodes' and its entries' buffers', up to order. -/
theorem blocks_perm : ∀ t : PNode,
    t.blocks.Perm (BTree.nodeBlocks progGeom t ++ t.entries.flatMap valBlock)
  | .mk a vals edges => by
    have ih : (edges.flatMap PNode.blocks).Perm
        (edges.flatMap fun c ↦ BTree.nodeBlocks progGeom c ++ c.entries.flatMap valBlock) :=
      List.Perm.flatMap_left _ fun c hc => blocks_perm c
    have hw := (weave_perm (edges.map PNode.entries) vals).flatMap_right valBlock
    rw [PNode.blocks_mk, nodeBlocks_mk, PNode.entries_mk, List.cons_append]
    refine List.Perm.cons _ ((List.Perm.append_left _ ih).trans ?_)
    refine List.Perm.trans ?_ (List.Perm.append_left _ hw.symm)
    rw [List.perm_iff_count]
    intro x
    simp [valBlock, List.count_append, List.count_flatMap, List.sum_map_add, Function.comp_def]
    omega
termination_by t => t
decreasing_by
  simp only [PNode.mk.sizeOf_spec]
  have := List.sizeOf_lt_of_mem hc
  omega

end ProverX64V3Clmul.Shim.ProgramNew

end
