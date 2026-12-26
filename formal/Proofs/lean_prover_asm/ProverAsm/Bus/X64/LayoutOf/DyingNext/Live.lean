module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Tree
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Bus.X64.BTree.Live

/-!
# `dying_next`'s model: the live blocks in memory

The tree's links are read in the entry's memory; at the return the live shape must hold in the
memory then, which agrees with the entry's on the live blocks (`Agree`): `shapeAt_congr`,
`frontAt_congr`. The live blocks are pairwise apart, so no two are equal and no two nodes share an
address (`nodup_of_apart`, `fst_inj`), and there are at most `2^64` of them (`length_le`); the
path's blocks are among them (`pathBlocks_subperm`). The blocks not freed are as at the entry
(`Keep`); a block's bytes are in its range (`inRange_off`, `inRange_nat`). The model's lemmas
(`BTree/Live.lean`) at `formGeom`.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement.Commit ProverAsm.Bus.X64.LayoutTables

/-! ## Blocks and ranges -/

export BTree (Keep inRange_nat inRange_off apart_of_mem Agree apart_symm PwApart PwApart.subperm
  PwApart.ne nodup_of_apart fst_inj length_le)

/-! ## Agreeing memory -/

variable {d d' : DataMem}

/-- **A node's links** in memory that agrees on its first 544 bytes. -/
theorem headAt_congr {par : Option (BitVec 64 × Nat)} {a : BitVec 64} {len : Nat}
    (h : HeadAt d par a len)
    (hag : ∀ i < 544, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    HeadAt d' par a len :=
  headAt_iff.mpr (BTree.headAt_congr (G := formGeom) (headAt_iff.mp h) hag)

/-- An edge's word of a node at `a` of `size` bytes with at most eleven keys. -/
theorem edge_congr {a : BitVec 64} {keys : List (Buf × List Nat × LeanVM.Parameters.E)}
    {edges : List Node} (hk : keys.length ≤ 11) (hlen : edges.length = keys.length + 1)
    (hag : ∀ i < Node.size edges,
      d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    {j : Nat} (hj : j < edges.length) {v : Nat} (h : UsizeAt d (off a (544 + 8 * j)) v) :
    UsizeAt d' (off a (544 + 8 * j)) v :=
  BTree.edge_congr (G := formGeom) (t := Node.mk a keys edges) hk hlen hag hj h

/-- A node's own block is at least 544 bytes. -/
theorem size_ge (edges : List Node) : 544 ≤ Node.size edges := by
  unfold Node.size; split <;> omega

/-- **A subtree's shape** in memory that agrees on its nodes. -/
theorem shapeAt_congr : ∀ (c : Node) {h : Nat} {par : Option (BitVec 64 × Nat)},
    ShapeAt d h par c → Agree (nodeBlocks c) d d' → ShapeAt d' h par c :=
  fun c _ _ hS hag => BTree.shapeAt_congr (G := formGeom) c hS hag

/-- **The live shape after `k` entries** in memory that agrees on the live blocks. -/
theorem frontAt_congr : ∀ (c : Node) {h k : Nat} {par : Option (BitVec 64 × Nat)},
    FrontAt d h par c k → Agree (restBlocks c k) d d' → FrontAt d' h par c k :=
  fun c _ _ _ hF hag => BTree.frontAt_congr (G := formGeom) c hF hag

/-! ## The path among the live blocks -/

/-- The path's blocks are among the live ones, each once. -/
theorem pathBlocks_subperm : ∀ (n : Node) (k : Nat), (pathBlocks n k).Subperm (restBlocks n k) :=
  fun n k => BTree.pathBlocks_subperm (G := formGeom) n k

/-- A node's blocks have positive sizes. -/
theorem nodeBlocks_pos : ∀ (c : Node), ∀ b ∈ nodeBlocks c, 0 < b.2 :=
  fun c => BTree.nodeBlocks_pos (G := formGeom) c

/-- The live blocks have positive sizes. -/
theorem restBlocks_pos : ∀ (c : Node) (k : Nat), ∀ b ∈ restBlocks c k, 0 < b.2 :=
  fun c k => BTree.restBlocks_pos (G := formGeom) c k

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
