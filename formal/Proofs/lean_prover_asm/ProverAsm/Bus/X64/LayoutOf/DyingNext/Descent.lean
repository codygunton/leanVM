module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Live
public import ProverAsm.Bus.X64.BTree.Descent

/-!
# A B-tree's descents and climbs, in its entry's memory

The parts of the front's path that a walk over a tree's links uses, apart from any function's code:
the front's situation (`Sit`), the path's `j`th node (`stepAt`), `path_split`'s parts (`Split`), the
blocks freed so far (`freedTo`, `Live`). A descent's node (`NodeD`) or edge word (`SlotD`) leads to
the target leaf edge in `r` loads from it (`nodeD_succ`, `nodeD_zero`, `slot_next`, `slot_node`). A
path's links (`chain_get`), its nodes' sizes (`path_size`), a node's place in it (`idxOf_getElem`).
Shared by `dying_next` and the drop of a `Form` (`drop_glue::<[Form]>`), which inlines it. The
model's definitions and lemmas (`BTree/Descent.lean`) at `formGeom`, for the `Node` tree: `stepAt`,
`Split`, `freedTo`, `NodeD` and `SlotD` are theirs by definition (`split_eq`, ...).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Runtime (WordAt)

/-! ## The path's parts -/

export BTree (Sit Live idxOf_getElem split_get)

/-- The path's `j`th node. -/
def stepAt (n : Node) (k j : Nat) : Step := (path n k).getD j ⟨0, 0, 0, 0⟩

/-- `path_split`'s parts: the nodes `pre` the front climbs out of, the entry's node `s`. -/
def Split (d : DataMem) (n : Node) (h k : Nat) (pre : List Step) (s : Step) (post : List Step) :
    Prop :=
  path n k = pre ++ s :: post ∧ (∀ x ∈ pre, x.len ≤ x.idx) ∧ s.idx < s.len ∧
    kvAt n h k = (s.addr, pre.length, s.idx) ∧ climbed n k = pre.map Step.blk ∧
    (pre = [] → frontEdge n (k + 1) = (s.addr, s.idx + 1)) ∧
    (pre ≠ [] → ∃ c : Node, UsizeAt d (off s.addr (544 + 8 * (s.idx + 1))) c.addr.toNat ∧
      ShapeAt d (pre.length - 1) (some (s.addr, s.idx + 1)) c ∧
      frontEdge n (k + 1) = frontEdge c 0 ∧ ∀ b ∈ nodeBlocks c, b ∈ restBlocks n (k + 1))

/-- The first `j` of the path's blocks. -/
def freedTo (n : Node) (k j : Nat) : List (BitVec 64 × Nat) := ((path n k).take j).map Step.blk

/-- **A descent's node** at `a`: its subtree's first leaf edge is `tgt`, at height `r`; its blocks
live and not freed. -/
def NodeD (D : DataMem) (bs F : List (BitVec 64 × Nat)) (tgt : BitVec 64 × Nat) (r : Nat)
    (a : BitVec 64) : Prop :=
  ∃ c par, c.addr = a ∧ ShapeAt D r par c ∧ frontEdge c 0 = tgt ∧ ∀ b ∈ nodeBlocks c, Live bs F b

/-- **A descent's edge word** at `a`, in a block live and not freed: it holds a node `NodeD` at
height `r - 1`. -/
def SlotD (D : DataMem) (bs F : List (BitVec 64 × Nat)) (tgt : BitVec 64 × Nat) (r : Nat)
    (a : BitVec 64) : Prop :=
  0 < r ∧ (∃ b, Live bs F b ∧ ∃ o, o + 8 ≤ b.2 ∧ a = b.1 + BitVec.ofNat 64 o) ∧
    ∃ c par, UsizeAt D a c.addr.toNat ∧ ShapeAt D (r - 1) par c ∧ frontEdge c 0 = tgt ∧
      ∀ b ∈ nodeBlocks c, Live bs F b

theorem stepAt_eq_model (n : Node) (k j : Nat) : stepAt n k j = BTree.stepAt formGeom n k j := rfl

theorem split_eq (d : DataMem) (n : Node) (h k : Nat) (pre : List Step) (s : Step)
    (post : List Step) : Split d n h k pre s post = BTree.Split formGeom d n h k pre s post := rfl

theorem freedTo_eq (n : Node) (k j : Nat) : freedTo n k j = BTree.freedTo formGeom n k j := rfl

theorem nodeD_eq (D : DataMem) (bs F : List (BitVec 64 × Nat)) (tgt : BitVec 64 × Nat) (r : Nat)
    (a : BitVec 64) : NodeD D bs F tgt r a = BTree.NodeD (T := Node) formGeom D bs F tgt r a := rfl

theorem slotD_eq (D : DataMem) (bs F : List (BitVec 64 × Nat)) (tgt : BitVec 64 × Nat) (r : Nat)
    (a : BitVec 64) : SlotD D bs F tgt r a = BTree.SlotD (T := Node) formGeom D bs F tgt r a := rfl

/-! ## Links along a list -/

/-- **A node's links in a chain**: its parent the next node, at the edge the path takes from it; the
last node's parent `par`; an edge at most the key count; each node above the first internal. -/
theorem chain_get {d : DataMem} : ∀ {par : Option (BitVec 64 × Nat)} {L : List Step},
    Chain d par L → ∀ j (hj : j < L.length),
    HeadAt d (if h : j + 1 < L.length then some (L[j + 1].addr, L[j + 1].idx) else par)
      L[j].addr L[j].len ∧ L[j].idx ≤ L[j].len ∧ ∀ h : j + 1 < L.length, L[j + 1].size = 640 :=
  fun hc j hj => (BTree.chain_get hc j hj).imp_left headAt_iff.mpr

theorem stepAt_eq {n : Node} {k j : Nat} (hj : j < (path n k).length) :
    stepAt n k j = (path n k)[j] :=
  BTree.stepAt_eq (T := Node) (G := formGeom) hj

/-- A path's node is at least 544 bytes. -/
theorem path_size : ∀ (n : Node) (k : Nat), ∀ x ∈ path n k, 544 ≤ x.size :=
  fun n k => BTree.path_size (T := Node) (G := formGeom) n k

/-! ## The path's split -/

theorem split_len {n : Node} {h kk : Nat} {D : DataMem} {pre post : List Step} {s : Step}
    (hsp : Split D n h kk pre s post) : (path n kk).length = pre.length + 1 + post.length :=
  BTree.split_len (T := Node) (G := formGeom) hsp

theorem freedTo_pre {n : Node} {k : Nat} {pre post : List Step} {s : Step}
    (h : path n k = pre ++ s :: post) : freedTo n k pre.length = pre.map Step.blk :=
  BTree.freedTo_pre (T := Node) (G := formGeom) h

theorem stepAt_pre {n : Node} {k : Nat} {pre post : List Step} {s : Step}
    (h : path n k = pre ++ s :: post) : stepAt n k pre.length = s :=
  BTree.stepAt_pre (T := Node) (G := formGeom) h

/-- **The front edge's leaf**: the path's node `0`, a leaf of 544 bytes, its key count a word at 538
and at most eleven; the split: an entry after the edge is the leaf's, else the front climbs. -/
theorem leaf_facts {d : DataMem} {n : Node} {h kk : Nat} (hF : FrontAt d h none n kk)
    {pre : List Step} {s : Step} {post : List Step} (hsp : Split d n h kk pre s post) :
    (stepAt n kk 0).addr = (frontEdge n kk).1 ∧ (stepAt n kk 0).idx = (frontEdge n kk).2 ∧
      (stepAt n kk 0).size = 544 ∧ (stepAt n kk 0).len ≤ 11 ∧
      WordAt d (off (stepAt n kk 0).addr 538) 2 (stepAt n kk 0).len ∧
      ((stepAt n kk 0).idx < (stepAt n kk 0).len → pre = [] ∧ s = stepAt n kk 0) ∧
      ((stepAt n kk 0).len ≤ (stepAt n kk 0).idx → pre ≠ []) :=
  BTree.leaf_facts (T := Node) (G := formGeom) hF hsp

/-! ## Descents' nodes -/

section
variable {D : DataMem} {bs F : List (BitVec 64 × Nat)} {tgt : BitVec 64 × Nat}

/-- **A step down** from a descent's node at height `r + 1`: its block (640 bytes) is live, its first
child's address at 544, a descent's node at height `r`, whose block is live, of 640 bytes above a
leaf. -/
theorem nodeD_succ {r : Nat} {a : BitVec 64} (h : NodeD D bs F tgt (r + 1) a) :
    Live bs F (a, 640) ∧ ∃ a', UsizeAt D (off a 544) a'.toNat ∧ NodeD D bs F tgt r a' ∧
      Live bs F (a', if r = 0 then 544 else 640) :=
  BTree.nodeD_succ (T := Node) (G := formGeom) h

/-- **At height `0`** the node is the leaf of the target edge, at its first edge. -/
theorem nodeD_zero {a : BitVec 64} (h : NodeD D bs F tgt 0 a) : tgt = (a, 0) ∧ Live bs F (a, 544) :=
  BTree.nodeD_zero (T := Node) (G := formGeom) h

/-- A descent's node in agreeing memory is one. -/
theorem nodeD_mono {bs' F' : List (BitVec 64 × Nat)} (hL : ∀ b, Live bs F b → Live bs' F' b)
    {r : Nat} {a : BitVec 64} (h : NodeD D bs F tgt r a) : NodeD D bs' F' tgt r a :=
  BTree.nodeD_mono (T := Node) (G := formGeom) hL h

/-- **A descent's node above a leaf** holds, at 544, the edge word of the next step. -/
theorem slot_next {r : Nat} {a : BitVec 64} (h : NodeD D bs F tgt (r + 1) a) :
    SlotD D bs F tgt (r + 1) (a + BitVec.ofNat 64 544) :=
  BTree.slot_next (T := Node) (G := formGeom) h

/-- **An edge word's node** is a descent's node, one step down. -/
theorem slot_node {r : Nat} {a : BitVec 64} (h : SlotD D bs F tgt (r + 1) a) :
    ∃ c : Node, UsizeAt D a c.addr.toNat ∧ NodeD D bs F tgt r c.addr ∧
      ∃ b, Live bs F b ∧ ∃ o, o + 8 ≤ b.2 ∧ a = b.1 + BitVec.ofNat 64 o :=
  BTree.slot_node (T := Node) (G := formGeom) h

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
