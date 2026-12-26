module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Bus.X64.LayoutOf.StableSort
public import ProverAsm.Bus.X64.BTree.Model

/-!
# `IntoIter<Vec<usize>, E>::dying_next`, by contract

`alloc::collections::btree::map::IntoIter::<Vec<usize>, E>::dying_next(&mut self)`, which hands out
the next entry of a `Form` (`BTreeMap<Vec<usize>, E>`) consumed by value, as the pinned `x86v3clmul`
tier compiles it: RDI the result's 24 bytes, RSI the iterator. It deallocates each node it leaves
for good, and at the end the nodes from the front up to the root. It reads only the nodes' links
(`parent` 0, `parent_idx` 536, `len` 538, `edges` 544), never a key or a value, so its contract is
on the tree's shape (`ShapeAt`, `FrontAt`): the `Node` tree of `LayoutTables/Contract.lean`
without `NodeAt`'s keys and values.

The iterator's layout, read off the pinned assembly: the front handle at 0 (32 bytes), the back
handle at 32, the remaining length at 64. A handle is a tag word (`0` none, `1` some), then either
a leaf edge (its node, its height `0`, its index) or the lazy root (`0`, the root, its height).
The result is a `Option<Handle<_, KV>>`: the node (`0` for none), its height, the key's index.

The tree's model is `BTree/Model.lean`'s, at this map's node geometry (`formGeom`), for the `Node`
tree (`BTree.BNode Node`): its statements here are that model's instances, by definition (the
recursive definitions are abbreviations) or by `headAt_iff` (`parent` at offset `0`). The front's
state (`Front`), the live blocks (`restBlocks`), one step (`Front.step`) and the rest are explained
there.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables

/-! ## The tree's shape -/

/-- The subtree's count of entries. -/
def count (n : Node) : Nat := n.entries.length

/-- A weave's length: its children's and its keys'. -/
private theorem weave_length_all {α : Type} :
    ∀ (cs : List (List α)) (ks : List α), (Node.weave cs ks).length = (cs.map List.length).sum + ks.length
  | c :: cs, k :: ks => by
    simp only [Node.weave, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    rw [weave_length_all cs ks]
    omega
  | [], ks => by simp [Node.weave]
  | c :: cs, [] => by simp [Node.weave, List.length_flatten]

/-- **A `Form`'s node as the model's** (`BTree.BNode`): its address, its key count, its children and
its count of entries. -/
instance instBNodeNode : BTree.BNode Node where
  addr := Node.addr
  len n := match n with | .mk _ keys _ => keys.length
  edges n := match n with | .mk _ _ edges => edges
  count := count
  sizeOf_lt := by
    rintro ⟨a, keys, edges⟩ c hc
    have := List.sizeOf_lt_of_mem (show c ∈ edges from hc)
    simp only [Node.mk.sizeOf_spec]
    omega
  count_eq := by
    rintro ⟨a, keys, edges⟩
    show (Node.mk a keys edges).entries.length = (edges.map count).sum + keys.length
    rw [Node.entries, weave_length_all]
    simp [List.map_map, Function.comp_def]
    rfl

@[simp] theorem bnode_count (n : Node) : BTree.BNode.count n = count n := rfl

@[simp] theorem bnode_addr (n : Node) : BTree.BNode.addr n = n.addr := rfl

@[simp] theorem bnode_len (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) : BTree.BNode.len (Node.mk a keys edges) = keys.length := rfl

@[simp] theorem bnode_edges (a : BitVec 64) (keys : List (Buf × List Nat × LeanVM.Parameters.E))
    (edges : List Node) : BTree.BNode.edges (Node.mk a keys edges) = edges := rfl

/-- **A `Form`'s node geometry** (`LeafNode<Vec<usize>, E>`, `InternalNode<Vec<usize>, E>`):
`parent` 0, `parent_idx` 536, `len` 538, `edges` 544; a leaf 544 bytes, an internal node 640. -/
def formGeom : BTree.NodeGeom where
  parent := 0
  parentIdx := 536
  len := 538
  edges := 544
  leafSize := 544
  internalSize := 640
  parent_le := by decide
  parentIdx_le := by decide
  len_le := by decide
  leaf_le := by decide
  edges_le := by decide

export BTree (pick)

/-- **The handle of the subtree's entry `k`** (`BTree.kvAt`). -/
abbrev kvAt (n : Node) (h k : Nat) : BitVec 64 × Nat × Nat := BTree.kvAt n h k

/-- **The leaf edge after `k` of the subtree's entries** (`BTree.frontEdge`). -/
abbrev frontEdge (n : Node) (k : Nat) : BitVec 64 × Nat := BTree.frontEdge n k

/-- A node's links at `a`, its parent `par` (its address and the edge's index, none for the
root): at most eleven keys, `len`, `parent` (`0` at the root) and, below the root, `parent_idx`. -/
def HeadAt (d : DataMem) (par : Option (BitVec 64 × Nat)) (a : BitVec 64) (len : Nat) : Prop :=
  len ≤ 11 ∧ WordAt d (off a 538) 2 len ∧
    match par with
    | none => UsizeAt d a 0
    | some (p, j) => UsizeAt d a p.toNat ∧ WordAt d (off a 536) 2 j

/-- `HeadAt` is the model's at `formGeom`. -/
theorem headAt_iff {d : DataMem} {par : Option (BitVec 64 × Nat)} {a : BitVec 64} {len : Nat} :
    HeadAt d par a len ↔ BTree.HeadAt formGeom d par a len := by
  have h0 : off a formGeom.parent = a := by simp [formGeom]
  unfold HeadAt BTree.HeadAt
  rw [h0]
  rfl

/-- **The subtree's shape** at height `h`, its parent `par` (`BTree.ShapeAt`). -/
abbrev ShapeAt (d : DataMem) (h : Nat) (par : Option (BitVec 64 × Nat)) (n : Node) : Prop :=
  BTree.ShapeAt formGeom d h par n

/-- **The subtree's live shape after `k` of its entries** (`BTree.FrontAt`). -/
abbrev FrontAt (d : DataMem) (h : Nat) (par : Option (BitVec 64 × Nat)) (n : Node) (k : Nat) :
    Prop :=
  BTree.FrontAt formGeom d h par n k

/-- The subtree's nodes' blocks (not its keys' buffers). -/
abbrev nodeBlocks (n : Node) : List (BitVec 64 × Nat) := BTree.nodeBlocks formGeom n

/-- The blocks still live after `k` of the subtree's entries. -/
noncomputable abbrev restBlocks (n : Node) (k : Nat) : List (BitVec 64 × Nat) :=
  BTree.restBlocks formGeom n k

/-- The blocks of the front's path's nodes after `k` of the subtree's entries, leaf first. -/
abbrev pathBlocks (n : Node) (k : Nat) : List (BitVec 64 × Nat) :=
  BTree.pathBlocks formGeom n k

/-- The blocks of the nodes the front climbs out of on its way to the next entry. -/
abbrev climbed (n : Node) (k : Nat) : List (BitVec 64 × Nat) :=
  BTree.climbed formGeom n k

/-! ## The iterator -/

/-- The iterator's front (`BTree.Front`). -/
abbrev Front := BTree.Front Node

/-- The blocks of the tree still live. -/
noncomputable abbrev Front.blocks (fr : Front) : List (BitVec 64 × Nat) :=
  BTree.Front.blocks formGeom fr

/-- **The iterator at `it` in the state `fr`**: its front handle, its length (the entries left)
and the tree's live shape. The back handle (32 to 64) is not read. -/
def IterAt (d : DataMem) (it : BitVec 64) : Front → Prop
  | .taken => UsizeAt d it 0 ∧ UsizeAt d (off it 64) 0
  | .root n h => UsizeAt d it 1 ∧ UsizeAt d (off it 8) 0 ∧ UsizeAt d (off it 16) n.addr.toNat ∧
      UsizeAt d (off it 24) h ∧ UsizeAt d (off it 64) (count n) ∧ FrontAt d h none n 0
  | .edge n h k => k ≤ count n ∧ UsizeAt d it 1 ∧ UsizeAt d (off it 8) (frontEdge n k).1.toNat ∧
      UsizeAt d (off it 16) 0 ∧ UsizeAt d (off it 24) (frontEdge n k).2 ∧
      UsizeAt d (off it 64) (count n - k) ∧ FrontAt d h none n k

/-- **One step** (`BTree.Front.step`). -/
noncomputable abbrev Front.step (fr : Front) :
    Front × Option (BitVec 64 × Nat × Nat) × List (BitVec 64 × Nat) :=
  BTree.Front.step formGeom fr

/-- The result at `out`: none (a null node), or a handle's node, height and index. -/
def HandleAt (d : DataMem) (out : BitVec 64) : Option (BitVec 64 × Nat × Nat) → Prop
  | none => UsizeAt d out 0
  | some (a, h, i) => UsizeAt d out a.toNat ∧ UsizeAt d (off out 8) h ∧ UsizeAt d (off out 16) i

/-! ## The contract -/

/-- `<IntoIter<Vec<usize>, verifier::field::E>>::dying_next`. -/
def dyingNextLabel : Label :=
  "_RNvMsz_NtNtNtCsgFX3jaOk65H_5alloc11collections5btree3mapINtB5_8IntoIterINtNtBb_3vec3VecjENtNtCs2L9M1WNSt1a_8verifier5field1EE10dying_nextB1t_"

/-- `dying_next`'s entry, with the runtime at `σ` and `S` bytes of stack: the result's 24 bytes at
RDI, the iterator's 72 at RSI in the state `fr`; the tree's live nodes live blocks; the three apart,
off the stack, none the runtime's; `free`'s GOT slot; the direction flag clear. -/
def DyingNextPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (fr : Front)
    (m : MachineData) : Prop :=
  let out := reg m .rdi; let it := reg m .rsi
  RtPre rt S σ m ∧ Mapped m.dmem it 72 ∧ Mapped m.dmem out 24 ∧ IterAt m.dmem it fr ∧
    (∀ b ∈ fr.blocks, b ∈ σ.live) ∧ Regions σ m S ((it, 72) :: (out, 24) :: fr.blocks) ∧
    SlotsOwn σ S [(it, 72), (out, 24)] ["free"] m ∧ m.df = false

/-- `dying_next`'s return, after `fr.step`: memory changes only in the front handle, the length,
the result and the blocks deallocated, which are no longer live (in order, as `free` takes them);
the runtime takes none of the iterator or the result; the iterator in the next state, the result
the step's handle; the direction flag clear; the hole left alone (`HoleKept`: `free` maps no byte of the hole).
The blocks it gives back may be gone from memory (`RtPostGive`). -/
def DyingNextPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (fr : Front)
    (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let it := reg m .rsi; let s := fr.step
  ∃ σ' : RtState,
    NativeRustcX64.Sym.Cfg.RtPostGive rt S σ σ' (fun p ↦ InRange it 32 p ∨ InRange (off it 64) 8 p ∨
      InRange out 24 p ∨ ∃ b ∈ s.2.2, InRange b.1 b.2 p)
      (fun p ↦ ∃ b ∈ s.2.2, InRange b.1 b.2 p) m m' ∧
    (∀ p, InRange it 72 p ∨ InRange out 24 p → ¬ σ'.own p) ∧
    σ'.live = s.2.2.foldl List.erase σ.live ∧ IterAt m'.dmem it s.1 ∧ HandleAt m'.dmem out s.2.1 ∧
    m'.df = false ∧ HoleKept m m'

/-- **`dying_next`'s contract**: it always returns (it calls no stop entry). -/
def DyingNextSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ fr, Spec (Kraken.label! dyingNextLabel) (DyingNextPre rt S σ fr) (DyingNextPost rt S σ fr)

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
