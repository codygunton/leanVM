module

public import ProverAsm.Model.End.Entry
public import ProverAsm.Model.Layout.LayoutOf
public import Bridge.ProverAsm.Statement.Commit.Layout

/-!
# What the drop of a `Layout` frees and reads

`drop_glue::<cpu::layout::Layout>` frees its three `Vec<Block>`s, each block's `Vec<Coord>` (a `sum` coordinate's own
`Vec<Coord>` first, recursively), then the placements' buffer. A drop passes only addresses to `free`, so the
`Layout`'s heap blocks are given here as the addresses its drop frees (`layoutFree`), read from memory, and the bytes
it reads to find them (`layoutReads`). Both `layout_of`'s contract (`Callees.LayoutBlocks`) and the drop's contract
(lane B's `LayoutDropSpec`) use them.

The layouts, from the pinned assembly: a `Vec` is `(cap, ptr, len)` and owns its buffer when its capacity is not `0`.
`Layout`: `push`, `pull`, `count` at `0`, `24`, `48`, a `Block` 40 bytes, its `Vec<Coord>` at `0`; the placements'
`Vec` at `72`. A `Coord` is 32 bytes, its tag a `u32` at `0`, `sum`'s `Vec<Coord>` at `8`.
-/

namespace ProverAsm.Contract.Bus.LayoutDrop

open NativeRustcX64 ProverAsm.Model.End
open ProverAsm.Statement.Commit (off)

@[expose] public section

/-- The `n` bytes from `a` lie within the `m` from `b`. -/
def Within (a : BitVec 64) (n : Nat) (b : BitVec 64) (m : Nat) : Prop :=
  b.toNat ≤ a.toNat ∧ a.toNat + n ≤ b.toNat + m

/-- Word `k` of the value at `a`, as an address. -/
def ptrOf (d : DataMem) (a : BitVec 64) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (fieldOf d a k)

/-- The `Vec` at `a`'s buffer, unless its capacity is `0`. -/
def vecFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  if fieldOf d a 0 = 0 then [] else [ptrOf d a 1]

mutual

/-- The addresses the drop of the `Coord` `c` at `a` frees: a `sum`'s coordinates' `Vec`'s. -/
def coordFree (d : DataMem) (a : BitVec 64) : ProverAsm.Model.Layout.Coord → List (BitVec 64)
  | .sum cs => coordsVecFree d (off a 8) cs
  | _ => []

/-- The addresses the drop of the `Vec<Coord>` at `v` holding `cs` frees: each coordinate's, then its buffer. -/
def coordsVecFree (d : DataMem) (v : BitVec 64) (cs : List ProverAsm.Model.Layout.Coord) : List (BitVec 64) :=
  coordsFree d (ptrOf d v 1) cs ++ vecFree d v

/-- The addresses the drops of the `Coord`s `cs` from `p`, 32 bytes apart, free. -/
def coordsFree (d : DataMem) (p : BitVec 64) : List ProverAsm.Model.Layout.Coord → List (BitVec 64)
  | [] => []
  | c :: cs => coordFree d p c ++ coordsFree d (off p 32) cs

end

mutual

/-- The bytes the drop of the `Coord` `c` at `a` reads in heap blocks: a `sum`'s coordinates'. -/
def coordReads (d : DataMem) (a : BitVec 64) : ProverAsm.Model.Layout.Coord → List HeapBlock
  | .sum cs => coordsVecReads d (off a 8) cs
  | _ => []

/-- The bytes the drop of the `Vec<Coord>` at `v` holding `cs` reads in heap blocks: its coordinates, then theirs. -/
def coordsVecReads (d : DataMem) (v : BitVec 64) (cs : List ProverAsm.Model.Layout.Coord) : List HeapBlock :=
  (if cs = [] then [] else [(ptrOf d v 1, 32 * cs.length)]) ++ coordsReads d (ptrOf d v 1) cs

/-- The bytes the drops of the `Coord`s `cs` from `p` read in heap blocks. -/
def coordsReads (d : DataMem) (p : BitVec 64) : List ProverAsm.Model.Layout.Coord → List HeapBlock
  | [] => []
  | c :: cs => coordReads d p c ++ coordsReads d (off p 32) cs

end

/-- The addresses the drops of the `Block`s `bs` from `p`, 40 bytes apart, free: each one's `Vec<Coord>`'s. -/
def blocksFree (d : DataMem) (p : BitVec 64) : List ProverAsm.Model.Layout.Block → List (BitVec 64)
  | [] => []
  | b :: bs => coordsVecFree d p b.coords ++ blocksFree d (off p 40) bs

/-- The bytes the drops of the `Block`s `bs` from `p` read in heap blocks. -/
def blocksReads (d : DataMem) (p : BitVec 64) : List ProverAsm.Model.Layout.Block → List HeapBlock
  | [] => []
  | b :: bs => coordsVecReads d p b.coords ++ blocksReads d (off p 40) bs

/-- The addresses the drop of the `Vec<Block>` at `v` holding `bs` frees: each block's, then its buffer. -/
def blocksVecFree (d : DataMem) (v : BitVec 64) (bs : List ProverAsm.Model.Layout.Block) : List (BitVec 64) :=
  blocksFree d (ptrOf d v 1) bs ++ vecFree d v

/-- The bytes the drop of the `Vec<Block>` at `v` holding `bs` reads in heap blocks: its blocks, then theirs. -/
def blocksVecReads (d : DataMem) (v : BitVec 64) (bs : List ProverAsm.Model.Layout.Block) : List HeapBlock :=
  (if bs = [] then [] else [(ptrOf d v 1, 40 * bs.length)]) ++ blocksReads d (ptrOf d v 1) bs

/-- **The addresses the drop of the `Layout` at `a` holding `L` frees**, in order: `push`'s, `pull`'s, `count`'s,
the placements' buffer. -/
def layoutFree (L : ProverAsm.Model.Layout.LayoutRs) (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  blocksVecFree d a L.push ++ blocksVecFree d (off a 24) L.pull ++ blocksVecFree d (off a 48) L.count ++
    vecFree d (off a 72)

/-- The bytes the drop of the `Layout` at `a` holding `L` reads in heap blocks. -/
def layoutReads (L : ProverAsm.Model.Layout.LayoutRs) (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  blocksVecReads d a L.push ++ blocksVecReads d (off a 24) L.pull ++ blocksVecReads d (off a 48) L.count

end

end ProverAsm.Contract.Bus.LayoutDrop
