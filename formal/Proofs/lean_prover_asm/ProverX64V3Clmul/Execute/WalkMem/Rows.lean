module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `walk`'s rows in memory (x86-64)

The `RowSet` (`trace.rs:201`) a walk pushes its rows on: six `Rows<_>` (`xor`, `mul`, `set`,
`deref`, `jump`, `keccak`, in memory at `0`, `32`, … in the order `rowBytes` gives their sizes),
each its chunks' `Vec<Vec<_>>` (chunks of `CHUNK = 16384` rows) and its row count. `RowSetAt` is
the shape (the headers, which an error's frees walk); the rows' bytes are the kit's (`Held`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The row sizes of the `RowSet`'s six `Rows<_>`, in memory order (each a `Rows` of 32 bytes:
its chunks' `Vec<Vec<_>>`, then its row count): 24, 24, `Srow`'s 16, 24, 24, `Krow`'s 176. -/
def rowBytes : List Nat := [24, 24, 16, 24, 24, 176]

/-- A `Rows<_>`'s chunks: the outer `Vec`'s header and each chunk's (`Vec<_>`, 24 bytes). -/
structure RowsHdr where
  outer : VecHdr
  chunks : List VecHdr

/-- The blocks a `Rows<_>` of rows of `size` bytes owns. -/
def RowsHdr.blocks (h : RowsHdr) (size : Nat) : List Region :=
  h.outer.block 24 ++ h.chunks.flatMap (·.block size)

/-- The blocks a `RowSet` owns. -/
def rowSetBlocks (rh : List RowsHdr) : List Region :=
  (rh.zip rowBytes).flatMap fun p ↦ p.1.blocks p.2

/-- **The `RowSet` at `a` has the shape `rh`** (192 bytes): six `Rows<_>`, the `j`th at `32 j`,
its chunks' `Vec` (`rh[j]`'s `outer`, of `rh[j].chunks.length` chunks), each chunk a `Vec` header
of its rows' size. The rows themselves are `MemWalkKit.Held`'s. -/
def RowSetAt (d : DataMem) (a : BitVec 64) (rh : List RowsHdr) : Prop :=
  rh.length = 6 ∧ ∀ j (hj : j < rh.length),
    VecHdrAt d (a + BitVec.ofNat 64 (32 * j)) rh[j].outer rh[j].chunks.length ∧
    ∀ i (hi : i < rh[j].chunks.length),
      ∃ n, VecHdrAt d (rh[j].outer.ptr + BitVec.ofNat 64 (24 * i)) rh[j].chunks[i] n

/-- A `Vec<Lanes>`'s element: 25 lanes of 8 bytes. -/
abbrev lanesBytes : Nat := 200

end

end ProverX64V3Clmul.Execute.WalkMem
