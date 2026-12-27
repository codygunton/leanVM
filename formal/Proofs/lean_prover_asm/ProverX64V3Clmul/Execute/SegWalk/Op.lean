module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Execute.ErrConsts
public import ProverAsm.Model.Execute.Emit
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Shim.Spec
public import ProverX64V3Clmul.Execute.SegWalk.PlaceValueTables

/-!
# A segment's tables of rows (x86-64)

`RowTableAt`: a table of the `RowSet` in a segment's frame, a `Vec` of chunks of `2 ^ 14` rows, with its blocks (`rowBlocks`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem Segment)

@[expose] public section

/-! ## The rows -/

/-- Table `t`'s row bytes: `Srow` 16, `Krow` 176, the others 24. -/
def rowBytes : Nat → Nat
  | 2 => 16
  | 5 => 176
  | _ => 24

/-- A chunk's rows: the handlers allocate a chunk of `2^14` rows when the count is a multiple of
it. -/
abbrev chunkRows : Nat := 16384

/-- A table of rows: the chunks' `Vec` (`outer`), each chunk's header and length, the rows'
count. -/
structure RowTable where
  outer : VecHdr
  chunks : List (VecHdr × Nat)
  count : Nat

/-- A table's blocks: the chunks' `Vec`'s, each chunk's. -/
def RowTable.blocks (t : Nat) (x : RowTable) : List Region :=
  x.outer.block 24 ++ x.chunks.flatMap fun ch ↦ ch.1.block (rowBytes t)

/-- **Table `t` at `a`**: the chunks' `Vec`, each chunk a `Vec` in it of `2^14` rows' capacity,
all full but the last, the count at `24` the rows' number. -/
structure RowTableAt (d : DataMem) (a : BitVec 64) (x : RowTable) : Prop where
  outer : VecHdrAt d a x.outer x.chunks.length
  chunks : ∀ i (hi : i < x.chunks.length),
    VecHdrAt d (x.outer.ptr + BitVec.ofNat 64 (24 * i)) x.chunks[i].1 x.chunks[i].2
  count : WordAt d (a + 24#64) 8 x.count
  caps : ∀ i (hi : i < x.chunks.length), x.chunks[i].1.cap.toNat = chunkRows
  lens : ∀ i (hi : i < x.chunks.length), x.chunks[i].2 = min chunkRows (x.count - chunkRows * i)
  nChunks : x.chunks.length = (x.count + chunkRows - 1) / chunkRows
  /-- The chunks' `Vec` below `2^63` bytes, as `RawVec` keeps it. -/
  cap : 24 * x.outer.cap.toNat < 2 ^ 63

/-- The six tables' blocks. -/
def rowBlocks (rs : Nat → RowTable) : List Region :=
  (List.range 6).flatMap fun t ↦ (rs t).blocks t

/-! ## What the rows hold -/

/-! ## The entry -/

/-! ## The exits -/

end

end ProverX64V3Clmul.Execute.SegWalk
