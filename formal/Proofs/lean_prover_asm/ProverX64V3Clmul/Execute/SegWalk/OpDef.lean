module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# A row table and its blocks (x86-64)

The declarations that `ProverX64V3Clmul.Execute.SegWalk.Op` states, without that module's other imports.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

@[expose] public section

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

/-- A fault's tag (`enum Fault`'s order), the `u32` at the fault's `0`. -/
def faultTag : ProverAsm.Model.Execute.Fault → Nat
  | .conflict .. => 0
  | .wildPointer .. => 1
  | .notInK .. => 2
  | .notAGPower .. => 3
  | .backSolveThroughZero => 4
  | .witness .. => 5
  | .outOfMemory => 6
  | .haltOutsideMain .. => 7
  | .stepLimit => 8
  | .keccakInput => 9

end

end ProverX64V3Clmul.Execute.SegWalk
