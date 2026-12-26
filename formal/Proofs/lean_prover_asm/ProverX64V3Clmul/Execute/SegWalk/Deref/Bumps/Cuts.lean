module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cuts

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `bumps`: the cuts

Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code` (the assembly's `.LBB520_*` in
parentheses), on `RowKit`'s frame (`RowKit.mkCut`): two of `RowKit.Bump`'s bumps, then
`RowKit`'s table `3` (`derefT`). The cell of each bump is ghost 30.

`bump(a2)` (`segments.rs:659`): `a2` in R12, `a2 + 1` in R14; the own tests read the 8-byte word
at `32(%rsp)` (ghost 34), whose low 32 bits alone are `a2` (`BumpsPre.a2W`); `a3` (ghost 38) at
`24(%rsp)` and `48(%rsp)`, in R8 from 8325; the count spilled to `64(%rsp)`.

| cut | directive | regions from 3 |
|---|---|---|
| `entry` | 8317 (`_1395`) | |
| `pageCut` | 8339, an own cell | the page's pointer in the page table (21, read-only) |
| `cellCut` | 8343 | the own cell (22) |
| `overRet` | 8355, after `Segment::over` | the overlay cell (23, RAX) |
| `pendCut` | 8366 (`_1404`), the pending count's room | |
| `pendStore` | 8369 | the pending count's slot (24) |
| `tag` | 8377, past `nbump`'s increment (`_1405`, 8375) | |

`bump(a3)`: `a3` in R8 and at `48(%rsp)`; the count spilled to `32(%rsp)`.

| cut | directive | regions from 3 |
|---|---|---|
| `entry2` | 8377 | |
| `pageCut2` | 8397, an own cell | 21, read-only |
| `cellCut2` | 8401 | 22 |
| `overRet2` | 8415, after `Segment::over` | 23 |
| `pendCut2` | 8426 (`_1414`) | |
| `pendStore2` | 8429 | 24 |
| `tag2` | 8436, past `nbump`'s increment (`_1415`, 8434): the drain's start | |

Then `row(3)` and the row's push (`derefT`) to the back edge 9534 (`_1545`). The bounds panic
(9665) and the allocation failure (10657, `.LBB520_1699`) are stop entries.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps

open ProverAsm.Runtime.X64.GrowOneCopies (drowGrowOneSym)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit (DT entryOf pageOf cellOf overOf pendOf pendSOf
  tagOf)

@[expose] public section

/-- A bump's cell (ghost 30). -/
def acS : Sym := .var 30

/-- The 8-byte word at `32(%rsp)` (ghost 34), its low 32 bits `a2`. -/
def a2wS : Sym := .var 34

/-- `a3` during `bump(a2)` (ghost 38). -/
def a3S : Sym := .var 38

/-- Where `bump(a2)` writes besides `RowKit.kitDirty`: its count's spill at `64(%rsp)`. -/
def dirty1 : List (Nat × Nat × Nat) := [(0, 72, 80)]

/-- Where `bump(a3)` writes besides `RowKit.kitDirty`: its count's spill at `32(%rsp)`. -/
def dirty2 : List (Nat × Nat × Nat) := [(0, 40, 48)]

/-- Where the drain and the row's push write besides `RowKit.kitDirty`: table `3`'s header and
count. -/
def tblDirty : List (Nat × Nat × Nat) := [(0, 1256, 1288)]

/-- A cell's page, `c / 2^16`, as the code forms it from the cell's register (`movl %r12d` or
`movl %r8d`). -/
def pageIdx : Sym := .bin .shr .W32 (.un .trunc .W32 acS) (.lit 16)

/-- The cell's offset in its page, `32 (c mod 2^16)` (`movzwl`). -/
def cellOffS : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 acS) (.lit 5)

/-! ## `bump(a2)` -/

/-- `bump(a2)`'s words: the word at `32(%rsp)`, `a3` at `24(%rsp)` and `48(%rsp)`. -/
def w1 : List Write := [⟨0, 40, 8, a2wS⟩, ⟨0, 32, 8, a3S⟩, ⟨0, 56, 8, a3S⟩]

/-- `a2`'s count, spilled to `64(%rsp)` for the row (ghost 90). -/
def cw1 : List Write := [⟨0, 72, 8, .var 90⟩]

/-- `.LBB520_1395`, the entry: R12 `a2`, R14 `a2 + 1`; `over` returns to 8355. -/
def entry : Cut2 := entryOf dirty1 8317 [(.r12, acS), (.r14, RowKit.ac1S)] w1 8355

/-- `8339`, an own cell below the pages' count: RAX the page, R12 the cell, R8 `a3`; region 3 the
page's pointer's slot (ghost 21). -/
def pageCut : Cut2 :=
  pageOf dirty1 8339 [(.rax, pageIdx), (.r12, acS), (.rdi, .ptr 1 0), (.r8, a3S)] w1 pageIdx

/-- `8343`, an own cell: RAX its page (ghost 31), RCX its offset; region 3 the cell (ghost 22). -/
def cellCut : Cut2 :=
  cellOf dirty1 8343 [(.rax, .var 31), (.rcx, cellOffS), (.rdi, .ptr 1 0), (.r8, a3S)] w1
    cellOffS

/-- After `Segment::over` (8355): region 3 the overlay cell (ghost 23, RAX); `grow_one` of the
pending counts returns to 8366. -/
def overRet : Cut2 := overOf dirty1 8355 [(.rax, .ptr 3 0)] w1 8366

/-- The pending count's push (`.LBB520_1404`, 8366), its room there: RBX the length (ghost 36),
EBP `nbump` (ghost 37). -/
def pendCut : Cut2 :=
  pendOf dirty1 8366 [(.rbx, .var 36), (.rbp, .un (.zext .W8) .W32 (.var 37))] (w1 ++ cw1)

/-- The pending count's store (8369): RAX the pending counts' pointer (ghost 39), RDI the
segment; region 3 the count's slot (ghost 24). -/
def pendStore : Cut2 :=
  pendSOf dirty1 8369 [(.rbx, .var 36), (.rbp, .un (.zext .W8) .W32 (.var 37)),
    (.rax, .var 39), (.rdi, .ptr 1 0)] (w1 ++ cw1)

/-- `bump(a2)` done (8377): RDI the segment, R8 `a3`, `a3` at `48(%rsp)`. -/
def tag : Cut2 := tagOf dirty1 8377 [(.rdi, .ptr 1 0), (.r8, a3S)] (⟨0, 56, 8, a3S⟩ :: cw1)

/-! ## `bump(a3)` -/

/-- `bump(a3)`'s word: `a3` at `48(%rsp)`. -/
def w2 : List Write := [⟨0, 56, 8, acS⟩]

/-- `a3`'s count, spilled to `32(%rsp)` for the row (ghost 90). -/
def cw2 : List Write := [⟨0, 40, 8, .var 90⟩]

/-- `bump(a3)`'s entry (8377): RDI the segment, R8 `a3`; `over` returns to 8415. -/
def entry2 : Cut2 := entryOf dirty2 8377 [(.rdi, .ptr 1 0), (.r8, acS)] w2 8415

/-- `8397`, an own cell below the pages' count. -/
def pageCut2 : Cut2 :=
  pageOf dirty2 8397 [(.rax, pageIdx), (.r8, acS), (.rdi, .ptr 1 0)] w2 pageIdx

/-- `8401`, an own cell. -/
def cellCut2 : Cut2 :=
  cellOf dirty2 8401 [(.rax, .var 31), (.rcx, cellOffS), (.rdi, .ptr 1 0)] w2 cellOffS

/-- After `Segment::over` (8415); `grow_one` returns to 8426. -/
def overRet2 : Cut2 := overOf dirty2 8415 [(.rax, .ptr 3 0)] w2 8426

/-- The pending count's push (`.LBB520_1414`, 8426): R14 the length, EBX `nbump`. -/
def pendCut2 : Cut2 :=
  pendOf dirty2 8426 [(.r14, .var 36), (.rbx, .un (.zext .W8) .W32 (.var 37))] (w2 ++ cw2)

/-- The pending count's store (8429): RAX the pending counts' pointer, RDX the segment. -/
def pendStore2 : Cut2 :=
  pendSOf dirty2 8429 [(.r14, .var 36), (.rbx, .un (.zext .W8) .W32 (.var 37)),
    (.rax, .var 39), (.rdx, .ptr 1 0)] (w2 ++ cw2)

/-! ## `row(3)` and the row's push -/

/-- The row's offset in its chunk, `24 len`, as `leaq (%r,%r,2)` and `(,·,8)` form it. -/
def rowOffS (x : Sym) : Sym := mkBin .mul .W64 (RowKit.n3Of x) (.lit 8)

/-- **`Deref`'s table `3`.** The drain's registers: R13 the cursor, R14 the fixups' length, R12
its `12 len + 9`, EBX the count's place, EBP its cell; the push's: RBX the block, R13 the chunks'
count, R14 their pointer, R12 `3 n`, R13 the last chunk's header, RBX its length. -/
def derefT : DT where
  t := 3
  rb := 24
  off := 1248
  tag := 8436
  loop := 8471
  body := 8455
  grown := 8480
  drained := 8482
  mret := 8494
  pushed := 8502
  hdrS := 8506
  hdr := 8516
  row := 8521
  fin := 9534
  tagRegs := [(.rdx, .ptr 1 0), (.r14, .var 40)]
  lenS := .var 40
  cur := .r13
  fl := .r14
  n12 := .r12
  pl := .rbx
  ce := .rbp
  blk := .rbx
  n := .r13
  outer := .r14
  n3 := .r12
  last := .r13
  len := .rbx
  rowOff := rowOffS
  endRegs := [(.rbp, .bin .add .W32 (.un (.bytes 0 4) .W64 (.var 33)) (.lit 1))]
  chunksSym := RowKit.drowChunksSym
  rowGrowSym := drowGrowOneSym
  dirty := tblDirty
  flds := RowKit.drowFlds [160, 64, 32]

/-- `bump(a3)`'s end, the drain's start (8436): the count's word. -/
def tag2 : Cut2 := tagOf dirty2 derefT.tag derefT.tagRegs cw2

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(8326, 8329), (8328, 8334), (8331, 8352), (8333, 8352), (8338, 9665), (8351, 8375),
    (8363, 8366), (8384, 8387), (8386, 8392), (8389, 8412), (8391, 8412), (8396, 9665),
    (8411, 8434), (8423, 8426), (8448, 8482), (8453, 8471), (8470, 8482), (8476, 8455),
    (8480, 8455), (8485, 8489), (8488, 8511), (8495, 10657), (8499, 8502), (8518, 8521),
    (8540, 9532)]

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps
