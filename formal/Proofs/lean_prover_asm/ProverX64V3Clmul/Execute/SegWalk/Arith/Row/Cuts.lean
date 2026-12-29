module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the cuts

Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code` (the assembly's `.LBB520_*` in
parentheses), on `RowKit`'s frame (`RowKit.mkCut`): `bump`'s cuts from `RowKit.Bump.Cuts`'
constructors with `Xor`/`Mul`'s directives and registers, the drain and the row's push as two
instances of `RowKit`'s table (`mulT`, `xorT`). The code inlines `bump` with the cell `c` at
`48(%rsp)` and `96(%rsp)` and keeps the op's tag at `112(%rsp)` (ghost 32), which picks the table
after `bump`.

`bump(c)` (`segments.rs:659`), then `row(t)` (`segments.rs:689`) and the row's push:

| cut | directive | regions from 3 |
|---|---|---|
| `entry` | 9257 (`_1506`) | |
| `pageCut` | 9278, an own cell | the page's pointer in the page table (21, read-only) |
| `cellCut` | 9282 | the own cell (22) |
| `overRet` | 9352, after `Segment::over` | the overlay cell (23, RAX) |
| `pendCut` | 9363 (`_1522`), the pending count's room | |
| `pendStore` | 9366 | the pending count's slot (24) |
| `tag` | 9294 (`_1512`, `MUL`), 9374 (`_1523`, `XOR`): the drain's start | |
| `loop` | 9331 (`_1515`), 9411 (`_1526`): the drain's head | pending count `i` (25) |
| `grown` | 9340, 9420: after `grow_one<Fixup>` | pending count `i` |
| `body` | 9315 (`_1514`), 9395 (`_1525`): a fixup's store | pending count `i`, the fixup's slot (26) |
| `drained` | 9342 (`_1517`), 9421 (`_1528`) | |
| `mret` | 9433, 9485: after `malloc` | |
| `pushed` | 9441 (`_1533`), 9493 (`_1540`): the chunk's room | |
| `hdrS` | 9445, 9497 | the new chunk's header's slot (28) |
| `hdr` | 9455, 9507: the last chunk | its header (29) |
| `row` | 9460 (`_1536`), 9512 (`_1543`): the row's room | its header, the row's slot (35) |
| `fin` | 9534 (`_1545`), the back edge | |

The bounds panic (9665) and the allocation failure (10657, `.LBB520_1699`) are stop entries.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open ProverAsm.Runtime.X64.GrowOneCopies (drowGrowOneSym)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit (DT entryOf pageOf cellOf overOf pendOf pendSOf
  n3Of)

@[expose] public section

/-- The cell `c` (ghost 30), at `48(%rsp)` and `96(%rsp)`. -/
def acS : Sym := .var 30

/-- `bump`'s words: the cell `c` at `48(%rsp)` and `96(%rsp)`, the op's tag at `112(%rsp)` (ghost
32). -/
def acWords : List Write := [⟨0, 56, 8, acS⟩, ⟨0, 104, 8, acS⟩, ⟨0, 120, 1, .var 32⟩]

/-- After the cell's count is read: `bump`'s words and the count, spilled to `32(%rsp)` (ghost 90). -/
def cntWords : List Write := acWords ++ [⟨0, 40, 8, .var 90⟩]

/-- Where `Xor`/`Mul`'s `bump` writes besides `RowKit.kitDirty`: the count's spill at `32(%rsp)`. -/
def arithDirty : List (Nat × Nat × Nat) := [(0, 40, 48)]

/-- Where the drain and the row's push write besides `RowKit.kitDirty`: tables `0` and `1`'s headers
and counts. -/
def tblDirty : List (Nat × Nat × Nat) := [(0, 1160, 1224)]

/-! ## `bump(c)` -/

/-- `.LBB520_1506`, the entry: RBX `c + 1`; `over` returns to 9352. -/
def entry : Cut2 := entryOf arithDirty 9257 [(.rbx, .bin .add .W64 acS (.lit 1))] acWords 9352

/-- `c`'s page, `c / 2^16`. -/
def pageIdx : Sym := .bin .shr .W32 acS (.lit 16)

/-- `9278`, an own cell below the pages' count: RAX the page, RDI the segment; region 3 the page's
pointer's slot (ghost 21). -/
def pageCut : Cut2 := pageOf arithDirty 9278 [(.rax, pageIdx), (.rdi, .ptr 1 0)] acWords pageIdx

/-- The cell's offset in its page, `32 (c mod 2^16)`, as the code forms it. -/
def cellOffS : Sym :=
  .bin .shl .W32 (.un (.zext .W16) .W32 (.un (.bytes 0 2) .W64 acS)) (.lit 5)

/-- `9282`, an own cell: RAX its page (ghost 31), RCX its offset; region 3 the cell (ghost 22). -/
def cellCut : Cut2 :=
  cellOf arithDirty 9282 [(.rax, .var 31), (.rcx, cellOffS), (.rdi, .ptr 1 0)] acWords cellOffS

/-- After `Segment::over` (`9352`): region 3 the overlay cell (ghost 23, RAX); `grow_one` of the
pending counts returns to 9363. -/
def overRet : Cut2 := overOf arithDirty 9352 [(.rax, .ptr 3 0)] acWords 9363

/-- The pending count's push (`.LBB520_1522`, 9363), its room there: RBX the length (ghost 36),
EBP `nbump` (ghost 37). -/
def pendCut : Cut2 :=
  pendOf arithDirty 9363 [(.rbx, .var 36), (.rbp, .un (.zext .W8) .W32 (.var 37))] cntWords

/-- The pending count's store (9366): RAX the pending counts' pointer (ghost 39), RDX the segment;
region 3 the count's slot (ghost 24). -/
def pendStore : Cut2 :=
  pendSOf arithDirty 9366 [(.rbx, .var 36), (.rbp, .un (.zext .W8) .W32 (.var 37)), (.rax, .var 39),
    (.rdx, .ptr 1 0)] cntWords

/-! ## The drain and the row's push, per table -/

/-- The row's offset in its chunk, `24 len`, as `leaq (%r,%r,2)` and `(,·,8)` form it. -/
def rowOffS (x : Sym) : Sym := mkBin .mul .W64 (n3Of x) (.lit 8)

/-- The back edge's registers: EBP the pc plus one. -/
def endRegs : List (Reg64 × Sym) :=
  [(.rbp, .bin .add .W32 (.un (.bytes 0 4) .W64 (.var 33)) (.lit 1))]

/-- The row's fields: the pc, `fp` (`124(%rsp)`), the counts of `a` (`144`), `b` (`24`), `c` (`32`),
the bytecode count (`816`). -/
def rowFlds : List (Nat × Nat × Sym) := RowKit.drowFlds [144, 24, 32]

/-- **`MUL`'s table `1`.** The drain's registers: R13 the cursor, R12 the fixups' length, R14
its `12 len + 9`, EBX the count's place, EBP its cell; the push's: RBX the block, R13 the chunks'
count, R14 their pointer, R12 `3 n`, R13 the last chunk's header, RBX its length. -/
def mulT : DT where
  t := 1
  rb := 24
  off := 1184
  tag := 9294
  loop := 9331
  body := 9315
  grown := 9340
  drained := 9342
  mret := 9433
  pushed := 9441
  hdrS := 9445
  hdr := 9455
  row := 9460
  fin := 9534
  tagRegs := [(.rdx, .ptr 1 0)]
  lenS := .load 1 64 8
  cur := .r13
  fl := .r12
  n12 := .r14
  pl := .rbx
  ce := .rbp
  blk := .rbx
  n := .r13
  outer := .r14
  n3 := .r12
  last := .r13
  len := .rbx
  rowOff := rowOffS
  endRegs := endRegs
  chunksSym := RowKit.drowChunksSym
  rowGrowSym := drowGrowOneSym
  dirty := tblDirty
  flds := rowFlds

/-- **`XOR`'s table `0`**, `MUL`'s registers. -/
def xorT : DT :=
  { mulT with
    t := 0
    off := 1152
    tag := 9374
    loop := 9411
    body := 9395
    grown := 9420
    drained := 9421
    mret := 9485
    pushed := 9493
    hdrS := 9497
    hdr := 9507
    row := 9512 }

/-- The op's table: `XOR`'s `0`, `MUL`'s `1`. -/
def tblOf (isXor : Bool) : DT := if isXor then xorT else mulT

theorem tblOf_lenS : ∀ b, (tblOf b).lenS = .load 1 64 8
  | true => rfl
  | false => rfl

/-- `bump(c)` done, at table `T`'s drain: the count's word. -/
def tagC (T : DT) : Cut2 := RowKit.tagOf arithDirty T.tag T.tagRegs cntWords

/-- The back edge (`.LBB520_1545`, 9534), both tables' row's end. -/
def endCut : Cut2 := RowKit.endCut mulT

theorem endCut_eq : ∀ b, RowKit.endCut (tblOf b) = endCut
  | true => rfl
  | false => rfl

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(9265, 9268), (9267, 9273), (9270, 9349), (9272, 9349), (9277, 9665), (9293, 9374), (9308, 9342),
    (9313, 9331), (9330, 9342), (9336, 9315), (9340, 9315), (9345, 9428), (9348, 9450), (9360, 9363),
    (9373, 9294), (9388, 9421), (9393, 9411), (9410, 9421), (9416, 9395), (9420, 9395), (9424, 9480),
    (9427, 9502), (9434, 10657), (9438, 9441), (9457, 9460), (9479, 9532), (9486, 10657),
    (9490, 9493), (9509, 9512)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
