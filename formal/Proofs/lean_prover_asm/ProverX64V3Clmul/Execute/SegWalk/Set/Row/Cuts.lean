module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cuts

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `row`: the cuts

Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code` (the assembly's `.LBB520_*` in
parentheses), on `RowKit`'s frame (`RowKit.mkCut`), `bump`'s cuts from `RowKit.Bump.Cuts`'
constructors with `Set`'s directives and registers. The code inlines `bump` with the cell `c` at
`48(%rsp)` and `64(%rsp)`, `c + 1` at `96(%rsp)`; the row's table is `2`.

`bump(c)` (`segments.rs:659`), then `row(2)` (`segments.rs:689`) and the row's push:

| cut | directive | regions from 3 |
|---|---|---|
| `entry` | 5390 (`_972`) | |
| `pageCut` | 5413, an own cell | the page's pointer in the page table (21, read-only) |
| `cellCut` | 5417 | the own cell (22) |
| `overRet` | 5560, after `Segment::over` | the overlay cell (23, RAX) |
| `pendCut` | 5571 (`_1004`), the pending count's room | |
| `pendStore` | 5574 | the pending count's slot (24) |
| `tagCut` | 5581, past `nbump`'s increment (`_1005`, 5579): the drain's start | |
| `loopCut` | 5617 (`_1008`), the drain's head | pending count `i` (25) |
| `grownCut` | 5626, after `grow_one<Fixup>` | pending count `i` |
| `bodyCut` | 5601 (`_1007`), a fixup's store | pending count `i`, the fixup's slot (26) |
| `drainedCut` | 5628 (`_1010`) | |
| `mretCut` | 5640, after `malloc` | |
| `pushedCut` | 5648 (`_1015`), the chunk's room | |
| `hdrStore` | 5651 | the new chunk's header's slot (28) |
| `hdrCut` | 5661, the last chunk | its header (29) |
| `rowCut` | 5666 (`_1018`), the row's room | its header, the row's slot (35) |
| `endCut` | 9534 (`_1545`), the back edge | |

The bounds panic (9665) and the allocation failure (10657, `.LBB520_1699`) are stop entries.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit (mkCut entryOf pageOf cellOf overOf pendOf pendSOf
  tagOf)

@[expose] public section

/-- The cell `c` (ghost 30), at `48(%rsp)` and `64(%rsp)`. -/
def acS : Sym := .var 30

/-- `c + 1`, at `96(%rsp)`. -/
def ac1S : Sym := .bin .add .W64 acS (.lit 1)

/-- `bump`'s words: the cell `c` at `48(%rsp)` and `64(%rsp)`, `c + 1` at `96(%rsp)`. -/
def acWords : List Write := [⟨0, 56, 8, acS⟩, ⟨0, 72, 8, acS⟩, ⟨0, 104, 8, ac1S⟩]

/-- After the cell's count is read: `bump`'s words and the count, spilled to `32(%rsp)` (ghost 90). -/
def cntWords : List Write := acWords ++ [⟨0, 40, 8, .var 90⟩]

/-- Where `Set`'s `bump` writes besides `RowKit.kitDirty`: the count's spill at `32(%rsp)`. -/
def setDirty : List (Nat × Nat × Nat) := [(0, 40, 48)]

/-- Where the drain and the row's push write besides `RowKit.kitDirty`: table `2`'s header and
count. -/
def tblDirty : List (Nat × Nat × Nat) := [(0, 1224, 1256)]

/-! ## `bump(c)` -/

/-- `.LBB520_972`, the entry; `over` returns to 5560. -/
def entry : Cut2 := entryOf setDirty 5390 [] acWords 5560

/-- `c`'s page, `c / 2^16`, as the code forms it from `48(%rsp)` (`movl %edx, %eax`). -/
def pageIdx : Sym := .bin .shr .W32 (.un .trunc .W32 acS) (.lit 16)

/-- `5413`, an own cell below the pages' count, before the page table's load: RAX the page, RDX
the cell, RDI the segment; region 3 the page's pointer's slot (ghost 21). -/
def pageCut : Cut2 :=
  pageOf setDirty 5413 [(.rax, pageIdx), (.rdx, acS), (.rdi, .ptr 1 0)] acWords pageIdx

/-- The cell's offset in its page, `32 (c mod 2^16)`, as the code forms it (`movzwl %dx`). -/
def cellOffS : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 acS) (.lit 5)

/-- `5417`, an own cell: RAX its page (ghost 31), RCX its offset; region 3 the cell (ghost 22). -/
def cellCut : Cut2 :=
  cellOf setDirty 5417 [(.rax, .var 31), (.rcx, cellOffS), (.rdi, .ptr 1 0)] acWords cellOffS

/-- After `Segment::over` (`5560`): region 3 the overlay cell (ghost 23, RAX); `grow_one` of the
pending counts returns to 5571. -/
def overRet : Cut2 := overOf setDirty 5560 [(.rax, .ptr 3 0)] acWords 5571

/-- The pending count's push (`.LBB520_1004`, 5571), its room there: R14 the length (ghost 36),
EBX `nbump` (ghost 37). -/
def pendCut : Cut2 :=
  pendOf setDirty 5571 [(.r14, .var 36), (.rbx, .un (.zext .W8) .W32 (.var 37))] cntWords

/-- The pending count's store (5574): RAX the pending counts' pointer (ghost 39), RDX the segment;
region 3 the count's slot (ghost 24). -/
def pendStore : Cut2 :=
  pendSOf setDirty 5574 [(.r14, .var 36), (.rbx, .un (.zext .W8) .W32 (.var 37)),
    (.rax, .var 39), (.rdx, .ptr 1 0)] cntWords

/-- The drain's start (5581, past `nbump`'s increment at `.LBB520_1005`): RDX the segment, R14 the
pending counts' length (ghost 40). -/
def tagCut : Cut2 := tagOf setDirty 5581 [(.rdx, .ptr 1 0), (.r14, .var 40)] cntWords

/-- The back edge (`.LBB520_1545`, 9534): EBP the pc plus one. -/
def endCut : Cut2 :=
  mkCut tblDirty 9534 [] [(.rbp, .bin .add .W32 (.un (.bytes 0 4) .W64 (.var 33)) (.lit 1))] []

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(5399, 5402), (5401, 5407), (5404, 5557), (5406, 5557), (5412, 9665), (5427, 5579),
    (5568, 5571), (5593, 5628), (5599, 5617), (5616, 5628), (5622, 5601), (5626, 5601),
    (5631, 5635), (5634, 5656), (5641, 10657), (5645, 5648), (5663, 5666), (5682, 9532)]

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Row
