module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the cuts

Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code` (the assembly's `.LBB520_*` in
parentheses). Every cut has region 0 the frame below the loop's RSP `R` (ghost 17, `R - 8`: a
frame offset `o` is the region's `o + 8`), region 1 the segment (ghost 20, 272 bytes) and region 2
`malloc`'s GOT slot (ghost 27, read-only, its word `.label "malloc"`). The regions from 3 on hold
what the code reaches through a pointer it loaded; they are born (the segment's blocks and own
cells, the rows' blocks: what the callees may write).

`bump(c)` (`segments.rs:659`), then `row(t)` (`segments.rs:689`) and the row's push:

| cut | directive | regions from 3 |
|---|---|---|
| `entry` | 9257 (`_1506`) | |
| `pageCut` | 9278, an own cell | the page's pointer in the page table (21, read-only) |
| `cellCut` | 9282 | the own cell (22) |
| `overRet` | 9352, after `Segment::over` | the overlay cell (23, RAX) |
| `pendCut` | 9363 (`_1522`), the pending count's room | |
| `pendStore` | 9366 | the pending count's slot (24) |
| `tagCut` | 9294 (`_1512`, `MUL`), 9374 (`_1523`, `XOR`) | |
| `loopCut` | 9331 (`_1515`), 9411 (`_1526`): the drain's head | pending count `i` (25) |
| `grownCut` | 9340, 9420: after `grow_one<Fixup>` | pending count `i` |
| `bodyCut` | 9315 (`_1514`), 9395 (`_1525`): a fixup's store | pending count `i`, the fixup's slot (26) |
| `drainedCut` | 9342 (`_1517`), 9421 (`_1528`) | |
| `mretCut` | 9433, 9485: after `malloc` | |
| `pushedCut` | 9441 (`_1533`), 9493 (`_1540`): the chunk's room | |
| `hdrStore` | 9445, 9497 | the new chunk's header's slot (28) |
| `hdrCut` | 9455, 9507: the last chunk | its header (29) |
| `rowCut` | 9460 (`_1536`), 9512 (`_1543`): the row's room | its header, the row's slot (35) |
| `endCut` | 9534 (`_1545`), the back edge | |

The bounds panic (9665) and the allocation failure (10657, `.LBB520_1699`) are stop entries.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The frame (ghost 17), the segment (ghost 20), `malloc`'s GOT slot (ghost 27). -/
def rs0 : List (Nat × Nat) := [(17, frameBytes + 8), (20, 272), (27, 8)]

/-- The cell `ac` (ghost 30), at `48(%rsp)` and `96(%rsp)`. -/
def acS : Sym := .var 30

/-- The words every cut keeps: the segment (`0(%rsp)`), the tag (`112`), the pending counts' and
the fixups' `RawVec`s (`176`, `488`); `malloc`'s GOT slot; the pc (`u32` at `12`, ghost 33). -/
def baseWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 120, 1, .var 32⟩, ⟨0, 184, 8, .ptr 1 48⟩, ⟨0, 496, 8, .ptr 1 24⟩,
    ⟨2, 0, 8, .label "malloc"⟩, ⟨0, 20, 4, .var 33⟩]

/-- `bump`'s: the cell `ac` at `48(%rsp)` and `96(%rsp)`. -/
def acWords : List Write := [⟨0, 56, 8, acS⟩, ⟨0, 104, 8, acS⟩]

/-- Where the piece writes in the frame and the segment: a callee's return slot, the scratch at
`24`, `48`, `96`, the drain's at `192`, tables `0` and `1`'s headers and counts; the segment. -/
def dirty0 : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 56), (0, 56, 64), (0, 104, 112), (0, 200, 304), (0, 1160, 1224), (1, 0, 272)]

/-- A cut of the piece at `i`: the base regions and `more`, born unless read-only. -/
def mkCut (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (ret : Nat := 0) (ro : List Nat := []) : Cut2 where
  i := i
  rs := rs0 ++ more
  regs := (.rsp, .ptr 0 8) :: regs ++ [(.r15, .var 15)]
  words := baseWords ++ ws
  aliases := al
  dirty := dirty0 ++ ((List.range more.length).filter (fun j ↦ !ro.contains (3 + j))).map
    fun j ↦ (3 + j, 0, (more[j]?.map (·.2)).getD 0)
  born := ((List.range more.length).map (3 + ·)).filter (fun j ↦ !ro.contains j)
  ret := ret
  labels := [(gotLabel "malloc", 2)]
  ro := 2 :: ro

/-! ## `bump(c)` -/

/-- `.LBB520_1506`, the entry: RBX `ac + 1`. -/
def entry : Cut2 := mkCut 9257 [] [(.rbx, .bin .add .W64 acS (.lit 1))] acWords (ret := 9352)

/-- `ac`'s page, `ac / 2^16`. -/
def pageIdx : Sym := .bin .shr .W32 acS (.lit 16)

/-- The page table's pointer, the segment's word at `72`. -/
def ptS : Sym := .load 1 72 8

/-- The page's pointer's slot in the page table (`(%rcx,%rax,8)`). -/
def slotAddr : Sym := mkAdd64 ptS (mkBin .mul .W64 pageIdx (.lit 8))

/-- `9278`, an own cell below the pages' count: region 3 the page's pointer's slot (ghost 21). -/
def pageCut : Cut2 :=
  mkCut 9278 [(21, 8)] [(.rax, pageIdx), (.rdi, .ptr 1 0)] acWords
    [(slotAddr, 3, 0)] (ro := [3])

/-- The cell's offset in its page, `32 (ac mod 2^16)`, as the code forms it. -/
def cellOffS : Sym :=
  .bin .shl .W32 (.un (.zext .W16) .W32 (.un (.bytes 0 2) .W64 acS)) (.lit 5)

/-- The page's pointer (ghost 31). -/
def pageS : Sym := .var 31

/-- The own cell's address, its page's pointer plus its offset (`24(%rax,%rcx)` its count). -/
def cellAddrS (pgS : Sym) : Sym := mkAdd64 pgS (mkBin .mul .W64 cellOffS (.lit 1))

/-- `9282`, an own cell: RAX its page, RCX its offset; region 3 the cell (ghost 22). -/
def cellCut : Cut2 :=
  mkCut 9282 [(22, 32)] [(.rax, pageS), (.rcx, cellOffS), (.rdi, .ptr 1 0)] acWords
    [(cellAddrS pageS, 3, 0)]

/-- After `Segment::over` (`9352`): region 3 the overlay cell (ghost 23, RAX). -/
def overRet : Cut2 := mkCut 9352 [(23, 32)] [(.rax, .ptr 3 0)] acWords (ret := 9363)

/-- The pending count's push (`.LBB520_1522`, 9363), its room there: RBX the length (ghost 36),
EBP `nbump` (ghost 37). -/
def pendCut : Cut2 :=
  mkCut 9363 [] [(.rbx, .var 36), (.rbp, .un (.zext .W8) .W32 (.var 37))] acWords

/-- The pending count's slot, `pending.ptr + 8 len` (`(%rax,%rbx,8)`, RAX the pointer, ghost 39). -/
def pendSlotS : Sym := mkAdd64 (.var 39) (mkBin .mul .W64 (.var 36) (.lit 8))

/-- The pending count's store (9366): RAX the pending counts' pointer (ghost 39), RDX the segment;
region 3 the count's slot (ghost 24). -/
def pendStore : Cut2 :=
  mkCut 9366 [(24, 8)] [(.rbx, .var 36), (.rbp, .un (.zext .W8) .W32 (.var 37)), (.rax, .var 39),
    (.rdx, .ptr 1 0)] acWords [(pendSlotS, 3, 0)]

/-! ## The drain and the row's push, per table -/

/-- A table's directives: `tag` the drain's start, `loop` its head, `body` a fixup's store, `grown`
after `grow_one<Fixup>`, `drained` its end, `mret` after `malloc`, `pushed` the new chunk's room,
`hdr` the last chunk's header, `row` the row's room; `off` the table's frame offset (`rowsOff`),
`tb` its `Table` discriminant. -/
structure Tbl where
  tag : Nat
  loop : Nat
  body : Nat
  grown : Nat
  drained : Nat
  mret : Nat
  pushed : Nat
  hdr : Nat
  row : Nat
  off : Nat
  tb : Nat

/-- `MUL`'s (table `1`). -/
def mulT : Tbl := ⟨9294, 9331, 9315, 9340, 9342, 9433, 9441, 9455, 9460, 1184, 1⟩

/-- `XOR`'s (table `0`). -/
def xorT : Tbl := ⟨9374, 9411, 9395, 9420, 9421, 9485, 9493, 9507, 9512, 1152, 0⟩

/-- The drain's start: RDX the segment. -/
def tagCut (T : Tbl) : Cut2 := mkCut T.tag [] [(.rdx, .ptr 1 0)] []

/-- The drain's words: the row's index (`48(%rsp)`, the table's count, ghost 45), the pending
counts' end (`96(%rsp)`, ghost 44). -/
def drainWords : List Write := [⟨0, 56, 8, .var 45⟩, ⟨0, 104, 8, .var 44⟩]

/-- The drain's head: R13 past pending count `i` (ghost 41), R12 the fixups' length (ghost 42),
R14 its place's `12 len + 9` (ghost 43); region 3 pending count `i` (ghost 25); `grow_one<Fixup>`
returns to `grown`. -/
def loopCut (T : Tbl) : Cut2 :=
  mkCut T.loop [(25, 8)] [(.r12, .var 42), (.r13, .var 41), (.r14, .var 43)] drainWords
    [(.var 41, 3, 8)] (ret := T.grown)

/-- After `grow_one<Fixup>`: EBX the count's place (ghost 46), EBP the cell (ghost 47). -/
def grownCut (T : Tbl) : Cut2 :=
  mkCut T.grown [(25, 8)]
    [(.r12, .var 42), (.r13, .var 41), (.r14, .var 43), (.rbx, .var 46), (.rbp, .var 47)]
    drainWords [(.var 41, 3, 8)]

/-- The fixup's slot, `fixups.ptr + 12 len` (`-9(%rcx,%r14)`). -/
def fixSlotS : Sym := mkAdd64 (.load 1 32 8) (.var 43)

/-- A fixup's store, its room there: region 4 the fixup's slot (ghost 26). -/
def bodyCut (T : Tbl) : Cut2 :=
  mkCut T.body [(25, 8), (26, 12)]
    [(.r12, .var 42), (.r13, .var 41), (.r14, .var 43), (.rbx, .var 46), (.rbp, .var 47)]
    drainWords [(.var 41, 3, 8), (fixSlotS, 4, 9)]

/-- The drain's end: the row's index at `48(%rsp)`; RDX the segment. -/
def drainedCut (T : Tbl) : Cut2 :=
  mkCut T.drained [] [(.rdx, .ptr 1 0)] [⟨0, 56, 8, .var 45⟩] (ret := T.mret)

/-- After `malloc` of a chunk: RAX the block (ghost 48). -/
def mretCut (T : Tbl) : Cut2 := mkCut T.mret [] [(.rax, .var 48)] [] (ret := T.pushed)

/-- The new chunk's room in the chunks' `Vec`: RBX the block (ghost 48), R13 the chunks' count
`n` (ghost 49). -/
def pushedCut (T : Tbl) : Cut2 := mkCut T.pushed [] [(.rbx, .var 48), (.r13, .var 49)] []

/-- `3 n`, as `leaq (,%r13,2); addq %r13` forms it. -/
def n3S : Sym := .bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))

/-- The new chunk's header's slot, `outer.ptr + 24 n` (`(%r14,%rax,8)`). -/
def newHdrS : Sym := mkAdd64 (.var 53) (mkBin .mul .W64 n3S (.lit 8))

/-- The new chunk's header's store (`pushed + 4`): R14 the chunks' pointer (ghost 53), RAX `3 n`;
region 3 the header's slot (ghost 28). -/
def hdrStore (T : Tbl) : Cut2 :=
  mkCut (T.pushed + 4) [(28, 24)] [(.rbx, .var 48), (.r13, .var 49), (.r14, .var 53), (.rax, n3S)]
    [] [(newHdrS, 3, 0)]

/-- The last chunk's header, `outer.ptr + 24 (n - 1)`: R13 (ghost 50), and R14 plus `8 R12` its
end (R14 the chunks' pointer, ghost 53; R12 `3 n`, ghost 52). -/
def lastAl : List (Sym × Nat × Int) :=
  [(.var 50, 3, 0), (mkAdd64 (.var 53) (mkBin .mul .W64 (.var 52) (.lit 8)), 3, 24)]

/-- The last chunk's header: region 3 (ghost 29); `grow_one<Drow>` (never called) would return to
`row`. -/
def hdrCut (T : Tbl) : Cut2 :=
  mkCut T.hdr [(29, 24)] [(.r12, .var 52), (.r13, .var 50), (.r14, .var 53)] [] lastAl
    (ret := T.row)

/-- The row's slot in the last chunk, `ptr + 24 len` (`(%rax,%rcx,8)`). -/
def rowSlotS : Sym :=
  mkAdd64 (.load 3 8 8)
    (mkBin .mul .W64 (.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 51) (.lit 2))) (.lit 8))

/-- The row's room in the last chunk: RBX its length (ghost 51); region 4 the row's slot
(ghost 35). -/
def rowCut (T : Tbl) : Cut2 :=
  mkCut T.row [(29, 24), (35, 24)] [(.r12, .var 52), (.r13, .var 50), (.r14, .var 53),
    (.rbx, .var 51)] [] (lastAl ++ [(rowSlotS, 4, 0)])

/-- The back edge (`.LBB520_1545`, 9534): EBP the pc plus one. -/
def endCut : Cut2 :=
  mkCut 9534 [] [(.rbp, .bin .add .W32 (.un (.bytes 0 4) .W64 (.var 33)) (.lit 1))] []

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(9265, 9268), (9267, 9273), (9270, 9349), (9272, 9349), (9277, 9665), (9293, 9374), (9308, 9342),
    (9313, 9331), (9330, 9342), (9336, 9315), (9340, 9315), (9345, 9428), (9348, 9450), (9360, 9363),
    (9373, 9294), (9388, 9421), (9393, 9411), (9410, 9421), (9416, 9395), (9420, 9395), (9424, 9480),
    (9427, 9502), (9434, 10657), (9438, 9441), (9457, 9460), (9479, 9532), (9486, 10657),
    (9490, 9493), (9509, 9512)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
