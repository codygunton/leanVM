module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Steps

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's put: the cuts

`for (j, (&cell, &w)) in cells.iter().zip(&words).enumerate() { put_counted(cell, w); r[17 + j] =
count }` after `place_value` (directives 7929 to 8125 of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`, the assembly's `.LBB520_*` in parentheses):

- `startR` (7929): `place_value`'s `Vec` at `528` (capacity, pointer, length `n`); its capacity and
  pointer copied to `512`, `160`; the residual's 32 bytes from `552` to `2080`; RBP `4 n`, R13
  `4 j = 0`, RAX the first word, RCX `16 n`, on to `head`;
- `head` (7965, `.LBB520_1334`): the words left (RCX) zero to 8125 (dead: `j < n`); the word `j`
  (region 3, at RAX) to `48`, `528` and `32`, `536`, `544` zeroed; the cell `j` (region 2, the
  cells' block at `96(%rsp)`, indexed by R13) in R12; `ensure`, to `ens`;
- `put`, a `PutKit` copy: `ens` (7984), `pgSlot` (8008), `cell` (8015, `.LBB520_1342`, where
  `over` returns), `stored` (8038), `grow` (8047, `.LBB520_1350`, where `grow_one<Event>`
  returns), `evSlot` (8052), `linked` (8061, `.LBB520_1351`), `afterSpread` (8124), `put` done at
  `exit` (8064, `.LBB520_1352`); the page table's bound fails to `.LBB520_1690` (10613);
- `bump(c)`, `RowKit.Bump`'s cuts: `bump` (8064), `pageCut` (8085), `cellCut` (8089), `overRet`
  (8106), `pendCut` (7944, `.LBB520_1362`) or `pendCut2` (8117, where `grow_one` returns),
  `pendStore` (7947), `tagCut` (7954, past the other cell's `nbump` increment) or `tagCut2`
  (8097, past an own cell's);
- from a tag cut (with `j`'s bound, `tagB`, `tagB2`): `j = 13` to `.LBB520_1358` (10687, the
  bounds panic of `r[17 + j]`, dead: `j < n ≤ 3`), else the old count to `2180 + 4 j`, R13 plus
  `4`, RAX plus `16`, RCX minus `16`; `4 (j + 1) = 4 n` to 8125, else to `head`.

The loop's ghosts, from `50`: `4 j` (`50`, R13), `4 n` (`51`, RBP), the cells' block (`52`, at
`96`), the word `j`'s address (`54`, at `24`), the words left in bytes (`56`, RCX, at `64`), the
words' pointer and capacity (`57`, `58`, at `160`, `512`), the prior words' block (`59`, at `144`),
`n` (`61`, at `472`). The `put` cuts are `PutKit`'s (region 0 the frame, ghost 17; region 1 the
segment, ghost 20); `startR` and the `bump` cuts `RowKit`'s (`RowKit.mkCut`), the cell `c` ghost
30.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit (entryOf pageOf cellOf overOf pendOf pendSOf tagOf)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (valAt)

@[expose] public section

/-! ## The loop's registers and words -/

/-- R13, `4 j` (`j` ghost 50). -/
def r13S : Sym := .bin .mul .W64 (.var 50) (.lit 4)

/-- The loop's registers: R13 `4 j`, RBP `4 n`. -/
def loopRegs : List (Reg64 × Sym) := [(.r13, r13S), (.rbp, .var 51)]

/-- The words the loop keeps for the frees and the end: the cells' capacity `4` (`112`), the prior
words' block (`144`), the words' pointer (`160`), `n` (`472`), the words' capacity (`512`). -/
def keepWords : List Write :=
  [⟨0, 120, 8, .lit 4⟩, ⟨0, 152, 8, .var 59⟩, ⟨0, 168, 8, .var 57⟩, ⟨0, 480, 8, .var 61⟩,
    ⟨0, 520, 8, .var 58⟩]

/-- The iteration's words: the word `j`'s address (`24`), the words left (`64`), the cells' block
(`96`). -/
def iterWords : List Write := [⟨0, 32, 8, .var 54⟩, ⟨0, 72, 8, .var 56⟩, ⟨0, 104, 8, .var 52⟩]

/-- The segment's words `put` reads before its slot: the own ranges (`224` to `236`), the page
table's slice (`72`, `80`). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-! ## The start and the head -/

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The start's writes: the words' capacity and pointer (`512`, `160`), the residual's copy at
`2080`. -/
def limS : List (Nat × Nat × Nat) := [(0, 168, 176), (0, 520, 528), (0, 2088, 2120)]

/-- Where an iteration writes up to `put` done: a callee's return slot, `24(%rsp)` to `40`, `48`,
`64`, the word at `528`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 48), (0, 56, 64), (0, 72, 80), (0, 536, 560), (1, 0, 272)]

/-- `.LBB520_1334` (7965), the loop's head: region 2 the cells' block (ghost 52, at `96`), region 3
the word `j` (ghost 54, at RAX); RCX the words left, RBX the segment. -/
def head : Cut2 where
  i := 7965
  rs := rs ++ [(52, 16), (54, 16)]
  regs := (.rsp, .ptr 0 8) :: (.rax, .ptr 3 0) :: (.rcx, .var 56) :: loopRegs ++
    [(.rbx, .ptr 1 0), (.r15, .var 15)]
  words := ⟨0, 8, 8, .ptr 1 0⟩ :: keepWords ++ ⟨0, 104, 8, .ptr 2 0⟩ :: ⟨1, 248, 8, .var 44⟩ ::
    segWords
  bounds := [(.var 50, 3)]
  dirty := dirtyRs

/-! ## `put`'s cuts (`PutKit`) -/

/-- The word's lanes at `48(%rsp)` and `32(%rsp)` (ghosts 30, 31); its third lane is zero. -/
def laneWords : List Write := [⟨0, 56, 8, .var 30⟩, ⟨0, 40, 8, .var 31⟩]

/-- The words `put`'s cuts keep: the segment, the loop's, the lanes. -/
def putWords : List Write := ⟨0, 8, 8, .ptr 1 0⟩ :: keepWords ++ iterWords ++ laneWords

/-- A cut of `put` at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := (.rsp, .ptr 0 8) :: loopRegs ++ regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- Directive 7984, after `ensure(t)`: R12 `t`, RBX the segment; the word at `528(%rsp)`. `over`
returns at 8015. -/
def ens : Cut2 :=
  mkCut 7984 rs [(.r12, .var 33), (.rbx, .ptr 1 0)] (putWords ++ valAt 528 ++ usedW :: segWords)
    (ret := 8015)

/-- The registers the store keeps: `t`, the not-own flag (R14, ghost 34), the segment. -/
def keptRegs : List (Reg64 × Sym) := [(.r12, .var 33), (.r14, .var 34), (.rbx, .ptr 1 0)]

/-- The page table's slot's address, `pages + 8 (t >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 8008, the page's slot (region 2, ghost 21): RDX the page table, RCX the page's index
(ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 8008 (rs ++ [(21, 8)]) (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (putWords ++ valAt 528 ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- `.LBB520_1342`, the slot's cell (region 2, ghost 22, at RAX), born, dirty. -/
def cell : Cut2 :=
  mkCut 8015 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)]) (putWords ++ valAt 528)
    (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 8038, the cell stored: RBX its old state (ghost 48); `grow_one` returns at 8047. -/
def stored : Cut2 :=
  mkCut 8038 rs [(.r12, .var 33), (.r14, .var 34), (.rbx, .var 48)] (putWords ++ valAt 528)
    (ret := 8047)

/-- `.LBB520_1350`, the events' `Vec` with room (and where `grow_one<Event>` returns): R14 the
length (ghost 38). -/
def grow : Cut2 :=
  mkCut 8047 rs [(.r12, .var 33), (.rbx, .var 48), (.r14, .var 38)] (putWords ++ valAt 528)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 8052, the new event's 32 bytes (region 2, ghost 23), born: RAX the events' pointer,
RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 8052 (rs ++ [(23, 32)])
    [(.r12, .var 33), (.rbx, .var 48), (.r14, .var 38), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)]
    (putWords ++ valAt 528) [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_1351`, the old state's test; `spread` returns at 8124. -/
def linked : Cut2 :=
  mkCut 8061 rs [(.r12, .var 33), (.rbx, .var 48)] (putWords ++ valAt 528) (ret := 8124)

/-- After `spread`: R12 `t` (callee-saved). -/
def afterSpread : Cut2 := mkCut 8124 rs [(.r12, .var 33)] putWords

/-- `.LBB520_1352`, `put` done. -/
def exit : Cut2 := mkCut 8064 rs [(.r12, .var 33)] putWords

/-! ## `bump(c)`'s cuts (`RowKit.Bump`) -/

/-- `bump`'s words besides `RowKit.baseWords`: the loop's. -/
def bWords : List Write := keepWords ++ iterWords

/-- Where the placed write's `bump` writes besides `RowKit.kitDirty`: none. -/
def bDirty : List (Nat × Nat × Nat) := []

/-- `.LBB520_1352`, `bump`'s entry: R12 the cell; `over` returns to 8106. -/
def bump : Cut2 := entryOf bDirty 8064 (loopRegs ++ [(.r12, .var 30)]) bWords 8106

/-- `c`'s page, `c / 2^16`, as the code forms it from R12 (`movl %r12d, %eax`). -/
def pageIdx : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 30)) (.lit 16)

/-- Directive 8085, an own cell below the pages' count, before the page table's load: RAX the
page, R12 the cell, RBX the segment; region 3 the page's pointer's slot (ghost 21). -/
def pageCut : Cut2 :=
  pageOf bDirty 8085 (loopRegs ++ [(.rax, pageIdx), (.r12, .var 30), (.rbx, .ptr 1 0)]) bWords
    pageIdx

/-- The cell's offset in its page, `32 (c mod 2^16)` (`movzwl %r12w`). -/
def cellOffS : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.var 30)) (.lit 5)

/-- Directive 8089, an own cell: RAX its page (ghost 31), RCX its offset; region 3 the cell
(ghost 22). -/
def cellCut : Cut2 :=
  cellOf bDirty 8089
    (loopRegs ++ [(.rax, .var 31), (.rcx, cellOffS), (.r12, .var 30), (.rbx, .ptr 1 0)]) bWords
    cellOffS

/-- After `Segment::over` (8106): region 3 the overlay cell (ghost 23, RAX); R12 the cell;
`grow_one` of the pending counts returns to 8117. -/
def overRet : Cut2 :=
  overOf bDirty 8106 (loopRegs ++ [(.rax, .ptr 3 0), (.r12, .var 30)]) bWords 8117

/-- `nbump` as the code stores it at `48(%rsp)` (`movzbl 265(%rax), %ecx; movb %cl`), ghost 37. -/
def nbS : Sym := .un .trunc .W8 (.un (.zext .W8) .W32 (.var 37))

/-- The pending count's push (`.LBB520_1362`, 7944), its room: RBX the length (ghost 36), R12 the
cell, `nbump` at `48(%rsp)` (ghost 37). -/
def pendCut : Cut2 :=
  pendOf bDirty 7944 (loopRegs ++ [(.rbx, .var 36), (.r12, .var 30)])
    (⟨0, 56, 1, nbS⟩ :: bWords)

/-- Where `grow_one<(u8, u32)>` returns (8117, on to `.LBB520_1362`): as `pendCut`. -/
def pendCut2 : Cut2 :=
  pendOf bDirty 8117 (loopRegs ++ [(.rbx, .var 36), (.r12, .var 30)])
    (⟨0, 56, 1, nbS⟩ :: bWords)

/-- The pending count's store (7947): RCX the segment, RAX the pending counts' pointer (ghost 39);
region 3 the count's slot (ghost 24). -/
def pendStore : Cut2 :=
  pendSOf bDirty 7947 (loopRegs ++ [(.rbx, .var 36), (.r12, .var 30), (.rax, .var 39),
    (.rcx, .ptr 1 0)]) (⟨0, 56, 1, nbS⟩ :: bWords)

/-- Directive 7954, past the other cell's `nbump` increment: RBX the segment. -/
def tagCut : Cut2 := tagOf bDirty 7954 (loopRegs ++ [(.rbx, .ptr 1 0)]) bWords

/-- Directive 8097, past an own cell's `nbump` increment: RBX the segment. -/
def tagCut2 : Cut2 := tagOf bDirty 8097 (loopRegs ++ [(.rbx, .ptr 1 0)]) bWords


/-! ## The loop's cuts over `RowKit`'s frame -/

/-- The start's words: `place_value`'s `Vec` at `528` (capacity ghost 58, pointer ghost 57, length
`n` ghost 61), the cells' capacity `4` (`112`), the prior words' block (`144`), `n` (`472`), the
cells' block (`96`). -/
def startWords : List Write :=
  [⟨0, 536, 8, .var 58⟩, ⟨0, 544, 8, .var 57⟩, ⟨0, 552, 8, .var 61⟩, ⟨0, 120, 8, .lit 4⟩,
    ⟨0, 152, 8, .var 59⟩, ⟨0, 480, 8, .var 61⟩, ⟨0, 104, 8, .var 52⟩]

/-- Directive 7929 over `RowKit`'s frame: RBP `n`, RBX the segment. -/
def startR : Cut2 := RowKit.mkCut [] 7929 [] [(.rbp, .var 61), (.rbx, .ptr 1 0)] startWords

/-- A tag cut with `j`'s bound, for the old count's indexed store. -/
def tagB : Cut2 := { tagCut with bounds := [(.var 50, 3)] }

/-- The other tag cut with `j`'s bound. -/
def tagB2 : Cut2 := { tagCut2 with bounds := [(.var 50, 3)] }

/-! ## The jumps -/

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(7938, 8125), (7943, 7965), (7956, 10687), (7964, 8125), (7967, 8125), (7985, 7990),
    (7987, 7990), (7989, 8000), (7999, 8010), (8004, 10613), (8009, 8015), (8018, 8031),
    (8021, 8027), (8024, 8027), (8026, 8064), (8030, 8064), (8039, 8061), (8043, 8047),
    (8063, 8118), (8072, 8075), (8074, 8080), (8077, 8101), (8079, 8101), (8084, 10613),
    (8099, 7957), (8100, 10687), (8114, 7944), (8117, 7944), (8124, 8064)]

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
