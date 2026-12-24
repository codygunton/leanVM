module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: the cuts

`put_counted(base + j, cell j)` for `j < written`, inlined in a loop (directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`, the assembly's `.LBB520_*` in parentheses):

- `entry` (6768, `.LBB520_1096`): the placed test (`1080(%rsp)` bit `0`), the layout's test
  (`1312(%rsp)` bit `8`), the thirteen cells' lanes copied from `848` to `544` (6829 or 7222, on to
  `.LBB520_1188`), `written` (`1076(%rsp)` bit `0`: `2` or `13`) at `64(%rsp)`, the base at
  `112(%rsp)` and in RCX, `j = 0` in RBP, R13 the first cell's second lane;
- `head` (7336, `.LBB520_1193`): `j = 13`'s exit (dead: `j < written ≤ 13`); the cell's lanes
  from `R13 - 8`, `R13` (indexed by `j`: R13 is `552 + 16 j` from `R`) to `48(%rsp)`, `96(%rsp)`;
  the cell `base + j` past `2^28` to `.LBB520_1196` (`errCut`, 7348: `ExecError::new`, exit
  10166), else `ensure` (`used` at `248`), the cell at `32(%rsp)`, plus one at `24(%rsp)`, the word
  at `1536(%rsp)`, to `ens`;
- `put`, a `PutKit` copy: `ens` (7375), `pgSlot` (7401), `cell` (7407, `.LBB520_1205`, where
  `over` returns), `stored` (7430), `grow` (7439, `.LBB520_1213`, where `grow_one<Event>`
  returns), `evSlot` (7444), `linked` (7453, `.LBB520_1214`), `afterSpread` (7513), `put` done at
  `bump` (7456, `.LBB520_1215`); the bounds panic is `.LBB520_1682` (10575);
- `bump(c)`, `RowKit.Bump`'s cuts: `bump` (7456), `pageCut` (7478), `cellCut` (7482), `overRet`
  (7495), `pendCut` (7319, `.LBB520_1191`) or `pendCut2` (7506, where `grow_one` returns),
  `pendStore` (7322), `tagCut` (7330, past `nbump`'s increment at `.LBB520_1192`);
- from `tagB` (`tagCut` with `j`'s bound) the old count stored at `2180 + 4 j`, `j + 1`, R13 plus
  `16`, `j + 1 = written` to `.LBB520_1225` (7514: `2080..2112` zeroed, on to the row at 8143),
  else to `head`.

The `put` cuts are `PutKit`'s convention: region 0 the frame (ghost 17), region 1 the segment
(ghost 20); the kit's ghosts below `50`; the loop's own: `j` (`50`), `base` (`51`), `written`
(`52`). The `bump` cuts are `RowKit`'s (`RowKit.mkCut`): its ghosts, the cell `c` (`30`), the
loop's from `50`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit (entryOf pageOf cellOf overOf pendOf pendSOf tagOf)

@[expose] public section

/-! ## The loop's registers and words -/

/-- R13, the cell `j`'s second lane's address, `R + 552 + 16 j` (region 0's `560 + 16 j`). -/
def r13S : Sym := mkAdd64 (.ptr 0 560) (mkBin .mul .W64 (.var 50) (.lit 16))

/-- The loop's registers: RBP `j`, R13. -/
def loopRegs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 50), (.r13, r13S)]

/-- The loop's words: the segment (`0(%rsp)`), `written` (`64`), the base (`112`). -/
def loopWords : List Write := [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 72, 8, .var 52⟩, ⟨0, 120, 8, .var 51⟩]

/-! ## The entry -/

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- `.LBB520_1096` (6768), the write's entry, over the frame and the segment: the code reads
the flags, the base (RCX) and the lanes from the entry's machine; the placed write's
`GenericShunt::next` returns to 6788. -/
def entry : Cut2 where
  i := 6768
  rs := rs
  regs := [(.rsp, .ptr 0 8), (.r15, .var 15)]
  words := []
  ret := 6788

/-! ## `put`'s cuts (`PutKit`) -/

/-- The segment's words `put` reads before its slot: the own ranges (`224` to `236`), the page
table's slice (`72`, `80`). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- The cell `t` (ghost 33) at `32(%rsp)`, `t + 1` at `24(%rsp)`. -/
def cellWords : List Write :=
  [⟨0, 40, 8, .var 33⟩, ⟨0, 32, 8, .bin .add .W64 (.var 33) (.lit 1)⟩]

/-- The word's lanes at `48(%rsp)` and `96(%rsp)` (ghosts 30, 31); its third lane is zero. -/
def laneWords : List Write := [⟨0, 56, 8, .var 30⟩, ⟨0, 104, 8, .var 31⟩]

/-- The word at `1536(%rsp)`, `spread`'s argument (`PutKit.valAt 1536`). -/
def valWords : List Write :=
  [⟨0, 1544, 8, .var 30⟩, ⟨0, 1552, 8, .var 31⟩, ⟨0, 1560, 8, .var 32⟩]

/-- Where an iteration writes up to `put` done: a callee's return slot, `24(%rsp)` and
`32(%rsp)`, the lanes at `48(%rsp)` and `96(%rsp)`, the word at `1536(%rsp)`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 48), (0, 56, 64), (0, 104, 112), (0, 1544, 1568), (1, 0, 272)]

/-- A cut of `put` at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := bounds
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- `.LBB520_1193`, the loop's head: RBP `j` (below `13`), R13, RCX the base, RBX the segment. -/
def head : Cut2 :=
  mkCut 7336 rs (loopRegs ++ [(.rcx, .var 51), (.rbx, .ptr 1 0)])
    (loopWords ++ ⟨1, 248, 8, .var 44⟩ :: segWords) (bounds := [(.var 50, 13)])

/-- `.LBB520_1196`, the cell past `2^28`: the error's call. RAX the cell. -/
def errCut : Cut2 :=
  mkCut 7348 rs (loopRegs ++ [(.rbx, .ptr 1 0)]) loopWords

/-- `ensure`'s `used`, ghost 47. -/
def usedW : Write := ⟨1, 248, 8, .var 47⟩

/-- The words `put`'s cuts keep: the loop's, the cell's, the lanes. -/
def putWords : List Write := loopWords ++ cellWords ++ laneWords

/-- Directive 7375, after `ensure(t)`: RBX `t`, RDI the segment; the word at `1536(%rsp)`.
`over` returns at 7407. -/
def ens : Cut2 :=
  mkCut 7375 rs (loopRegs ++ [(.rbx, .var 33), (.rdi, .ptr 1 0)])
    (putWords ++ valWords ++ usedW :: segWords) (ret := 7407)

/-- The registers the store keeps: the loop's, `t`, the not-own flag (R12, ghost 34). -/
def keptRegs : List (Reg64 × Sym) := loopRegs ++ [(.rbx, .var 33), (.r12, .var 34)]

/-- The page table's slot's address, `pages + 8 (t >> 16)`. -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 7401, the page's slot (region 2, ghost 21): RDX the page table, RCX the page's index
(ghost 37), RAX the cell's offset in its page (ghost 36). -/
def pgSlot : Cut2 :=
  mkCut 7401 (rs ++ [(21, 8)]) (keptRegs ++ [(.rax, .var 36), (.rdx, .var 45), (.rcx, .var 37)])
    (putWords ++ valWords ++ usedW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- `.LBB520_1205`, the slot's cell (region 2, ghost 22, at RAX), born, dirty. -/
def cell : Cut2 :=
  mkCut 7407 (rs ++ [(22, 32)]) (keptRegs ++ [(.rax, .ptr 2 0)]) (putWords ++ valWords)
    (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 7430, the cell stored: R14 its old state (ghost 48); `grow_one` returns at 7439. -/
def stored : Cut2 :=
  mkCut 7430 rs (keptRegs ++ [(.r14, .var 48)]) (putWords ++ valWords) (ret := 7439)

/-- `.LBB520_1213`, the events' `Vec` with room (and where `grow_one<Event>` returns): R12 the
length (ghost 38). -/
def grow : Cut2 :=
  mkCut 7439 rs (loopRegs ++ [(.rbx, .var 33), (.r14, .var 48), (.r12, .var 38)])
    (putWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 7444, the new event's 32 bytes (region 2, ghost 23), born: RAX the events' pointer,
RCX `32 len`, RDX the segment. -/
def evSlot : Cut2 :=
  mkCut 7444 (rs ++ [(23, 32)])
    (loopRegs ++ [(.rbx, .var 33), (.r14, .var 48), (.r12, .var 38), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)])
    (putWords ++ valWords) [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_1214`, the old state's test; `spread` returns at 7513. -/
def linked : Cut2 :=
  mkCut 7453 rs (loopRegs ++ [(.rbx, .var 33), (.r14, .var 48)]) (putWords ++ valWords)
    (ret := 7513)

/-- After `spread`: RBX `t` (callee-saved). -/
def afterSpread : Cut2 := mkCut 7513 rs (loopRegs ++ [(.rbx, .var 33)]) putWords

/-- `.LBB520_1215`, `put` done. -/
def exit : Cut2 := mkCut 7456 rs (loopRegs ++ [(.rbx, .var 33)]) putWords

/-! ## `bump(c)`'s cuts (`RowKit.Bump`) -/

/-- The cell `c` (ghost 30) at `32(%rsp)`, `c + 1` at `24(%rsp)`; the loop's words. -/
def bWords : List Write :=
  [⟨0, 40, 8, .var 30⟩, ⟨0, 32, 8, .bin .add .W64 (.var 30) (.lit 1)⟩, ⟨0, 72, 8, .var 52⟩,
    ⟨0, 120, 8, .var 51⟩]

/-- `bump`'s registers besides the kit's: the loop's. -/
def bRegs : List (Reg64 × Sym) := [(.rbp, .var 50), (.r13, r13S)]

/-- Where the unplaced write's `bump` writes besides `RowKit.kitDirty`: none. -/
def bDirty : List (Nat × Nat × Nat) := []

/-- `.LBB520_1215`, `bump`'s entry: RBX the cell; `over` returns to 7495. -/
def bump : Cut2 := entryOf bDirty 7456 (bRegs ++ [(.rbx, .var 30)]) bWords 7495

/-- `c`'s page, `c / 2^16`, as the code forms it from `32(%rsp)` (`movl %edx, %eax`). -/
def pageIdx : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 30)) (.lit 16)

/-- Directive 7478, an own cell below the pages' count, before the page table's load: RAX the
page, RDX the cell, RDI the segment; region 3 the page's pointer's slot (ghost 21). -/
def pageCut : Cut2 :=
  pageOf bDirty 7478 (bRegs ++ [(.rax, pageIdx), (.rdx, .var 30), (.rdi, .ptr 1 0)]) bWords pageIdx

/-- The cell's offset in its page, `32 (c mod 2^16)` (`movzwl %dx`). -/
def cellOffS : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.var 30)) (.lit 5)

/-- Directive 7482, an own cell: RAX its page (ghost 31), RCX its offset; region 3 the cell
(ghost 22). -/
def cellCut : Cut2 :=
  cellOf bDirty 7482 (bRegs ++ [(.rax, .var 31), (.rcx, cellOffS), (.rdi, .ptr 1 0)]) bWords
    cellOffS

/-- After `Segment::over` (7495): region 3 the overlay cell (ghost 23, RAX); RBX the cell;
`grow_one` of the pending counts returns to 7506. -/
def overRet : Cut2 :=
  overOf bDirty 7495 (bRegs ++ [(.rax, .ptr 3 0), (.rbx, .var 30)]) bWords 7506

/-- `nbump` as the code stores it at `48(%rsp)` (`movzbl 265(%rax), %ecx; movb %cl`), ghost 37. -/
def nbS : Sym := .un .trunc .W8 (.un (.zext .W8) .W32 (.var 37))

/-- The pending count's push (`.LBB520_1191`, 7319), its room: R12 the length (ghost 36), RBX
the cell, `nbump` at `48(%rsp)` (ghost 37). -/
def pendCut : Cut2 :=
  pendOf bDirty 7319 (bRegs ++ [(.r12, .var 36), (.rbx, .var 30)])
    (⟨0, 56, 1, nbS⟩ :: bWords)

/-- Where `grow_one<(u8, u32)>` returns (7506, on to `.LBB520_1191`): as `pendCut`. -/
def pendCut2 : Cut2 :=
  pendOf bDirty 7506 (bRegs ++ [(.r12, .var 36), (.rbx, .var 30)])
    (⟨0, 56, 1, nbS⟩ :: bWords)

/-- The pending count's store (7322): RCX the segment, RAX the pending counts' pointer (ghost 39);
region 3 the count's slot (ghost 24). -/
def pendStore : Cut2 :=
  pendSOf bDirty 7322 (bRegs ++ [(.r12, .var 36), (.rbx, .var 30), (.rax, .var 39),
    (.rcx, .ptr 1 0)]) (⟨0, 56, 1, nbS⟩ :: bWords)

/-- Directive 7330, past `nbump`'s increment (`.LBB520_1192`): RBX the segment. -/
def tagCut : Cut2 := tagOf bDirty 7330 (bRegs ++ [(.rbx, .ptr 1 0)]) bWords

/-- `tagCut` with `j`'s bound, for the old count's store at `2180 + 4 j` (indexed by RBP). -/
def tagB : Cut2 := { tagCut with bounds := [(.var 50, 13)] }

/-! ## The jumps -/

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(6773, 6826), (6828, 7222), (6852, 7245), (7274, 7276), (7318, 7336), (7335, 7514),
    (7338, 7514), (7345, 7348), (7347, 7360), (7359, 10166), (7376, 7381), (7378, 7381),
    (7380, 7391), (7390, 7403), (7397, 10575), (7402, 7407), (7410, 7423), (7413, 7419),
    (7416, 7419), (7418, 7456), (7422, 7456), (7431, 7453), (7435, 7439), (7455, 7507),
    (7464, 7467), (7466, 7472), (7469, 7491), (7471, 7491), (7477, 10575), (7490, 7328),
    (7503, 7319), (7506, 7319), (7513, 7456), (7517, 8143)]

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
