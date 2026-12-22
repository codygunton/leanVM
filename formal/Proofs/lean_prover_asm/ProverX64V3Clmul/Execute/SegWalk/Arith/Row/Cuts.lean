module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the cuts

Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`. Region 0 is the frame below the
loop's RSP `R` (ghost 17, `R - 8`), region 1 the segment (ghost 20). `bump(c)`:

- `9257` (`.LBB520_1506`): the entry; `used = max(used, c + 1)`, the own ranges' test;
- `9278`: an own cell, its page below the pages' count: region 2 the page's pointer in the page
  table (ghost 21);
- `9280`: region 3 the cell (ghost 22) in the page (RAX, ghost 31);
- `9352`: after `Segment::over`, region 2 the overlay's bucket (ghost 21; RAX its cell, at `8`);
- `9363` (`.LBB520_1522`): the pending count's push, region 3 its slot (ghost 22).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The frame (ghost 17) and the segment (ghost 20). -/
def rs0 : List (Nat × Nat) := [(17, frameBytes + 8), (20, 272)]

/-- The cell `ac` (ghost 30), at `48(%rsp)` and `96(%rsp)`. -/
def acS : Sym := .var 30

/-- The words of the frame every cut keeps: the segment (`0`), the tag (`112`), the pending
counts' and the fixups' `RawVec`s (`176`, `488`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 120, 1, .var 32⟩, ⟨0, 184, 8, .ptr 1 48⟩, ⟨0, 496, 8, .ptr 1 24⟩]

/-- `bump`'s: the cell `ac` at `48(%rsp)` and `96(%rsp)`. -/
def acWords : List Write := [⟨0, 56, 8, acS⟩, ⟨0, 104, 8, acS⟩]

/-- Where the piece writes in the frame and the segment: a callee's return slot, the scratch at
`24`, `48`, `96`, the drain's at `192`, table `0` and `1`'s headers and counts; the segment. -/
def dirty0 : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 56), (0, 56, 64), (0, 104, 112), (0, 200, 304), (0, 1160, 1224), (1, 0, 272)]

/-- A cut of the piece at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (dirty : List (Nat × Nat × Nat) := []) (ret : Nat := 0)
    (labs : List (Label × Nat) := []) (ro : List Nat := []) : Cut2 where
  i := i
  rs := r
  regs := (.rsp, .ptr 0 8) :: regs
  words := frameWords ++ ws
  aliases := al
  dirty := dirty0 ++ dirty
  ret := ret
  labels := labs
  ro := ro

/-- `.LBB520_1506`, the entry: RBX `ac + 1`. -/
def entry : Cut2 := mkCut 9257 rs0 [(.rbx, .bin .add .W64 acS (.lit 1))] acWords (ret := 9352)

/-- `ac`'s page, `ac / 2^16`. -/
def pageIdx : Sym := .bin .shr .W32 acS (.lit 16)

/-- The page table's pointer (ghost 34, the segment's `72`). -/
def ptS : Sym := .var 34

/-- The page's pointer's slot in the page table. -/
def slotAddr : Sym := mkAdd64 (mkAdd64 ptS (mkBin .mul .W64 pageIdx (.lit 8))) (.lit 0)

/-- `.LBB520_1510` past the page's bound, an own cell: region 2 the page's pointer's slot in the
page table (ghost 21). -/
def pageCut : Cut2 :=
  mkCut 9278 (rs0 ++ [(21, 8)]) [(.rax, pageIdx), (.rdi, .ptr 1 0)] (acWords ++ [⟨1, 72, 8, ptS⟩])
    [(slotAddr, 2, 0)]

/-- The cell's offset in its page, `32 (ac mod 2^16)`, as the code forms it. -/
def cellOffS : Sym :=
  .bin .shl .W32 (.un (.zext .W16) .W32 (.un (.bytes 0 2) .W64 acS)) (.lit 5)

/-- The page's pointer (ghost 31). -/
def pageS : Sym := .var 31

/-- The own cell's address, its page's pointer plus its offset. -/
def cellAddrS (pgS : Sym) : Sym := mkAdd64 pgS (mkBin .mul .W64 cellOffS (.lit 1))

/-- `9282`, an own cell: region 2 the cell (ghost 22), RAX its page, RCX its offset; its count at `24`. -/
def cellCut : Cut2 :=
  mkCut 9282 (rs0 ++ [(22, 32)]) [(.rax, pageS), (.rcx, cellOffS), (.rdi, .ptr 1 0)] acWords
    [(cellAddrS pageS, 2, 0)]

/-- The cell's ghosts at the edge from `pageCut`: the page's pointer, the cell's base. -/
def σCell : List (Nat × Sym) :=
  [(31, .load 2 0 8), (22, cellAddrS (.load 2 0 8))]

/-- After `Segment::over` (`9352`): region 2 the overlay cell (ghost 23, RAX). -/
def overRet : Cut2 := mkCut 9352 (rs0 ++ [(23, 32)]) [(.rax, .ptr 2 0)] acWords (ret := 9363)

/-- The pending count's slot, `pending.ptr + 8 len`, as the code forms it. -/
def pendSlotS : Sym := mkAdd64 (mkAdd64 (.load 1 56 8) (mkBin .mul .W64 (.var 36) (.lit 8))) (.lit 0)

/-- The pending count's push (`.LBB520_1522`, 9363), its room there: RBX the length (ghost 36),
EBP `nbump` (ghost 37); region 2 the count's slot (ghost 24). -/
def pendCut : Cut2 :=
  mkCut 9363 (rs0 ++ [(24, 8)]) [(.rbx, .var 36), (.rbp, .un (.zext .W8) .W32 (.var 37))] acWords
    [(pendSlotS, 2, 0)]

/-- `.LBB520_1512` (9294), `MUL`'s table, and `.LBB520_1523` (9374), `XOR`'s: RDX the segment;
`c`'s count at `32(%rsp)` (ghost 38). -/
def tagCut (i : Nat) : Cut2 := mkCut i rs0 [(.rdx, .ptr 1 0)] [⟨0, 40, 8, .var 38⟩]

/-! ## The drain and the row's push, per table -/

/-- A table's directives: `tag` the drain's start, `loop` its head, `body` a fixup's store, `grown`
after `grow_one<Fixup>`, `drained` its end, `mret` after `malloc`, `pushed` the new chunk pushed,
`hdr` the last chunk's header, `row` the row's room;
`off` the table's frame offset, `tb` its `Table` discriminant. -/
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

/-- The drain's words: the row's index (`48(%rsp)`, the table's count, ghost 45), the pending
counts' end (`96(%rsp)`, ghost 44). -/
def drainWords : List Write := [⟨0, 56, 8, .var 45⟩, ⟨0, 104, 8, .var 44⟩]

/-- The drain's head: R13 past pending count `i` (ghost 41), R12 the fixups' length (ghost 42),
R14 its place's `12 len + 9` (ghost 43); region 2 pending count `i` (ghost 25). -/
def loopCut (T : Tbl) : Cut2 :=
  mkCut T.loop (rs0 ++ [(25, 8)]) [(.r12, .var 42), (.r13, .var 41), (.r14, .var 43)] drainWords
    [(.var 41, 2, 8)]

/-- After `grow_one<Fixup>`, its room there. -/
def grownCut (T : Tbl) : Cut2 :=
  mkCut T.grown (rs0 ++ [(25, 8)])
    [(.r12, .var 42), (.r13, .var 41), (.r14, .var 43), (.rbx, .var 46), (.rbp, .var 47)]
    drainWords [(.var 41, 2, 8)]

/-- The fixup's slot, `fixups.ptr + 12 len` (`-9(%rcx,%r14)`). -/
def fixSlotS : Sym := mkAdd64 (.load 1 32 8) (.var 43)

/-- A fixup's store, its room there: EBX the count's place (ghost 46), EBP the cell (ghost 47);
region 3 the fixup's slot (ghost 26). -/
def bodyCut (T : Tbl) : Cut2 :=
  mkCut T.body (rs0 ++ [(25, 8), (26, 12)])
    [(.r12, .var 42), (.r13, .var 41), (.r14, .var 43), (.rbx, .var 46), (.rbp, .var 47)]
    drainWords [(.var 41, 2, 8), (fixSlotS, 3, 9)]

/-- The drain's end: the row's index at `48(%rsp)`; region 2 `malloc`'s GOT slot (ghost 27). -/
def drainedCut (T : Tbl) : Cut2 :=
  mkCut T.drained (rs0 ++ [(27, 8)]) [(.rdx, .ptr 1 0)]
    [⟨0, 56, 8, .var 45⟩, ⟨2, 0, 8, .label "malloc"⟩] (ret := T.mret)
    (labs := [(gotLabel "malloc", 2)]) (ro := [2])

/-- After `malloc` of a chunk: RAX the block (ghost 48). -/
def mretCut (T : Tbl) : Cut2 := mkCut T.mret rs0 [(.rax, .var 48)] [] (ret := T.pushed)

/-- The new chunk's header's slot in the chunks' `Vec`, `outer.ptr + 24 n` (`(%r14,%rax,8)`). -/
def newHdrS (T : Tbl) : Sym :=
  mkAdd64 (.load 0 (T.off + 16) 8)
    (mkBin .mul .W64 (.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 8))

/-- The new chunk's room in the chunks' `Vec`: RBX the block (ghost 48), R13 the chunks' count
`n` (ghost 49); region 2 the header's slot (ghost 28). -/
def pushedCut (T : Tbl) : Cut2 :=
  mkCut T.pushed (rs0 ++ [(28, 24)]) [(.rbx, .var 48), (.r13, .var 49)] [] [(newHdrS T, 2, 0)]

/-- The last chunk's header, `outer.ptr + 24 (n - 1)`: R13 (ghost 50), and R14 plus `8 R12` its
end (R14 the chunks' pointer, ghost 53; R12 `3 n`, ghost 52). -/
def lastAl : List (Sym × Nat × Int) :=
  [(.var 50, 2, 0), (mkAdd64 (.var 53) (mkBin .mul .W64 (.var 52) (.lit 8)), 2, 24)]

/-- The last chunk's header: region 2 (ghost 29). -/
def hdrCut (T : Tbl) : Cut2 :=
  mkCut T.hdr (rs0 ++ [(29, 24)]) [(.r12, .var 52), (.r13, .var 50), (.r14, .var 53)] [] lastAl

/-- The row's slot in the last chunk, `ptr + 24 len` (`(%rax,%rcx,8)`). -/
def rowSlotS : Sym :=
  mkAdd64 (.load 2 8 8)
    (mkBin .mul .W64 (.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 51) (.lit 2))) (.lit 8))

/-- The row's room in the last chunk: RBX its length (ghost 51); region 3 the row's slot
(ghost 30). -/
def rowCut (T : Tbl) : Cut2 :=
  mkCut T.row (rs0 ++ [(29, 24), (30, 24)]) [(.r12, .var 52), (.r13, .var 50), (.r14, .var 53),
    (.rbx, .var 51)] [] (lastAl ++ [(rowSlotS, 3, 0)])

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(9265, 9268), (9267, 9273), (9270, 9349), (9272, 9349), (9277, 9665), (9293, 9374), (9308, 9342),
    (9313, 9331), (9330, 9342), (9336, 9315), (9340, 9315), (9345, 9428), (9348, 9450), (9360, 9363),
    (9373, 9294), (9388, 9421), (9393, 9411), (9410, 9421), (9416, 9395), (9420, 9395), (9424, 9480),
    (9427, 9502), (9434, 10657), (9438, 9441), (9457, 9460), (9479, 9532), (9486, 10657),
    (9490, 9493), (9509, 9512)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
