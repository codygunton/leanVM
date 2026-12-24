module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Cuts

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's prior words: the cuts

From `.LBB520_1308` (7823) to `place_value`'s return (7929): `get` of each of the `n` cells
(`n = (2c + 35) >> 4`, RBP) by an inlined `Segment::observe`, its word's two low limbs stored at
`pp + 16 j` (RBX) of the prior words' block, `j` in R14; then
`place_value(&528(%rsp), pp, n, &848(%rsp), 2c)`.

Each `observe` is a `PutKit` piece (`GetKit`'s convention) over the loop's head (7839) as its
entry; the cell `t` is read from the cells' block. Its cuts carry RBX, R14, RBP as the piece's own
ghosts `60`, `61`, `62`. A second piece starts where the observe is done (7832), with the prior
slot `pp + 16 j` as region 2.

| cut | directive | what |
|---|---|---|
| `st0` | 7823 (`.LBB520_1308`) | RBP `n`; the prior words' pointer at `144` |
| `hd` | 7839 (`.LBB520_1312`) | an iteration: R14 `j`, the cells' block (region 2, read-only) |
| `own1` | 7843 | R13 the cell `t`, RDI the segment: the own test |
| `pgO`, `cellO` | 7852, 7855 | the first own range's page slot, its cell |
| `pg2` | 7879 | the second own range's page slot |
| `overR` | 7870 | back from `Segment::over` |
| `cell` | 7880 (`.LBB520_1320`) | the slot's cell, R12B the not-own flag |
| `ev`, `evRet`, `evR`, `evS` | 7900, 7907, 7908, 7912 | the event `Unwritten(t)` |
| `obs` | 7832 (`.LBB520_1311`) | the observe done, the word's two low lanes at `48(%rsp)` |
| `obsT` | 7832 | the store's piece: the prior slot (region 2) at RBX |
| `pv` | 7917 (`.LBB520_1329`) | the prior words done: on to `place_value` |

The page-index panics (7850, 7875, to `.LBB520_1689`, 10607) are dead: an own cell lies in the
pages (`Side.ownPaged`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- Where the observe writes (offsets from `R - 8`): the return slot, the word's two lanes at
`48(%rsp)`; the segment. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 56, 72), (1, 0, 272)]

/-- A born region 2 of 32 bytes (the slot's cell, the new event), dirty whole. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- The loop's registers: RBX the prior slot (ghost 60), R14 `j` (61), RBP `n` (62). -/
def loopRegs : List (Reg64 × Sym) := [(.rbx, .var 60), (.r14, .var 61), (.rbp, .var 62)]

/-- An observe cut at `i`: RSP `R`, the registers `regs`, the loop's, R15 kept; `48(%rsp)`
16-aligned (the lanes' `vmovdqa`). -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := (.rsp, .ptr 0 8) :: regs ++ loopRegs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := [alignFactAt 0 56 16]
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- The segment's address at `0(%rsp)`. -/
def segW : Write := ⟨0, 8, 8, .ptr 1 0⟩

/-- The segment's words the own test reads: the own ranges (ghosts 40 to 43), the page table
(45, 46). -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- The word's two low lanes at `48(%rsp)` (ghosts 24, 25). -/
def laneWords : List Write := [⟨0, 56, 8, .var 24⟩, ⟨0, 64, 8, .var 25⟩]

/-! ## The loop's head -/

/-- The segment's words a piece's start states (`PutKit.startSeg`). -/
def startSeg : List Write :=
  [⟨1, 248, 8, .var 44⟩, ⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩,
    ⟨1, 236, 4, .var 43⟩, ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩]

/-- 7823, `.LBB520_1308`: RBP `n` (ghost 62), the prior words' pointer at `144` (ghost 60). -/
def st0 : Cut2 where
  i := 7823
  rs := rs
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 62), (.r15, .var 15)]
  words := segW :: ⟨0, 152, 8, .var 60⟩ :: startSeg

/-- 7839, `.LBB520_1312`, an iteration: RBX the slot (ghost 60), R14 `j` (61, below `4`), RBP `n`
(62); the cells' block (region 2, ghost 63, read-only) at `96`; the segment's words. -/
def hd : Cut2 where
  i := 7839
  rs := rs ++ [(63, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 60), (.r14, .var 61), (.rbp, .var 62), (.r15, .var 15)]
  words := segW :: ⟨0, 104, 8, .ptr 2 0⟩ :: segWords
  bounds := [(.var 61, 4)]
  ro := [2]

/-! ## The observe -/

/-- 7843, the own test: R13 the cell (ghost 33), RDI the segment; `over` returns to 7870. -/
def own1 : Cut2 :=
  mkCut 7843 rs [(.rdi, .ptr 1 0), (.r13, .var 33)] (segW :: segWords) (ret := 7870)

/-- The page table's slot's address, `pgt + 8 (t >> 16)` (`PutKit.pg_leaf`'s). -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- 7852, the first range's own cell: its page's slot (region 2, ghost 21); RAX the page's
index, RCX the page table. -/
def pgO : Cut2 :=
  mkCut 7852 (rs ++ [(21, 8)])
    [(.rax, .var 37), (.rcx, .var 45), (.rdi, .ptr 1 0), (.r13, .var 33)] (segW :: segWords)
    [(slotSym, 2, 0)] (ro := [2])

/-- The first range's own cell's address, the page's pointer (ghost 48) and its offset. -/
def cellOSym : Sym := mkAdd64 (mkAdd64 (.var 48) (mkBin .mul .W64 (.var 36) (.lit 1))) (.lit 0)

/-- 7855, the first range's own cell (region 2, ghost 22, born): RAX the page's pointer, RCX the
cell's offset in its page. -/
def cellO : Cut2 :=
  mkCut 7855 (rs ++ [(22, 32)])
    [(.rax, .var 48), (.rcx, .var 36), (.rdi, .ptr 1 0), (.r13, .var 33)] (segW :: segWords)
    [(cellOSym, 2, 0)] (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- 7879, the second range's own cell: its page's slot (region 2, ghost 21); RAX the cell's offset
in its page, RCX the page's index, RDX the page table, R12B the not-own flag. -/
def pg2 : Cut2 :=
  mkCut 7879 (rs ++ [(21, 8)])
    [(.r12, .var 34), (.rax, .var 36), (.rcx, .var 37), (.rdx, .var 45), (.rdi, .ptr 1 0),
      (.r13, .var 33)] (segW :: segWords) [(slotSym, 2, 0)] (ro := [2])

/-- 7870, back from `Segment::over`: as `cell`. -/
def overR : Cut2 :=
  mkCut 7870 (rs ++ [(22, 32)]) [(.r12, .var 34), (.rax, .ptr 2 0), (.r13, .var 33)] [segW]
    (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- 7880, `.LBB520_1320`, the slot's cell (region 2, ghost 22, at RAX, born); R12B the not-own
flag. -/
def cell : Cut2 :=
  mkCut 7880 (rs ++ [(22, 32)]) [(.r12, .var 34), (.rax, .ptr 2 0), (.r13, .var 33)] [segW]
    (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- 7900, `.LBB520_1326`, the event `Unwritten(t)`; `grow_one<Event>` returns to 7907. -/
def ev : Cut2 := mkCut 7900 rs [(.r13, .var 33)] (segW :: laneWords) (ret := 7907)

/-- 7907, back from `grow_one<Event>`: R12 the events' length (ghost 38). -/
def evRet : Cut2 := mkCut 7907 rs [(.r12, .var 38), (.r13, .var 33)] (segW :: laneWords)

/-- 7908, `.LBB520_1328`, the events' `Vec` with room: R12 the length, RDX the segment. -/
def evR : Cut2 :=
  mkCut 7908 rs [(.r12, .var 38), (.r13, .var 33), (.rdx, .ptr 1 0)] (segW :: laneWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`. -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- 7912, the new event's 32 bytes (region 2, ghost 23, born): RAX the events' pointer, RCX
`32 len`, RDX the segment. -/
def evS : Cut2 :=
  mkCut 7912 (rs ++ [(23, 32)])
    [(.r12, .var 38), (.r13, .var 33), (.rax, .var 39), (.rcx, .bin .shl .W64 (.var 38) (.lit 5)),
      (.rdx, .ptr 1 0)] (segW :: laneWords) [(evSym, 2, 0)] (born := [2])

/-- 7832, `.LBB520_1311`, the observe done: the word's two low lanes at `48(%rsp)`. -/
def obs : Cut2 := mkCut 7832 rs [] (segW :: laneWords)

/-! ## The store -/

/-- 7832 as the store's piece's start: the prior slot (region 2, ghost 60) at RBX; the lanes at
`48(%rsp)` (ghosts 64, 65), the prior words' pointer at `144` (66), `2c` at `1320` (67). -/
def obsT : Cut2 where
  i := 7832
  rs := rs ++ [(60, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 2 0), (.r14, .var 61), (.rbp, .var 62), (.r15, .var 15)]
  words := [segW, ⟨0, 56, 8, .var 64⟩, ⟨0, 64, 8, .var 65⟩, ⟨0, 152, 8, .var 66⟩,
    ⟨0, 1328, 8, .var 67⟩]
  bounds := [alignFactAt 0 56 16]

/-- 7917, `.LBB520_1329`, the prior words done: RBP `n` (ghost 62); the prior words' pointer at
`144` (66), `2c` at `1320` (67). -/
def pv : Cut2 where
  i := 7917
  ret := 7929
  rs := rs
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 62), (.r15, .var 15)]
  words := segW :: ⟨0, 152, 8, .var 66⟩ :: ⟨0, 1328, 8, .var 67⟩ :: startSeg

/-- The jumps of the paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(7825, 7921), (7828, 7839), (7838, 7917), (7844, 7860), (7846, 7860), (7850, 10607),
    (7858, 7829), (7859, 7832), (7867, 7871), (7870, 7880), (7875, 10607), (7885, 7897),
    (7887, 7832), (7889, 7829), (7892, 7900), (7895, 7829), (7896, 7900), (7899, 7832),
    (7904, 7908), (7916, 7832), (7920, 7923)]

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
