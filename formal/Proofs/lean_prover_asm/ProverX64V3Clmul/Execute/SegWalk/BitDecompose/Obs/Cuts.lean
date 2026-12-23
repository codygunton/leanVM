module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), to the loop: the cuts

From the handler's entry `.LBB520_68` (directive 467) to the loop's head (2953) or the hint loop's
next hint (250): the value's cell `t = fp + value` (`OutOfMemory` past `MAX_CELLS` through
`ExecError::new`, to the error exit 9593), its word read by an inlined `Segment::observe`, the
bits' base (`heap_base` for a heap destination; `OutOfMemory`, or `heap_base`'s fault, through the
shared `ExecError::new` at 10164 to the error exit 9580). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `467` (`entry`): RDI the hint, R10 the segment; `nbits > 192` panics (`.LBB520_1684`);
- `481` (`afterErr`), `9593` (`exitErr`): after `ExecError::new` (the value's cell past
  `MAX_CELLS`), the error exit;
- `485` (`.LBB520_72`, `own1`): RBX `t`, the first own range's test;
- `497` (`pgO`), `500` (`cellO`): an own cell of the first range, its page's slot, the cell;
- `1830` (`pg2`): an own cell of the second range, its page's slot; `1831` (`.LBB520_323`, `cell`):
  the slot's cell (from `pg2`, or from `Segment::over`'s return `1506`, `overR`), BPL the not-own
  flag;
- `2877` (`.LBB520_497`, `ev`): the event `Unwritten(t)`; `grow_one<Event>` returns to `2885`
  (`.LBB520_499`, `evR`); `2890` (`evS`): the new event's slot;
- `2894` (`.LBB520_500`, `obs`): the observe done, the word's lanes at `48(%rsp)`, `56`, `24`;
  `2896` (`hintR`): the hint read again (RAX, from `32(%rsp)`);
- `2909` (`afterHB`): back from `heap_base`, its result at `192(%rsp)`; `2917` (`reHB`): the hint
  read again;
- `10165` (`afterErr2`), `9580` (`exitErr2`): after the shared `ExecError::new`, the error exit;
- `2953`, the loop's head (`Body.head`); `250`, the next hint.

The kit's convention (`PutKit`): region 0 the frame from `R - 8` (ghost 17), region 1 the segment
(ghost 20); `30` to `32` the word `put` writes (none here: zero), `33` the cell `t`, `34` the
not-own flag, `36`, `37` the cell's offset in its page and the page's index, `38`, `39` the
events' length and pointer, `40` to `43` the own ranges, `44` `used`, `45`, `46` the page table and
its length; `21`, `22`, `23` the page's slot, the cell, the new event (region 2). The handler's own
(from `50`): the hint `q` (`50`, region 2's base where the hint is a region), its value (`51`),
`nbits` (`52`), the bits' tag and offset (`53`, `54`), `fp` (`55`), the program (`56`) and the pc
(`57`), the next segment's first frame (`58`, `59`); the page's pointer on the first range's path
(`48`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- With the hint (ghost 50) as region 2. -/
def rsH : List (Nat × Nat) := rs ++ [(50, 24)]

/-- The loop's locals: the segment (`0(%rsp)`), the hint (`32`), `fp` (`64`), the program (`128`,
`88`) and the pc (`136`, `12`). -/
def frameWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 40, 8, .var 50⟩, ⟨0, 72, 8, .var 55⟩, ⟨0, 136, 8, .var 56⟩,
    ⟨0, 144, 4, .var 57⟩, ⟨0, 96, 8, .var 56⟩, ⟨0, 20, 4, .var 57⟩]

/-- The hint's fields: the value (`4`), `nbits` (`8`), the bits' tag (`12`) and offset (`16`). -/
def hintWords : List Write :=
  [⟨2, 4, 4, .var 51⟩, ⟨2, 8, 4, .var 52⟩, ⟨2, 12, 4, .var 53⟩, ⟨2, 16, 4, .var 54⟩]

/-- The segment's words the observe reads: the own ranges, the page table, the next segment's
first frame. -/
def segWords : List Write :=
  [⟨1, 224, 4, .var 40⟩, ⟨1, 228, 4, .var 41⟩, ⟨1, 232, 4, .var 42⟩, ⟨1, 236, 4, .var 43⟩,
    ⟨1, 72, 8, .var 45⟩, ⟨1, 80, 8, .var 46⟩, ⟨1, 240, 4, .var 58⟩, ⟨1, 244, 4, .var 59⟩]

/-- Where the handler writes: a callee's return slot, `24(%rsp)` to `48`, the word at `48`, the
error at `192`, the fault at `528`, `heap_base`'s copy at `848`, the bits' base at `1144`, the
segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 48), (0, 56, 72), (0, 200, 304), (0, 536, 624), (0, 856, 920),
    (0, 1152, 1160), (1, 0, 272)]

/-- The 16-aligned frame word the observe writes with `vmovdqa`: `48(%rsp)`. -/
def frameAligned : List (Sym × Nat) := [alignFactAt 0 56 16]

/-- A cut at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := frameAligned
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- The words of the observe's cuts: the frame's, the segment's. -/
def words : List Write := frameWords ++ segWords

/-- `.LBB520_68`, the handler's entry: RDI the hint, R10 the segment. -/
def entry : Cut2 :=
  mkCut 467 rsH [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0)]
    (words ++ hintWords) (ro := [2]) (ret := 481)

/-- After `ExecError::new` (the value's cell past `MAX_CELLS`): the error's word (ghost 40) and
its `u32` at `200(%rsp)` (ghost 42). -/
def afterErr : Cut2 :=
  mkCut 481 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_1550`, the error exit: RAX the error's word, RBX its `u32`. -/
def exitErr : Cut2 :=
  mkCut 9593 rs [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_72`: RBX the cell `t`. -/
def own1 : Cut2 := mkCut 485 rs [(.rsp, .ptr 0 8), (.rbx, .var 33)] words

/-- The page table's slot's address, `pgt + 8 (t >> 16)` (`PutKit.pg_leaf`'s). -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 497, the first range's own cell: its page's slot (region 2, ghost 21); RAX the
page's index, RCX `t`'s `u32`, RDX the page table. -/
def pgO : Cut2 :=
  mkCut 497 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 37), (.rcx, .un .trunc .W32 (.var 33)),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] words [(slotSym, 2, 0)] (ro := [2])

/-- The first range's own cell's address, the page's pointer (ghost 48) and its offset. -/
def cellOSym : Sym := mkAdd64 (mkAdd64 (.var 48) (mkBin .mul .W64 (.var 36) (.lit 1))) (.lit 0)

/-- Directive 500, the first range's own cell (region 2, ghost 22, born): RAX the page's pointer,
RCX the cell's offset in its page. -/
def cellO : Cut2 :=
  mkCut 500 (rs ++ [(22, 32)]) [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 48), (.rcx, .var 36)]
    words [(cellOSym, 2, 0)] (born := [2])

/-- Directive 1830, the second range's own cell: its page's slot (region 2, ghost 21); RAX the
cell's offset in its page, RCX the page's index, RDX the page table, BPL the not-own flag. -/
def pg2 : Cut2 :=
  mkCut 1830 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .var 36), (.rcx, .var 37),
      (.rdx, .var 45)] words [(slotSym, 2, 0)] (ro := [2])

/-- The cell's bytes, dirty: `over` may have entered it. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- Directive 1506, back from `Segment::over`: as `cell`. -/
def overR : Cut2 :=
  mkCut 1506 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    frameWords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- `.LBB520_323`, the slot's cell (region 2, ghost 22, at RAX, born, dirty); BPL the not-own
flag. -/
def cell : Cut2 :=
  mkCut 1831 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    frameWords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- The word the observe left at `48(%rsp)`, `56`, `24`: ghosts `24`, `25`, `26`. -/
def valWords : List Write := [⟨0, 56, 8, .var 24⟩, ⟨0, 64, 8, .var 25⟩, ⟨0, 32, 8, .var 26⟩]

/-- `.LBB520_497`, the event `Unwritten(t)`; `grow_one<Event>` returns to 2885. -/
def ev : Cut2 :=
  mkCut 2877 rs [(.rsp, .ptr 0 8), (.rbx, .var 33)] (frameWords ++ valWords) (ret := 2885)

/-- `.LBB520_499`, the events' `Vec` with room: R14 the length (ghost 38). -/
def evR : Cut2 :=
  mkCut 2885 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 38)] (frameWords ++ valWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`
(`PutKit.evSlot_leaf`'s). -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 2890, the new event's 32 bytes (region 2, ghost 23, born): RAX the events' pointer,
RCX `32 len`, RDX the segment. -/
def evS : Cut2 :=
  mkCut 2890 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 38), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)] (frameWords ++ valWords)
    [(evSym, 2, 0)]
    (born := [2])

/-- `.LBB520_500`, the observe done. -/
def obs : Cut2 := mkCut 2894 rs [(.rsp, .ptr 0 8)] (frameWords ++ valWords)

/-- Directive 2896, the hint (region 2, new: its fields are read as loads) read again: RAX its
address. -/
def hintR : Cut2 :=
  mkCut 2896 rsH [(.rsp, .ptr 0 8), (.rax, .var 50)] (frameWords ++ valWords)
    [(.var 50, 2, 0)] (ro := [2]) (ret := 2909)

/-- Directive 2909, back from `heap_base`: its result's tag (ghost 27) and base (ghost 47), the
low `u32`s of the words at `192(%rsp)` and `196` (a call's memory result is a word); RBX `nbits`
(ghost 29). -/
def afterHB : Cut2 :=
  mkCut 2909 rs [(.rsp, .ptr 0 8), (.rbx, .var 29)]
    (frameWords ++ valWords ++ [⟨0, 200, 8, .var 27⟩, ⟨0, 204, 8, .var 47⟩]) (ret := 10165)

/-- Directive 2917, the hint (region 2, new) read again after `heap_base`: RAX its address, RDX the
heap's base (ghost 49). -/
def reHB : Cut2 :=
  mkCut 2917 rsH [(.rsp, .ptr 0 8), (.rax, .var 50), (.rdx, .var 49)] (frameWords ++ valWords)
    [(.var 50, 2, 0)] (ro := [2])

/-- `.LBB520_511`, the loop's head (2953) on entry: R13 `0`, the observe's word, `nbits` at
`32(%rsp)` (ghost 29), the bits' base at `1144(%rsp)` (ghost 49). -/
def headO : Cut2 :=
  mkCut 2953 rs [(.rsp, .ptr 0 8), (.r13, .lit 0)]
    (⟨0, 8, 8, .ptr 1 0⟩ :: valWords ++ [⟨0, 40, 8, .var 29⟩, ⟨0, 1152, 8, .var 49⟩])

/-- `.LBB520_1684`, the `nbits > 192` panic's block (`core::panicking::panic_fmt`). -/
def panicE : Cut2 := mkCut 10587 rs [(.rsp, .ptr 0 8)] [] (ret := 10599)

/-- `.LBB520_1559`, `OutOfMemory` of the bits' run (or the heap pointer's cell), on its way to the
shared `ExecError::new` (10164). -/
def errH : Cut2 := mkCut 9678 rs [(.rsp, .ptr 0 8)] frameWords (ret := 10165)

/-- After the shared `ExecError::new` (10164): the error's word (ghost 40). -/
def afterErr2 : Cut2 :=
  mkCut 10165 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- `.LBB520_1586`, the shared error exit. -/
def exitErr2 : Cut2 := mkCut 9580 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- The handler's exit to the next hint. -/
def exitNext : Cut2 := mkCut 250 rs [(.rsp, .ptr 0 8)] frameWords

/-- The jumps of the handler's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(469, 10587), (473, 485), (484, 9593), (488, 1495), (490, 1495), (494, 9665), (505, 1849),
    (506, 2894), (1502, 1821), (1506, 1831), (1825, 9665), (1838, 2874), (1840, 2894),
    (1842, 1849), (1845, 2877), (1848, 2877), (1852, 2894), (2876, 2894), (2881, 2885),
    (2899, 2919), (2902, 9678), (2912, 10145), (2915, 9678), (2918, 2924), (2923, 9678),
    (2928, 250), (2932, 2953), (9680, 10151), (10165, 9580), (10591, 10596)]

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs
