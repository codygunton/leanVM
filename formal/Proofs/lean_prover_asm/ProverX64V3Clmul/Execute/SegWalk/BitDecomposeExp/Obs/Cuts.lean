module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Cuts

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler (x86-64), to the loop: the cuts

From the handler's entry `.LBB520_173` (directive 1039) to the loop's head (3579) or the hint
loop's next hint (250): the value's cell `t = fp + value` (`OutOfMemory` past `MAX_CELLS` through
`ExecError::new`, to the error exit 9593), its word read by an inlined `Segment::observe` into
R12, R14, R13, the word in `K` (else `NotInK`, through `ExecError::new` to the error exit 10190),
its logarithm below `2^nbits` by `bounded_dlog` (else `NotAGPower`, to the error exit 10233), the
bits' base (`heap_base` for a heap destination; `OutOfMemory`, or `heap_base`'s fault, through
`ExecError::new` at 10220 to the error exit 9580). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `1039` (`entry`): RDI the hint, R10 the segment;
- `1051` (`afterErr`), `9593` (`exitErr`): after `ExecError::new` (the value's cell past
  `MAX_CELLS`), the error exit;
- `1055` (`.LBB520_176`, `own1`): RBX `t`, the first own range's test;
- `1067` (`pgO`), `1070` (`cellO`): an own cell of the first range, its page's slot, the cell;
- `1769` (`pg2`): an own cell of the second range, its page's slot; `1770` (`.LBB520_307`,
  `cell`): the slot's cell (from `pg2`, or from `Segment::over`'s return `1482`, `overR`), BPL the
  not-own flag;
- `2552` (`.LBB520_444`, `ev`): the event `Unwritten(t)`; `grow_one<Event>` returns to `2560`
  (`.LBB520_446`, `evR`); `2565` (`evS`): the new event's slot;
- `3506` (`.LBB520_650`, `obs`): the observe done, the word's lanes in R12, R14, R13; `3511`
  (`hintD`): the hint read again, `bounded_dlog`'s call;
- `9765` (`.LBB520_1572`, `errK`): the word not in `K`; `9779` (`afterErrK`), `10190` (`exitErrK`);
- `3516` (`afterDlog`): back from `bounded_dlog`, its result at `848(%rsp)`; `3523` (`hintH`):
  the hint read again, `heap_base`'s call for a heap destination;
- `9831` (`.LBB520_1578`, `errD`): no logarithm; `9842` (`afterErrD`), `10233` (`exitErrD`);
- `3535` (`afterHB`): back from `heap_base`, its result at `192(%rsp)`;
- `10207` (`.LBB520_1613`, `errB`): the bits' fault; `10221` (`afterErrB`), `9580` (`exitErrB`);
- `3579`, the loop's head (`Body.head`); `250`, the next hint.

The kit's convention (`PutKit`): region 0 the frame from `R - 8` (ghost 17), region 1 the segment
(ghost 20); `33` the cell `t`, `34` the not-own flag, `36`, `37` the cell's offset in its page and
the page's index, `38`, `39` the events' length and pointer, `40` to `43` the own ranges, `44`
`used`, `45`, `46` the page table and its length; `21`, `22`, `23` the page's slot, the cell, the
new event (region 2). The word's lanes `24`, `25`, `26`. The handler's own (`ObsKit`): the hint
`q` (`50`, region 2's base where the hint is a region), `fp` (`55`), the program (`56`) and the pc
(`57`), the next segment's first frame (`58`, `59`), the hint's value (`60`), `nbits` (`61`), the
bits' tag and offset (`62`, `63`); the page's pointer on the first range's path (`48`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- With the hint's 24 bytes (ghost 50) as region 2. -/
def rsH : List (Nat × Nat) := ObsKit.rsH 24

/-- The loop's locals (`ObsKit.frameWords`). -/
abbrev frameWords : List Write := ObsKit.frameWords

/-- The hint's fields: the value (`4`, ghost 60), `nbits` (`8`, 61), the bits' tag (`12`, 62) and
offset (`16`, 63). -/
def hintWords : List Write := ObsKit.hintWords [(4, 4, 0), (8, 4, 0), (12, 4, 0), (16, 4, 0)]

/-- Where the handler writes (`Contract.fwRs`, offsets from `R - 8`): a callee's return slot, the
logarithm's lanes at `24(%rsp)` and `48`, the error at `192`, the fault at `528`,
`bounded_dlog`'s result at `848`, the bits' base at `1136`; the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 40), (0, 40, 48), (0, 56, 64), (0, 200, 304), (0, 536, 624),
    (0, 856, 920), (0, 1144, 1152), (1, 0, 272)]

/-- A born region 2 of 32 bytes (the slot's cell, the new event), dirty whole. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- A cut at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := []
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- The words of the observe's cuts: the frame's, the segment's. -/
def words : List Write := frameWords ++ ObsKit.segWords

/-- `.LBB520_173`, the handler's entry: RDI the hint, R10 the segment. -/
def entry : Cut2 :=
  mkCut 1039 rsH [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0)]
    (words ++ hintWords) (ro := [2]) (ret := 1051)

/-- After `ExecError::new` (the value's cell past `MAX_CELLS`): the error's word (ghost 40) and
its `u32` at `200(%rsp)` (ghost 42). -/
def afterErr : Cut2 :=
  mkCut 1051 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_1550`, the error exit: RAX the error's word, RBX its `u32`. -/
def exitErr : Cut2 :=
  mkCut 9593 rs [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_176`: RBX the cell `t`; `Segment::over` returns to 1482. -/
def own1 : Cut2 := mkCut 1055 rs [(.rsp, .ptr 0 8), (.rbx, .var 33)] words (ret := 1482)

/-- The page table's slot's address, `pgt + 8 (t >> 16)` (`PutKit.pg_leaf`'s). -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 1067, the first range's own cell: its page's slot (region 2, ghost 21); RAX the
page's index, RCX `t`'s `u32`, RDX the page table. -/
def pgO : Cut2 :=
  mkCut 1067 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 37), (.rcx, .un .trunc .W32 (.var 33)),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] words [(slotSym, 2, 0)] (ro := [2])

/-- The first range's own cell's address, the page's pointer (ghost 48) and its offset. -/
def cellOSym : Sym := mkAdd64 (mkAdd64 (.var 48) (mkBin .mul .W64 (.var 36) (.lit 1))) (.lit 0)

/-- Directive 1070, the first range's own cell (region 2, ghost 22, born): RAX the page's
pointer, RCX the cell's offset in its page. -/
def cellO : Cut2 :=
  mkCut 1070 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 48), (.rcx, .var 36), (.rdi, .ptr 1 0)]
    words [(cellOSym, 2, 0)] (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 1769, the second range's own cell: its page's slot (region 2, ghost 21); RAX the
cell's offset in its page, RCX the page's index, RDX the page table, BPL the not-own flag. -/
def pg2 : Cut2 :=
  mkCut 1769 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .var 36), (.rcx, .var 37),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] words [(slotSym, 2, 0)] (ro := [2])

/-- Directive 1482, back from `Segment::over`: as `cell`. -/
def overR : Cut2 :=
  mkCut 1482 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    frameWords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- `.LBB520_307`, the slot's cell (region 2, ghost 22, at RAX, born); BPL the not-own flag. -/
def cell : Cut2 :=
  mkCut 1770 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    frameWords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- The word's lanes in R12, R14, R13: ghosts `24`, `25`, `26`. -/
def laneRegs : List (Reg64 × Sym) := [(.r12, .var 24), (.r14, .var 25), (.r13, .var 26)]

/-- `.LBB520_444`, the event `Unwritten(t)`; `grow_one<Event>` returns to 2560. -/
def ev : Cut2 :=
  mkCut 2552 rs ([(.rsp, .ptr 0 8), (.rbx, .var 33)] ++ laneRegs) frameWords (ret := 2560)

/-- `.LBB520_446`, the events' `Vec` with room: RBP the length (ghost 38). -/
def evR : Cut2 :=
  mkCut 2560 rs ([(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 38)] ++ laneRegs) frameWords

/-- The new event's address, the events' pointer (ghost 39) and `32 len`
(`PutKit.evSlot_leaf`'s). -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 2565, the new event's 32 bytes (region 2, ghost 23, born): RAX the events' pointer,
RCX `32 len`, RDX the segment. -/
def evS : Cut2 :=
  mkCut 2565 (rs ++ [(23, 32)])
    ([(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 38), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)] ++ laneRegs) frameWords
    [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_650`, the observe done: the word's lanes in R12, R14, R13. -/
def obs : Cut2 := mkCut 3506 rs ((.rsp, .ptr 0 8) :: laneRegs) frameWords

/-- Directive 3511, the hint (region 2) read again: RAX its address, R12 the word's first lane;
`bounded_dlog` returns to 3516. -/
def hintD : Cut2 :=
  mkCut 3511 rsH [(.rsp, .ptr 0 8), (.rax, .var 50), (.r12, .var 24)] frameWords
    [(.var 50, 2, 0)] (ro := [2]) (ret := 3516)

/-- `.LBB520_1572`, the word not in `K`; `ExecError::new` returns to 9779. -/
def errK : Cut2 := mkCut 9765 rs ((.rsp, .ptr 0 8) :: laneRegs) frameWords (ret := 9779)

/-- After `ExecError::new` (`NotInK`): the error's word (ghost 40). -/
def afterErrK : Cut2 := mkCut 9779 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- `.LBB520_1611`, the error exit of `NotInK`. -/
def exitErrK : Cut2 := mkCut 10190 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- `bounded_dlog`'s result at `848(%rsp)`: its tag (ghost 27) and the logarithm's lanes (ghosts
28, 29). -/
def dlogWords : List Write := [⟨0, 856, 8, .var 27⟩, ⟨0, 872, 8, .var 28⟩, ⟨0, 880, 8, .var 29⟩]

/-- Directive 3516, back from `bounded_dlog`: its result at `848(%rsp)`; R12 the word's first
lane, `bounded_dlog`'s argument. -/
def afterDlog : Cut2 :=
  mkCut 3516 rs [(.rsp, .ptr 0 8), (.r12, .var 24)] (frameWords ++ dlogWords)

/-- `.LBB520_1578`, no logarithm: R12 the word's first lane, the fault's; `ExecError::new` returns
to 9842. -/
def errD : Cut2 := mkCut 9831 rs [(.rsp, .ptr 0 8), (.r12, .var 24)] frameWords (ret := 9842)

/-- After `ExecError::new` (`NotAGPower`): the error's word (ghost 40). -/
def afterErrD : Cut2 := mkCut 9842 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- `.LBB520_1615`, the error exit of `NotAGPower`. -/
def exitErrD : Cut2 := mkCut 10233 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- The logarithm's lanes at `48(%rsp)` and `24(%rsp)`. -/
def nWords : List Write := [⟨0, 56, 8, .var 28⟩, ⟨0, 32, 8, .var 29⟩]

/-- Directive 3523, the hint (region 2) read again: RAX its address; `heap_base` returns to
3535. -/
def hintH : Cut2 :=
  mkCut 3523 rsH [(.rsp, .ptr 0 8), (.rax, .var 50)] (frameWords ++ nWords) [(.var 50, 2, 0)]
    (ro := [2]) (ret := 3535)

/-- Directive 3535, back from `heap_base`: its result's tag (ghost 27) and base (ghost 47), the
low `u32`s of the words at `192(%rsp)` and `196` (a call's memory result is a word); RBX `nbits`
as read from the hint (ghost 35). -/
def afterHB : Cut2 :=
  mkCut 3535 rs [(.rsp, .ptr 0 8), (.rbx, .var 35)]
    (frameWords ++ nWords ++ [⟨0, 200, 8, .var 27⟩, ⟨0, 204, 8, .var 47⟩])

/-- Directive 3543, the hint (region 2) read again after `heap_base`: RAX its address, RDX the
heap's base (ghost 49). -/
def reHB : Cut2 :=
  mkCut 3543 rsH [(.rsp, .ptr 0 8), (.rax, .var 50), (.rdx, .var 49)] (frameWords ++ nWords)
    [(.var 50, 2, 0)] (ro := [2])

/-- `.LBB520_665`, the loop's head (3579) on entry: RBP `0`, the segment at `0(%rsp)`, the
logarithm's lanes, `nbits` at `32(%rsp)` (ghost 35), the bits' base at `1136(%rsp)` (ghost 49). -/
def headO : Cut2 :=
  mkCut 3579 rs [(.rsp, .ptr 0 8), (.rbp, .lit 0)]
    (⟨0, 8, 8, .ptr 1 0⟩ :: nWords ++ [⟨0, 40, 8, .var 35⟩, ⟨0, 1144, 8, .var 49⟩])

/-- The handler's exit to the next hint (250). -/
def exitNext : Cut2 := mkCut 250 rs [(.rsp, .ptr 0 8)] frameWords

/-- `.LBB520_1613`, the bits' fault: its tag in EAX (ghost 49); `ExecError::new` returns to
10221. -/
def errB : Cut2 :=
  mkCut 10207 rs [(.rsp, .ptr 0 8), (.rax, .var 49)] frameWords (ret := 10221)

/-- After the shared `ExecError::new` (10220): the error's word (ghost 40). -/
def afterErrB : Cut2 := mkCut 10221 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- `.LBB520_1586`, the shared error exit. -/
def exitErrB : Cut2 := mkCut 9580 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- The jumps of the handler's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(1043, 1055), (1054, 9593), (1058, 1471), (1060, 1471), (1064, 9665), (1074, 3504),
    (1075, 3506), (1478, 1760), (1482, 1770), (1764, 9665), (1776, 2549), (1778, 3506),
    (1780, 3502), (1783, 2552), (1786, 2552), (1789, 3506), (2551, 3506), (2556, 2560),
    (2569, 3506), (3509, 9765), (3517, 9831), (3526, 3545), (3529, 9707), (3538, 10201),
    (3541, 9707), (3544, 3550), (3549, 9707), (3554, 250), (3558, 3579), (9709, 10207),
    (9779, 10190), (9842, 10233), (10221, 9580)]

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs
