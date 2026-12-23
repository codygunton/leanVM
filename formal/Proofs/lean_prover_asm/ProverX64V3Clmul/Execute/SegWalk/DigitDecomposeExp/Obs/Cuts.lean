module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Cuts

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), to `bounded_dlog`: the cuts

From the handler's entry `.LBB520_45` (directive 347): the value's cell `t = fp + value`
(`OutOfMemory` past `MAX_CELLS` through `ExecError::new`, to the error exit 9593), its word read by
an inlined `Segment::observe` into R12, R14, R13, the word in `K` (else `NotInK`, through
`ExecError::new` to the error exit 10190), its logarithm below `2^nbits` by `bounded_dlog` (else
`NotAGPower`, to the error exit 10233), the logarithm stored and the hint read again (`hintS`).
`BitDecomposeExp.Obs.Cuts`'s path, at this handler's directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `347` (`entry`): RDI the hint, R10 the segment;
- `359` (`afterErr`), `9593` (`exitErr`): after `ExecError::new` (the value's cell past
  `MAX_CELLS`), the error exit;
- `363` (`.LBB520_48`, `own1`): RBX `t`, the first own range's test;
- `375` (`pgO`), `378` (`cellO`): an own cell of the first range, its page's slot, the cell;
- `1634` (`pg2`): an own cell of the second range, its page's slot; `1635` (`.LBB520_276`,
  `cell`): the slot's cell (from `pg2`, or from `Segment::over`'s return `1375`, `overR`), BPL the
  not-own flag;
- `2240` (`.LBB520_387`, `ev`): the event `Unwritten(t)`; `grow_one<Event>` returns to `2248`
  (`.LBB520_389`, `evR`); `2253` (`evS`): the new event's slot;
- `3404` (`.LBB520_626`, `obs`): the observe done, the word's lanes in R12, R14, R13; `3409`
  (`hintD`): the hint read again, `bounded_dlog`'s call;
- `9735` (`.LBB520_1570`, `errK`): the word not in `K`; `9749` (`afterErrK`), `10190` (`exitErrK`);
- `3414` (`afterDlog`): back from `bounded_dlog`, its result at `848(%rsp)`;
- `9819` (`.LBB520_1577`, `errD`): no logarithm; `9830` (`afterErrD`), `10233` (`exitErrD`);
- `3421` (`hintS`): the logarithm at `24(%rsp)` and `144(%rsp)`, the hint read again, its start
  cell's tag tested (`Start`).

The kit's convention (`PutKit`): region 0 the frame from `R - 8` (ghost 17), region 1 the segment
(ghost 20); `33` the cell `t`, `34` the not-own flag, `36`, `37` the cell's offset in its page and
the page's index, `38`, `39` the events' length and pointer, `40` to `43` the own ranges, `44`
`used`, `45`, `46` the page table and its length; `21`, `22`, `23` the page's slot, the cell, the
new event (region 2). The word's lanes `24`, `25`, `26`; `bounded_dlog`'s result `27` to `29`; the
logarithm's lanes in the frame `18`, `19`. The handler's own (`ObsKit`): the hint `q` (`50`,
region 2's base where the hint is a region), `fp` (`55`), the program (`56`) and the pc (`57`), the
hint's fields (`60` to `67`); the page's pointer on the first range's path (`48`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- With the hint's 40 bytes (ghost 50) as region 2. -/
def rsH : List (Nat × Nat) := ObsKit.rsH 40

/-- The loop's locals (`ObsKit.frameWords`). -/
abbrev frameWords : List Write := ObsKit.frameWords

/-- The hint's fields: the value (`4`, ghost 60), `nbits` (`8`, 61), `ndigits` (`12`, 62),
`digit_bits` (`16`, 63), `start` (`20`, 64), the destination's tag (`24`, 65) and offset (`28`, 66),
the start cell's tag (`32`, a byte, 67). -/
def hintWords : List Write :=
  ObsKit.hintWords [(4, 4, 0), (8, 4, 0), (12, 4, 0), (16, 4, 0), (20, 4, 0), (24, 4, 0),
    (28, 4, 0), (32, 1, 0)]

/-- Where the handler writes (`Contract.fwRs`, offsets from `R - 8`): a callee's return slot, the
logarithm's lanes at `24(%rsp)` and `144`, the bits' base at `48`, the first digit's bit at `160`,
`ndigits` at `504`, the mask at `784`, the base's `u32` at `808`, the error at `192`, the fault at
`528`, `bounded_dlog`'s result at `848`; the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 40), (0, 56, 64), (0, 152, 160), (0, 168, 176), (0, 512, 520),
    (0, 792, 800), (0, 816, 820), (0, 200, 304), (0, 536, 624), (0, 856, 920), (1, 0, 272)]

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

/-- `.LBB520_45`, the handler's entry: RDI the hint, R10 the segment. -/
def entry : Cut2 :=
  mkCut 347 rsH [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0)]
    (words ++ hintWords) (ro := [2]) (ret := 359)

/-- After `ExecError::new` (the value's cell past `MAX_CELLS`): the error's word (ghost 40) and
its `u32` at `200(%rsp)` (ghost 42). -/
def afterErr : Cut2 :=
  mkCut 359 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_1550`, the error exit: RAX the error's word, RBX its `u32`. -/
def exitErr : Cut2 :=
  mkCut 9593 rs [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_48`: RBX the cell `t`; `Segment::over` returns to 1375. -/
def own1 : Cut2 := mkCut 363 rs [(.rsp, .ptr 0 8), (.rbx, .var 33)] words (ret := 1375)

/-- The page table's slot's address, `pgt + 8 (t >> 16)` (`PutKit.pg_leaf`'s). -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 375, the first range's own cell: its page's slot (region 2, ghost 21); RAX the
page's index, RCX `t`'s `u32`, RDX the page table. -/
def pgO : Cut2 :=
  mkCut 375 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 37), (.rcx, .un .trunc .W32 (.var 33)),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] words [(slotSym, 2, 0)] (ro := [2])

/-- The first range's own cell's address, the page's pointer (ghost 48) and its offset. -/
def cellOSym : Sym := mkAdd64 (mkAdd64 (.var 48) (mkBin .mul .W64 (.var 36) (.lit 1))) (.lit 0)

/-- Directive 378, the first range's own cell (region 2, ghost 22, born): RAX the page's
pointer, RCX the cell's offset in its page. -/
def cellO : Cut2 :=
  mkCut 378 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 48), (.rcx, .var 36), (.rdi, .ptr 1 0)]
    words [(cellOSym, 2, 0)] (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 1634, the second range's own cell: its page's slot (region 2, ghost 21); RAX the
cell's offset in its page, RCX the page's index, RDX the page table, BPL the not-own flag. -/
def pg2 : Cut2 :=
  mkCut 1634 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .var 36), (.rcx, .var 37),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] words [(slotSym, 2, 0)] (ro := [2])

/-- Directive 1375, back from `Segment::over`: as `cell`. -/
def overR : Cut2 :=
  mkCut 1375 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    frameWords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- `.LBB520_276`, the slot's cell (region 2, ghost 22, at RAX, born); BPL the not-own flag. -/
def cell : Cut2 :=
  mkCut 1635 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    frameWords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- The word's lanes in R12, R14, R13: ghosts `24`, `25`, `26`. -/
def laneRegs : List (Reg64 × Sym) := [(.r12, .var 24), (.r14, .var 25), (.r13, .var 26)]

/-- `.LBB520_387`, the event `Unwritten(t)`; `grow_one<Event>` returns to 2248. -/
def ev : Cut2 :=
  mkCut 2240 rs ([(.rsp, .ptr 0 8), (.rbx, .var 33)] ++ laneRegs) frameWords (ret := 2248)

/-- `.LBB520_389`, the events' `Vec` with room: RBP the length (ghost 38). -/
def evR : Cut2 :=
  mkCut 2248 rs ([(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 38)] ++ laneRegs) frameWords

/-- The new event's address, the events' pointer (ghost 39) and `32 len`
(`PutKit.evSlot_leaf`'s). -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 2253, the new event's 32 bytes (region 2, ghost 23, born): RAX the events' pointer,
RCX `32 len`, RDX the segment. -/
def evS : Cut2 :=
  mkCut 2253 (rs ++ [(23, 32)])
    ([(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 38), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)] ++ laneRegs) frameWords
    [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_626`, the observe done: the word's lanes in R12, R14, R13. -/
def obs : Cut2 := mkCut 3404 rs ((.rsp, .ptr 0 8) :: laneRegs) frameWords

/-- Directive 3409, the hint (region 2) read again: RAX its address, R12 the word's first lane;
`bounded_dlog` returns to 3414. -/
def hintD : Cut2 :=
  mkCut 3409 rsH [(.rsp, .ptr 0 8), (.rax, .var 50), (.r12, .var 24)] frameWords
    [(.var 50, 2, 0)] (ro := [2]) (ret := 3414)

/-- `.LBB520_1570`, the word not in `K`; `ExecError::new` returns to 9749. -/
def errK : Cut2 := mkCut 9735 rs ((.rsp, .ptr 0 8) :: laneRegs) frameWords (ret := 9749)

/-- After `ExecError::new` (`NotInK`): the error's word (ghost 40). -/
def afterErrK : Cut2 := mkCut 9749 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- `.LBB520_1611`, the error exit of `NotInK`. -/
def exitErrK : Cut2 := mkCut 10190 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- `bounded_dlog`'s result at `848(%rsp)`: its tag (ghost 27) and the logarithm's lanes (ghosts
28, 29). -/
def dlogWords : List Write := [⟨0, 856, 8, .var 27⟩, ⟨0, 872, 8, .var 28⟩, ⟨0, 880, 8, .var 29⟩]

/-- Directive 3414, back from `bounded_dlog`: its result at `848(%rsp)`; R12 the word's first
lane, `bounded_dlog`'s argument. -/
def afterDlog : Cut2 :=
  mkCut 3414 rs [(.rsp, .ptr 0 8), (.r12, .var 24)] (frameWords ++ dlogWords)

/-- `.LBB520_1577`, no logarithm: R12 the word's first lane, the fault's; `ExecError::new` returns
to 9830. -/
def errD : Cut2 := mkCut 9819 rs [(.rsp, .ptr 0 8), (.r12, .var 24)] frameWords (ret := 9830)

/-- After `ExecError::new` (`NotAGPower`): the error's word (ghost 40). -/
def afterErrD : Cut2 := mkCut 9830 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- `.LBB520_1615`, the error exit of `NotAGPower`. -/
def exitErrD : Cut2 := mkCut 10233 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- The logarithm's lanes at `24(%rsp)` and `144(%rsp)`: ghosts `18`, `19` (`bounded_dlog`'s
result ghosts `27` to `29` serve the start cell's logarithm). -/
def nWords : List Write := [⟨0, 32, 8, .var 18⟩, ⟨0, 152, 8, .var 19⟩]

/-- Directive 3421, the hint (region 2) read again after `bounded_dlog`: RAX its address, the
logarithm in the frame; the start cell's `ExecError::new` returns to 3433. -/
def hintS : Cut2 :=
  mkCut 3421 rsH [(.rsp, .ptr 0 8), (.rax, .var 50)] (frameWords ++ nWords) [(.var 50, 2, 0)]
    (ro := [2]) (ret := 3433)

/-- The jumps of the handler's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(351, 363), (362, 9593), (366, 1364), (368, 1364), (372, 9665), (382, 3402), (383, 3404),
    (1371, 1625), (1375, 1635), (1629, 9665), (1641, 2237), (1643, 3404), (1645, 3400),
    (1648, 2240), (1651, 2240), (1654, 3404), (2239, 3404), (2244, 2248), (2257, 3404),
    (3407, 9735), (3415, 9819), (9749, 10190), (9830, 10233)]

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs
