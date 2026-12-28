module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Setup

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64), to the windows' loop: the cuts

From the handler's entry `.LBB520_60` (directive 423): `start + width · count ≥ 193` (else
`core::panicking`, a stop entry, from `.LBB520_1685`, 10592); the value's cell `t = fp + value`
(`OutOfMemory` past `MAX_CELLS` through `ExecError::new`, to the error exit 9593); its word read by
an inlined `Segment::observe`, its first two lanes by a 16-byte `vmovdqu` to `48(%rsp)` and the
third into RBP; the observe done at `.LBB520_455` (2629); the bits' base of
`pos.saturating_add(count)` cells (`heap_base` for a heap destination; `OutOfMemory`, or
`heap_base`'s fault, through the shared `ExecError::new` at 10143 to the error exit 9580); `count`
at `160(%rsp)`, then the next hint (250) for `count = 0`, else the windows' loop's head (2696).
Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `423` (`entry`): RDI the hint, R10 the segment;
- `442` (`afterErr`), `9593` (`exitErr`): after `ExecError::new` (the value's cell past
  `MAX_CELLS`), the error exit;
- `446` (`.LBB520_64`, `own1`): RBX `t`, the first own range's test;
- `458` (`pgO`), `461` (`cellO`): an own cell of the first range, its page's slot, the cell;
- `1799` (`pg2`): an own cell of the second range, its page's slot; `1800` (`.LBB520_315`,
  `cell`): the slot's cell (from `pg2`, or from `Segment::over`'s return `1494`, `overR`), R14B
  the not-own flag;
- `2612` (`.LBB520_452`, `ev`): the event `Unwritten(t)`; `grow_one<Event>` returns to `2620`
  (`.LBB520_454`, `evR`); `2625` (`evS`): the new event's slot;
- `2629` (`.LBB520_455`, `obs`): the observe done, the word's lanes at `48(%rsp)`, `56(%rsp)` and
  in RBP; `2631` (`hintT`): the hint read again, the destination's tests, `heap_base`'s call;
- `2649` (`afterHB`): back from `heap_base`; `2659` (`reHB`): the hint read again after it;
- `10130` (`.LBB520_1606`, `errB`): the bits' fault; `10144` (`afterErrB`), `9580` (`exitErrB`);
- `2668` (`.LBB520_462`, `cnt`): `count` in ESI, the bits' base at `144(%rsp)`;
- `250` (`exitNext`), `2696` (`.LBB520_467`, `headO`): the next hint, the loop's head.

`ObsKit`'s convention (`BitDecomposeExp.Obs.Cuts`); the hint's fields `value` (`4`, ghost 60),
`pos` (`8`, 61), `start` (`12`, 62), `width` (`16`, 63), `count` (`20`, 64), the destination's tag
(`24`, 65) and offset (`28`, 66).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- With the hint's 32 bytes (ghost 50) as region 2. -/
def rsH : List (Nat × Nat) := ObsKit.rsH 32

/-- The loop's locals (`ObsKit.frameWords`). -/
abbrev frameWords : List Write := ObsKit.frameWords

/-- The hint's fields: `value`, `pos`, `start`, `width`, `count`, the destination's tag and offset
(ghosts 60 to 66). -/
def hintWords : List Write :=
  ObsKit.hintWords [(4, 4, 0), (8, 4, 0), (12, 4, 0), (16, 4, 0), (20, 4, 0), (24, 4, 0), (28, 4, 0)]

/-- Where the handler writes (`Contract.fwRs`, offsets from `R - 8`); the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 40), (0, 56, 72), (0, 152, 160), (0, 168, 172), (0, 820, 824),
    (0, 200, 304), (0, 536, 624), (0, 856, 920), (1, 0, 272)]

/-- A born region 2 of 32 bytes (the slot's cell, the new event), dirty whole. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- The 16-aligned frame words of the piece's cuts: `48(%rsp)`. -/
def os : List Nat := [56]

/-- A cut at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) (bounds : List (Sym × Nat) := PutKit.aligned os) :
    Cut2 where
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

/-- The words of the observe's cuts: the frame's, the segment's. -/
def words : List Write := frameWords ++ ObsKit.segWords

/-- `.LBB520_60`, the handler's entry: RDI the hint, R10 the segment. -/
def entry : Cut2 :=
  mkCut 423 rsH [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0)]
    (words ++ hintWords) (ro := [2]) (ret := 442)

/-- After `ExecError::new` (the value's cell past `MAX_CELLS`): the error's word (ghost 40) and
its `u32` at `200(%rsp)` (ghost 42). -/
def afterErr : Cut2 :=
  mkCut 442 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])
    (bounds := [])

/-- `.LBB520_1550`, the error exit: RAX the error's word, RBX its `u32`. -/
def exitErr : Cut2 :=
  mkCut 9593 rs [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩]) (bounds := [])

/-- `.LBB520_64`: RBX the cell `t`; `Segment::over` returns to 1494. -/
def own1 : Cut2 := mkCut 446 rs [(.rsp, .ptr 0 8), (.rbx, .var 33)] words (ret := 1494)

/-- The page table's slot's address, `pgt + 8 (t >> 16)` (`PutKit.pg_leaf`'s). -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 458, the first range's own cell: its page's slot (region 2, ghost 21); RAX the
page's index, RCX `t`'s `u32`, RDX the page table. -/
def pgO : Cut2 :=
  mkCut 458 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 37), (.rcx, .un .trunc .W32 (.var 33)),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] words [(slotSym, 2, 0)] (ro := [2])

/-- The first range's own cell's address, the page's pointer (ghost 48) and its offset. -/
def cellOSym : Sym := mkAdd64 (mkAdd64 (.var 48) (mkBin .mul .W64 (.var 36) (.lit 1))) (.lit 0)

/-- Directive 461, the first range's own cell (region 2, ghost 22, born): RAX the page's
pointer, RCX the cell's offset in its page. -/
def cellO : Cut2 :=
  mkCut 461 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 48), (.rcx, .var 36), (.rdi, .ptr 1 0)]
    words [(cellOSym, 2, 0)] (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 1799, the second range's own cell: its page's slot (region 2, ghost 21); RAX the
cell's offset in its page, RCX the page's index, RDX the page table, R14B the not-own flag. -/
def pg2 : Cut2 :=
  mkCut 1799 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 34), (.rax, .var 36), (.rcx, .var 37),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] words [(slotSym, 2, 0)] (ro := [2])

/-- Directive 1494, back from `Segment::over`: as `cell`. -/
def overR : Cut2 :=
  mkCut 1494 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 34), (.rax, .ptr 2 0)]
    frameWords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- `.LBB520_315`, the slot's cell (region 2, ghost 22, at RAX, born); R14B the not-own flag. -/
def cell : Cut2 :=
  mkCut 1800 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 34), (.rax, .ptr 2 0)]
    frameWords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- The word's first two lanes at `48(%rsp)` (ghosts `24`, `25`). -/
def laneWords : List Write := [⟨0, 56, 8, .var 24⟩, ⟨0, 64, 8, .var 25⟩]

/-- `.LBB520_452`, the event `Unwritten(t)`; `grow_one<Event>` returns to 2620. -/
def ev : Cut2 :=
  mkCut 2612 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 26)] (frameWords ++ laneWords)
    (ret := 2620)

/-- `.LBB520_454`, the events' `Vec` with room: R14 the length (ghost 38). -/
def evR : Cut2 :=
  mkCut 2620 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 38), (.rbp, .var 26)]
    (frameWords ++ laneWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`
(`PutKit.evSlot_leaf`'s). -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 2625, the new event's 32 bytes (region 2, ghost 23, born): RAX the events' pointer,
RCX `32 len`, RDX the segment. -/
def evS : Cut2 :=
  mkCut 2625 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 38), (.rbp, .var 26), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)] (frameWords ++ laneWords)
    [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_455`, the observe done: the word's lanes at `48(%rsp)`, `56(%rsp)` and in RBP. -/
def obs : Cut2 := mkCut 2629 rs [(.rsp, .ptr 0 8), (.rbp, .var 26)] (frameWords ++ laneWords)

/-- Directive 2631, the hint (region 2, its address at `32(%rsp)`) read again: RCX its address;
`heap_base` returns to 2649. -/
def hintT : Cut2 :=
  mkCut 2631 rsH [(.rsp, .ptr 0 8), (.rcx, .var 50), (.rbp, .var 26)] (frameWords ++ laneWords)
    [(.var 50, 2, 0)] (ro := [2]) (ret := 2649) (bounds := [])

/-- Directive 2649, back from `heap_base`: its result's tag and base (ghosts 27, 47, the words at
`192(%rsp)` and `196`); RBX `pos.saturating_add(count)` as the code computed it (ghost 35). -/
def afterHB : Cut2 :=
  mkCut 2649 rs [(.rsp, .ptr 0 8), (.rbx, .var 35), (.rbp, .var 26)]
    (frameWords ++ laneWords ++ [⟨0, 200, 8, .var 27⟩, ⟨0, 204, 8, .var 47⟩]) (bounds := [])

/-- The bits' base at `144(%rsp)` (ghost 49). -/
def bbWord : Write := ⟨0, 152, 8, .var 49⟩

/-- Directive 2659, the hint (region 2) read again after `heap_base`: RAX its address, the heap's
base at `144(%rsp)`. -/
def reHB : Cut2 :=
  mkCut 2659 (rs ++ [(50, 24)]) [(.rsp, .ptr 0 8), (.rax, .var 50), (.rbp, .var 26)]
    (frameWords ++ laneWords ++ [bbWord]) [(.var 50, 2, 0)] (ro := [2]) (bounds := [])

/-- `.LBB520_462` (directive 2668): ESI `count` (ghost 36), the bits' base at `144(%rsp)`. -/
def cnt : Cut2 :=
  mkCut 2668 rs [(.rsp, .ptr 0 8), (.rsi, .var 36), (.rbp, .var 26)]
    (frameWords ++ laneWords ++ [bbWord]) (bounds := [])

/-- `.LBB520_467` (directive 2696), the loop's head on entry: the window's index `0` at
`24(%rsp)`, `count` at `160(%rsp)`, the bits' base at `144`, the word's lanes, the hint at `32`. -/
def headO : Cut2 :=
  mkCut 2696 rs [(.rsp, .ptr 0 8), (.rbp, .var 26)]
    (⟨0, 8, 8, .ptr 1 0⟩ :: laneWords ++
      [⟨0, 32, 8, .lit 0⟩, ⟨0, 168, 4, .un .trunc .W32 (.var 36)⟩, bbWord, ⟨0, 40, 8, .var 50⟩])
    (bounds := [])

/-- The handler's exit to the next hint (250). -/
def exitNext : Cut2 := mkCut 250 rs [(.rsp, .ptr 0 8)] frameWords (bounds := [])

/-- `.LBB520_1606`, the bits' fault: its tag in EAX (ghost 49); `ExecError::new` returns to
10144. -/
def errB : Cut2 :=
  mkCut 10130 rs [(.rsp, .ptr 0 8), (.rax, .var 49)] frameWords (ret := 10144) (bounds := [])

/-- After the shared `ExecError::new` (10143): the error's word (ghost 40). -/
def afterErrB : Cut2 :=
  mkCut 10144 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩]) (bounds := [])

/-- `.LBB520_1586`, the shared error exit. -/
def exitErrB : Cut2 :=
  mkCut 9580 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩]) (bounds := [])

/-- The jumps of the handler's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(430, 10592), (434, 446), (445, 9593), (449, 1483), (451, 1483), (455, 9665), (465, 1817),
    (466, 2629), (1490, 1790), (1494, 1800), (1794, 9665), (1806, 2609), (1808, 2629),
    (1810, 1817), (1813, 2612), (1816, 2612), (1820, 2629), (2611, 2629), (2616, 2620),
    (2639, 2661), (2642, 9675), (2652, 10124), (2657, 9675), (2660, 2668), (2667, 9675),
    (2671, 2870), (2673, 2696), (2873, 250), (9677, 10130), (10144, 9580)]

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs
