module

public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Cuts

/-!
# `walk::<Segment>`'s `WitnessHeap` handler (x86-64): the cuts

`RHint::WitnessHeap { ptr, lo, len, .. }` (`execute.rs:1110`): the cell `a = fp + ptr` and its
check, `heap_base(a)`, the run `hb + lo` of `len` cells and its check, then `WitnessStack`'s pop
and values' loop (`WitnessStack.PopAt`, the loop at 671), the result at `2384(%rsp)`. Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `582` (`entry`, `.LBB520_92`): `a < MAX_CELLS` (to `hbCall`, 599), else `ExecError::new` (back
  at `594`, `afterErr0`), the error exit `10079` (`exitOom`);
- `599` (`hbCall`, `.LBB520_96`): the call of `heap_base(2672(%rsp), seg, a, what)`, back at 606;
- `606` (`hbRet`): `heap_base`'s result's tag and base (ghost 48, `2672(%rsp)`): an `Err`,
  `ExecError::new` of its fault (`.LBB520_1568`, back at `9727`, `afterErrHb`), the error exit
  `9580` (`exitHb`); else `hbOk` (608);
- `608` (`hbOk`): `hb + lo + len ≤ MAX_CELLS` (to `chk`, 626, the run's base `hb + lo` ghost 47),
  else `ExecError::new` (back at `622`, `afterErrRun`), the error exit `9593` (`exitRun`);
- `626` (`popAt.chk`, `.LBB520_101`) on: `WitnessStack`'s pop (`popAt`), its bounds panic
  `.LBB520_1702` (10667), its return 636, its fault's `ExecError::new` back at the error exit
  `9849` itself, the loop's head 671.

The regions and ghosts are `WitnessStack`'s (`rsH`); the hint's `ptr`, `lo` and `len` are ghosts
33, 34 and 36.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessHeap

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open WitnessStack (rsH frameWordsH lenWord mkCutD entryAt errWords PopAt)

@[expose] public section

/-- The hint's `ptr` (ghost 33), `lo` (34) and `len` (36); the loop's first copies of the program
(`128(%rsp)`, ghost 37) and the pc (`136(%rsp)`, `u32`, ghost 38), which the cell's error reads. -/
def hintWords : List Write :=
  [⟨2, 4, 4, .var 33⟩, ⟨2, 8, 4, .var 34⟩, lenWord 12, ⟨0, 136, 8, .var 37⟩, ⟨0, 144, 4, .var 38⟩]

/-- The cell `a = fp + ptr`, as the code adds it. -/
def aSym : Sym := .bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 33))

/-- The run's base `hb + lo`, as the code adds it: `heap_base`'s result's high half (ghost 48),
then `lo`. -/
def hbLoSym : Sym := .bin .add .W64 (.un (.bytes 4 4) .W64 (.var 48)) (.un (.bytes 0 4) .W64 (.var 34))

/-- The words before `heap_base`'s return. -/
def wordsH : List Write := frameWordsH ++ hintWords

/-- `heap_base`'s result's first 8 bytes at `2672(%rsp)`: its tag and the base (ghost 48). -/
def hbWord : Write := ⟨0, 2680, 8, .var 48⟩

/-- Where the handler writes before the loop: a callee's return slot, the error at `192(%rsp)`,
the fault's tag at `528(%rsp)`, the pop's result at `2384(%rsp)`, `heap_base`'s at `2672(%rsp)`,
the segment (the stream's cursor is `WitnessStack.exDirty`'s). -/
def dirtyH : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 200, 304), (0, 536, 540), (0, 2392, 2464), (0, 2680, 2752), (1, 0, 272)]

/-- A cut before the loop at `i`. -/
abbrev mkCutH (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (ret : Nat := 0) : Cut2 :=
  mkCutD dirtyH [] i regs ws ret

/-- `.LBB520_92`, the handler's entry; `ExecError::new` returns at `594`. -/
abbrev entry : Cut2 := entryAt dirtyH 582 594 hintWords

/-- After `ExecError::new` for the cell. -/
def afterErr0 : Cut2 := mkCutH 594 [(.rsp, .ptr 0 8)] (wordsH ++ errWords)

/-- The error exit `10079` (`.LBB520_1602`): the error at `192(%rsp)`, its first 12 bytes in RAX
and EDX. -/
def exitOom : Cut2 :=
  mkCutH 10079 [(.rsp, .ptr 0 8), (.rax, .var 40), (.rdx, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWordsH ++ errWords)

/-- `.LBB520_96`, the call of `heap_base`: R10 the segment, RDX the cell `a`; it returns at
`606`. -/
def hbCall : Cut2 :=
  mkCutH 599 [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.rdx, aSym), (.r14, .var 43)] wordsH
    (ret := 606)

/-- `heap_base`'s return: its result; `ExecError::new` of an `Err` returns at `9727`. -/
def hbRet : Cut2 :=
  mkCutH 606 [(.rsp, .ptr 0 8), (.r14, .var 43)] (wordsH ++ [hbWord]) (ret := 9727)

/-- After `ExecError::new` for `heap_base`'s fault. -/
def afterErrHb : Cut2 := mkCutH 9727 [(.rsp, .ptr 0 8)] (frameWordsH ++ errWords)

/-- The error exit `9580` (`.LBB520_1586`): the error at `192(%rsp)`. -/
def exitHb : Cut2 := mkCutH 9580 [(.rsp, .ptr 0 8)] (frameWordsH ++ errWords)

/-- `heap_base`'s `Ok`: the run's test; `ExecError::new` returns at `622`. -/
def hbOk : Cut2 :=
  mkCutH 608 [(.rsp, .ptr 0 8), (.r14, .var 43)] (wordsH ++ [hbWord]) (ret := 622)

/-- After `ExecError::new` for the run. -/
def afterErrRun : Cut2 := mkCutH 622 [(.rsp, .ptr 0 8)] (wordsH ++ errWords)

/-- The error exit `9593` (`.LBB520_1550`): the error at `192(%rsp)`, its first 12 bytes in RAX
and EBX. -/
def exitRun : Cut2 :=
  mkCutH 9593 [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWordsH ++ errWords)

/-- `WitnessHeap`'s pop: the bounds check at 626 (`.LBB520_101`), its panic `.LBB520_1702`
(10667), the return at 636, `ExecError::new` back at the error exit 9849, the loop's head at 671,
`len` at `12` of the hint, the result at `2384(%rsp)`. -/
def popAt : PopAt := ⟨dirtyH, 626, 636, 9849, 10667, 671, 12, 2384⟩

/-- The directives the jumps of the handler's walks go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(586, 599), (597, 10079), (607, 9721), (615, 626), (625, 9593), (628, 10667), (637, 9843),
    (640, 250), (647, 671), (665, 754), (670, 250), (690, 696), (692, 696), (694, 706),
    (705, 718), (711, 9665), (716, 721), (724, 738), (726, 734), (729, 734), (732, 666),
    (737, 666), (746, 663), (750, 649), (753, 649), (759, 666), (9727, 9580), (10669, 10680)]

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessHeap
