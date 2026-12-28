module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs.Cuts

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the start: the cuts

From the hint read again after the value's logarithm (`Obs.hintS`, 3421): no start cell, the
start `start` in EBP, to the digits' base (`bitsC`, `.LBB520_740`, 3949); a start cell
`fp + start_cell` (`OutOfMemory` past `MAX_CELLS` through `ExecError::new`, to the error exit 9593),
its word read by a second inlined `Segment::observe` into R12, R14, R13 (`.LBB520_633`, 3437, to
`.LBB520_736`, 3937), the word in `K` (else `NotInK`, `ExecError::new` at 10189, to the error exit
10190), its logarithm below `2^7` by `bounded_dlog` (else `NotAGPower`, `ExecError::new` at 10232,
to the error exit 10233), in EBP, to the digits' base. Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `3433` (`afterErr`): after `ExecError::new` (the start cell past `MAX_CELLS`), to 9593;
- `3437` (`own1`), `3449` (`pgO`), `3452` (`cellO`), `3481` (`pg2`), `3471` (`overR`), `3482`
  (`cell`), `3705` (`ev`), `3712` (`evR`), `3717` (`evS`), `3937` (`obs`): the observe, as
  `Obs`'s;
- `10177` (`.LBB520_1610`, `errK`), `10190` (`exitK`): the word not in `K`;
- `3945` (`afterDlog`): back from `bounded_dlog`;
- `10222` (`.LBB520_1614`, `errD`), `10233` (`exitD`): no logarithm;
- `3949` (`bitsC`): the start in EBP (ghost 24), the hint in RAX.

The observe's piece carries the value's logarithm in its own ghosts `70`, `71` (the frame's words
at `24(%rsp)` and `144(%rsp)`); the other ghosts are `Obs`'s.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs (rs rsH frameWords dirtyRs cellDirty
  mkCut slotSym cellOSym laneRegs evSym dlogWords)

@[expose] public section

/-- The logarithm's lanes at `24(%rsp)` and `144(%rsp)`, the piece's ghosts `70`, `71`. -/
def nWords : List Write := [⟨0, 32, 8, .var 70⟩, ⟨0, 152, 8, .var 71⟩]

/-- The words of the observe's cuts: the frame's, the logarithm's, the segment's. -/
def words : List Write := frameWords ++ nWords ++ ObsKit.segWords

/-- The frame's words past the observe's own test. -/
def fwords : List Write := frameWords ++ nWords

/-- After `ExecError::new` (the start cell past `MAX_CELLS`): the error's word (ghost 40) and its
`u32` at `200(%rsp)` (ghost 42). -/
def afterErr : Cut2 :=
  mkCut 3433 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_633`: RBX the cell `t`; `Segment::over` returns to 3471. -/
def own1 : Cut2 := mkCut 3437 rs [(.rsp, .ptr 0 8), (.rbx, .var 33)] words (ret := 3471)

/-- `own1` without the segment's words: the hint's cut (3421) does not know them, the edge from it
lands here and the words come from the machine's segment (`Start.segWords_at`). -/
def own1N : Cut2 := mkCut 3437 rs [(.rsp, .ptr 0 8), (.rbx, .var 33)] fwords (ret := 3471)

theorem own1_eq : own1 = { own1N with words := own1N.words ++ ObsKit.segWords } := rfl

/-- Directive 3449, the first range's own cell: its page's slot (region 2, ghost 21). -/
def pgO : Cut2 :=
  mkCut 3449 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 37), (.rcx, .un .trunc .W32 (.var 33)),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] words [(slotSym, 2, 0)] (ro := [2])

/-- Directive 3452, the first range's own cell (region 2, ghost 22, born). -/
def cellO : Cut2 :=
  mkCut 3452 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 48), (.rcx, .var 36), (.rdi, .ptr 1 0)]
    words [(cellOSym, 2, 0)] (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 3481, the second range's own cell: its page's slot (region 2, ghost 21). -/
def pg2 : Cut2 :=
  mkCut 3481 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .var 36), (.rcx, .var 37),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] words [(slotSym, 2, 0)] (ro := [2])

/-- Directive 3471, back from `Segment::over`: as `cell`. -/
def overR : Cut2 :=
  mkCut 3471 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    fwords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- `.LBB520_642`, the slot's cell (region 2, ghost 22, at RAX, born); BPL the not-own flag. -/
def cell : Cut2 :=
  mkCut 3482 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    fwords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- `.LBB520_691`, the event `Unwritten(t)`; `grow_one<Event>` returns to 3712. -/
def ev : Cut2 :=
  mkCut 3705 rs ([(.rsp, .ptr 0 8), (.rbx, .var 33)] ++ laneRegs) fwords (ret := 3712)

/-- `.LBB520_693`, the events' `Vec` with room: RBP the length (ghost 38). -/
def evR : Cut2 :=
  mkCut 3712 rs ([(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 38)] ++ laneRegs) fwords

/-- Directive 3717, the new event's 32 bytes (region 2, ghost 23, born). -/
def evS : Cut2 :=
  mkCut 3717 (rs ++ [(23, 32)])
    ([(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 38), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)] ++ laneRegs) fwords
    [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_736`, the observe done: the word's lanes in R12, R14, R13; `bounded_dlog` returns to
3945. -/
def obs : Cut2 := mkCut 3937 rs ((.rsp, .ptr 0 8) :: laneRegs) fwords (ret := 3945)

/-- `.LBB520_1610`, the word not in `K`; `ExecError::new` returns to 10190. -/
def errK : Cut2 := mkCut 10177 rs ((.rsp, .ptr 0 8) :: laneRegs) fwords (ret := 10190)

/-- `.LBB520_1611`, the error exit of `NotInK`, back from `ExecError::new`: the error's word
(ghost 40). -/
def exitK : Cut2 := mkCut 10190 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- Directive 3945, back from `bounded_dlog`: its result at `848(%rsp)`; R12 the word's first
lane. -/
def afterDlog : Cut2 :=
  mkCut 3945 rs [(.rsp, .ptr 0 8), (.r12, .var 24)] (fwords ++ dlogWords)

/-- `.LBB520_1614`, no logarithm; `ExecError::new` returns to 10233. -/
def errD : Cut2 := mkCut 10222 rs [(.rsp, .ptr 0 8), (.r12, .var 24)] fwords (ret := 10233)

/-- `.LBB520_1615`, the error exit of `NotAGPower`, back from `ExecError::new`. -/
def exitD : Cut2 := mkCut 10233 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- `.LBB520_740` (directive 3949), the digits' base: RAX the hint (region 2), EBP the start
(ghost 24); the value's logarithm in the frame (ghosts `18`, `19`). -/
def bitsC : Cut2 :=
  mkCut 3949 rsH [(.rsp, .ptr 0 8), (.rax, .var 50), (.rbp, .var 24)] (frameWords ++ Obs.nWords)
    [(.var 50, 2, 0)] (ro := [2]) (ret := 3962)

/-- The jumps of the start's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(3422, 3458), (3426, 3437), (3436, 9593), (3440, 3461), (3442, 3461), (3446, 9665),
    (3456, 3935), (3457, 3937), (3460, 3949), (3468, 3472), (3471, 3482), (3476, 9665),
    (3488, 3702), (3490, 3937), (3492, 3933), (3495, 3705), (3498, 3705), (3501, 3937),
    (3704, 3937), (3709, 3712), (3721, 3937), (3940, 10177), (3946, 10222)]

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start
