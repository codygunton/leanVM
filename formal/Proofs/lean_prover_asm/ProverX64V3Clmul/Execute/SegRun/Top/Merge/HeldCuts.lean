module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts

/-!
# `merge`'s check of the next segment's first frame in `segments::run` (x86-64): the templates

From `2528` (`.LSegmentsRun_363`), unless output `j` is the last (`j + 1 = segments`, the frame's
word at `72`), the merge checks that what the segment wrote in the next segment's first frame
(`held = seg.next`, output offsets `528`, `532`) is the arguments it assumed
(`segments.rs:383-391`): `Prediction::args(b)` into a `HashMap<u32, Cell>` at `R + 1024`, then
for each cell `c` of `held` the overlay's cell (`seg.overlay`, output offset `408`, 48-byte
buckets) against the arguments' (40-byte buckets), `Cell::UNWRITTEN` for a missing one, each by
hashbrown's probe (`Fold`'s hash, `h2` the hash's top seven bits). A difference stops the scan at
`c`; the map is freed (`2683`), and `c` short of `held`'s end is the failure `4339`. Then the deltas
(`2698`).

The cuts past `2528`: `2543` (after `Prediction::args`), `2551` (`.LSegmentsRun_366`, cell `c`
in R8D, ghost 40, the scan's end in ECX, ghost 41), `2570` (`.LSegmentsRun_369`, the overlay's
probe at position ghost 42, stride ghost 43, its group window region 4), `2584` (a candidate
bucket, ghost 45 its negated scaled index, region 4 its 48 bytes), `2624` (`.LSegmentsRun_378`,
the arguments' probe: position ghost 46, stride ghost 47, the overlay's cell in R14, R15, R11,
R10, R9, ghosts 50 to 54), `2637` (its candidate, ghost 48, region 4 its 40 bytes).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `2528`: the regions of the seeds' check, no window. -/
def sHeld0 : SState := initRo [] seedRegions headRegs [] [] seedAliases

/-- `2543`, after `Prediction::args(b)`. -/
def sArgsRet : SState := initRo [] seedRegions [(.rsp, .ptr 0 8)] [] [] seedAliases

/-- The arguments' map's words: its control bytes, mask, items. -/
def argCtrl : Sym := fl 1024 8
def argMask : Sym := fl 1032 8
def argItems : Sym := fl 1048 8

/-- The scan's registers: the cell, the end, the arguments' map. -/
def heldRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r8, .var 40), (.rcx, .var 41), (.rsi, argItems), (.rdi, argCtrl),
    (.rax, argMask)]

/-- `2551`: cell `c` next. -/
def sHeldLoop : SState := gotAt (initRo [] seedRegions heldRegs [] [] seedAliases) 4 ["free"]

/-- The overlay's control bytes and mask. -/
def ovCtrl : Sym := .load 2 408 8
def ovMask : Sym := .load 2 416 8

/-- `h2`'s byte broadcast, XMM0's two lanes. -/
def h2Lanes (v : Nat) : List Sym := [.var v, .var v]

/-- The overlay's probe's registers: the cell (RBX), the position, the stride, the table. -/
def ovRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 40), (.r10, .var 42), (.r14, .var 43), (.r9, ovCtrl), (.r11, ovMask)] ++ heldRegs

/-- `2570` (`.LSegmentsRun_369`): the probe's step, the position not yet masked. -/
def sOvProbe0 : SState :=
  { gotAt (initRo [] seedRegions ovRegs [] [] seedAliases) 4 ["free"] with
    vregs := [(.mm0, h2Lanes 44)] }

/-- `2572`: the overlay's group at the masked position (region 4, read-only). -/
def sOvProbe : SState :=
  { gotAt (initRo [4] (seedRegions ++ [16]) ovRegs [] []
      (seedAliases ++ [(.bin .add .W64 ovCtrl (.var 42), 4, 0)])) 5 ["free"] with
    vregs := [(.mm0, h2Lanes 44)] }

/-- `2584`: a candidate bucket (region 4, 48 bytes), its end at `ovCtrl + ghost 45`; the group's
matches left in R15 (ghost 49). -/
def sOvCand : SState :=
  { gotAt (initRo [4] (seedRegions ++ [48]) ((.r12, .var 45) :: (.r15, .var 49) :: ovRegs) [] []
      (seedAliases ++ [(.bin .add .W64 ovCtrl (.var 45), 4, 48),
        (.bin .add .W64 (.var 45) ovCtrl, 4, 48)])) 5 ["free"] with
    vregs := [(.mm0, h2Lanes 44), (.mm1, [.var 56, .var 57])] }

/-- The overlay's cell, found or unwritten: R14, R15, R11 the word, R10D the count, R9B the
state. -/
def ovCell : List (Reg64 × Sym) :=
  [(.r14, .var 50), (.r15, .var 51), (.r11, .var 52), (.r10, .var 53), (.r9, .var 54)]

/-- The arguments' probe's registers. -/
def argRegs : List (Reg64 × Sym) :=
  (.rbx, .var 40) :: (.rdx, .var 46) :: (.r8, .var 47) :: ovCell ++
    [(.rsp, .ptr 0 8), (.rcx, .var 41), (.rsi, argItems), (.rdi, argCtrl), (.rax, argMask)]

/-- `2624` (`.LSegmentsRun_378`): the probe's step, the position not yet masked. -/
def sArgProbe0 : SState :=
  { gotAt (initRo [] seedRegions argRegs [] [] seedAliases) 4 ["free"] with
    vregs := [(.mm0, h2Lanes 55)] }

/-- `2626`: the arguments' group at the masked position (region 4, read-only). -/
def sArgProbe : SState :=
  { gotAt (initRo [4] (seedRegions ++ [16]) argRegs [] []
      (seedAliases ++ [(.bin .add .W64 argCtrl (.var 46), 4, 0)])) 5 ["free"] with
    vregs := [(.mm0, h2Lanes 55)] }

/-- `2637`: a candidate bucket of the arguments (region 4, 40 bytes), at `argCtrl + 8 · ghost 48`
less 40; the matches left in R12 (ghost 49). -/
def sArgCand : SState :=
  { gotAt (initRo [4] (seedRegions ++ [40]) ((.r13, .var 48) :: (.r12, .var 49) :: argRegs) [] []
      (seedAliases ++ [(.bin .add .W64 argCtrl (x8 (.var 48)), 4, 40)])) 5 ["free"] with
    vregs := [(.mm0, h2Lanes 55), (.mm1, [.var 56, .var 57])] }

/-- `2668` (`.LSegmentsRun_386`): the two cells, the overlay's (R14, R15, R11, R10D, R9B) and the
arguments' (R13, RBP, R12, R8D, DL; ghosts 60 to 64). -/
def sCmpCells : SState :=
  gotAt (initRo [] seedRegions
    ([(.rbx, .var 40), (.r13, .var 60), (.rbp, .var 61), (.r12, .var 62), (.r8, .var 63),
      (.rdx, .var 64)] ++ ovCell ++
      [(.rsp, .ptr 0 8), (.rcx, .var 41), (.rsi, argItems), (.rdi, argCtrl), (.rax, argMask)])
    [] [] seedAliases) 4 ["free"]

/-- `2683` (`.LSegmentsRun_392`): the scan stopped at cell `c` (EBX, ghost 40); the map's block
freed next. -/
def sEndScan : SState :=
  gotAt (initRo [] seedRegions
    [(.rbx, .var 40), (.rsp, .ptr 0 8), (.rdi, argCtrl), (.rax, argMask)] [] [] seedAliases) 4
    ["free"]

/-- `2695` (`.LSegmentsRun_395`): the map freed. -/
def sScanDone : SState := initRo [] seedRegions [(.rbx, .var 40), (.rsp, .ptr 0 8)] [] [] seedAliases

/-- The cuts of the check. -/
def heldCuts : List Nat :=
  [2543, 2551, 2570, 2572, 2584, 2624, 2626, 2637, 2668, 2683, 2695, 2698, 4339]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
