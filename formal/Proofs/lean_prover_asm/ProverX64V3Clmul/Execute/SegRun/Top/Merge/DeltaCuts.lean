module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts

/-!
# `merge`'s deltas and `ensure` in `segments::run` (x86-64): the templates

From `2698` (`.LSegmentsRun_396`) the merge sets each overlay cell's `delta` to memory's count less
the count the segment found (`o.delta = m.cell(cell).count.checked_sub(o.init)?`,
`segments.rs:393-397`) but in `held` (frame words `160`, `36`): it scans the overlay's
`RawTable<(u32, Over)>` (output offset `408`, 48-byte buckets, `items` at `432`) group by group; a
count below `init` is the failure `4339`. Then `m.ensure(seg.used - 1)` when `seg.used > m.used`
(`Mem::grow`, `2766`), and the links' move (`2767`).

Cuts: `2726` (`.LSegmentsRun_402`, the items left in RAX, ghost 30, the group's mask R8D, ghost
31, its buckets' end RCX, ghost 32, the next group RDX, ghost 33, window region 4), `2741` (bucket
`tzcnt` of the group, its 48 bytes, region 4, at `RCX + ghost 34`), `2716` (the cell's count: the
page's pointer, ghost 35, and offset, ghost 36, region 5 the cell), `2767` (`.LSegmentsRun_410`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `2698`: the overlay's first group (region 4, read-only, 16-aligned). -/
def sDelta0 : SState :=
  initRo [4] (seedRegions ++ [16]) [(.rsp, .ptr 0 8)] [] [alignFact 4 16]
    (seedAliases ++ [(ovCtrl, 4, 0)])

/-- The scan's registers. -/
def deltaRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rax, .var 30), (.r8, .var 31), (.rcx, .var 32)]

/-- `2726` (`.LSegmentsRun_402`): the group's mask tested, no window. -/
def sDeltaTest : SState :=
  initRo [] seedRegions ((.rdx, .var 33) :: deltaRegs) [] [] seedAliases

/-- `2729` (`.LSegmentsRun_403`): the next group (region 4, read-only, 16-aligned). -/
def sDeltaScan : SState :=
  initRo [4] (seedRegions ++ [16]) ((.rdx, .var 33) :: deltaRegs) [] [alignFact 4 16]
    (seedAliases ++ [(.var 33, 4, 0)])

/-- The bucket's end: `RCX` plus ghost 34. -/
def ovBucket : Sym := .bin .add .W64 (.var 32) (.var 34)

/-- `2741`: the bucket (region 4, 48 bytes, written: its `delta`). -/
def sDeltaBucket : SState :=
  initRo [] (seedRegions ++ [48]) ((.r9, .var 34) :: (.rdx, .var 33) :: deltaRegs) [] []
    (seedAliases ++ [(ovBucket, 4, 48)])

/-- `2714`: the cell's page slot (region 5, read-only), the page index ghost 37, the cell's index
in RSI (ghost 38). -/
def sDeltaPage : SState :=
  initRo [5] (seedRegions ++ [48, 8])
    ((.rdi, .var 37) :: (.rsi, .var 38) :: (.r10, .load 3 8 8) :: (.r9, .var 34) :: (.rdx, .var 33) ::
      deltaRegs) [] []
    (seedAliases ++ [(ovBucket, 4, 48), (.bin .add .W64 (.load 3 8 8) (x8 (.var 37)), 5, 0)])

/-- `2716`: the cell's count (region 5, the cell, read-only). -/
def sDeltaCell : SState :=
  initRo [5] (seedRegions ++ [48, 32])
    ((.rdi, .var 35) :: (.rsi, .var 36) :: (.r9, .var 34) :: (.rdx, .var 33) :: deltaRegs) [] []
    (seedAliases ++ [(ovBucket, 4, 48), (.bin .add .W64 (.var 35) (.var 36), 5, 0)])

/-- `2717` (`.LSegmentsRun_399`): the cell's count in ESI (ghost 39), the bucket's `delta` next. -/
def sDeltaSub : SState :=
  initRo [] (seedRegions ++ [48]) ((.rsi, .var 39) :: (.r9, .var 34) :: (.rdx, .var 33) :: deltaRegs)
    [] [] (seedAliases ++ [(ovBucket, 4, 48)])

/-- `2722` (`.LSegmentsRun_401`): the bucket done, the next. -/
def sDeltaNext : SState := initRo [] seedRegions ((.rdx, .var 33) :: deltaRegs) [] [] seedAliases

/-- `2758` (`.LSegmentsRun_408`): the deltas done, `ensure` next. -/
def sEnsure : SState := initRo [] seedRegions [(.rsp, .ptr 0 8)] [] [] seedAliases

/-- `2767`: the links' move next. -/
def sLinks0 : SState := initRo [] seedRegions [(.rsp, .ptr 0 8)] [] [] seedAliases

/-- The cuts of the deltas. -/
def deltaCuts : List Nat := [2714, 2716, 2717, 2722, 2726, 2729, 2741, 2758, 2767, 4339, 5094]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
