module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts

/-!
# `merge`'s deltas and `ensure` in `segments::run` (x86-64): the cuts

From `2698` (`.LSegmentsRun_396`) the merge sets each overlay cell's `delta` to memory's count less
the count the segment found (`o.delta = m.cell(cell).count.checked_sub(o.init)?`,
`segments.rs:393-397`) but in `held` (frame words `160`, `36`): it scans the overlay's
`RawTable<(u32, Over)>` (output offset `408`, 48-byte buckets, `items` at `432`) group by group; a
count below `init` is the failure `4339`. Then `m.ensure(seg.used - 1)` when `seg.used > m.used`
(`Mem::grow`, `2766`), and the links' move (`2767`, `Merge.Mid`).

Cuts (own ghosts from `80`): `2726` (`.LSegmentsRun_402`, the items left in RAX, ghost 80, the
group's mask R8D, ghost 81, its buckets' end RCX, ghost 82, the next group RDX, ghost 83), `2729`
(the next group, region 14), `2741` (bucket `tzcnt` of the group, its 48 bytes, region 14, at
`RCX + ghost 84`), `2714` (its cell's page slot), `2716` (the cell's count: the page's pointer,
ghost 85, and offset, ghost 86, region 15 the cell), `2717` (the count, ghost 89), `2722` (the
bucket done), `2758` (`ensure` next), `2767` (`.LSegmentsRun_410`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc)

@[expose] public section

/-- `2698`: the overlay's first group (region 14, read-only, 16-aligned). -/
def cDelta0 : Cut2 :=
  aligned14 (sc 2698 [] (words := mw) (rs := [outR, (46, 16)]) (al := [outAl, (ovC, 14, 0)]) (ro := [14]))

/-- The scan's registers. -/
def deltaRegs : List (Reg64 × Sym) := [(.rax, .var 80), (.r8, .var 81), (.rcx, .var 82)]

/-- `2726` (`.LSegmentsRun_402`): the group's mask tested, no window. -/
def cDeltaTest : Cut2 := sc 2726 ((.rdx, .var 83) :: deltaRegs) (words := mw) (rs := [outR]) (al := [outAl])

/-- `2729` (`.LSegmentsRun_403`): the next group (region 14, read-only, 16-aligned). -/
def cDeltaScan : Cut2 :=
  aligned14 (sc 2729 ((.rdx, .var 83) :: deltaRegs) (words := mw) (rs := [outR, (46, 16)])
    (al := [outAl, (.var 83, 14, 0)]) (ro := [14]))

/-- The bucket's end: `RCX` plus ghost 84. -/
def ovBucket : Sym := .bin .add .W64 (.var 82) (.var 84)

/-- `2741`: the bucket (region 14, 48 bytes, written: its `delta`). -/
def cDeltaBucket : Cut2 :=
  sc 2741 ((.r9, .var 84) :: (.rdx, .var 83) :: deltaRegs) (words := mw) (rs := [outR, (46, 48)])
    (al := [outAl, (ovBucket, 14, 48)])

/-- `2714`: the cell's page slot (region 15, read-only), the page index ghost 87, the cell's index
in RSI (ghost 88). -/
def cDeltaPage : Cut2 :=
  sc 2714 ((.rdi, .var 87) :: (.rsi, .var 88) :: (.r10, .var 65) :: (.r9, .var 84) ::
      (.rdx, .var 83) :: deltaRegs) (words := mw) (rs := [outR, (46, 48), (47, 8)])
    (al := [outAl, (ovBucket, 14, 48), (.bin .add .W64 (.var 65) (x8 (.var 87)), 15, 0)])
    (ro := [15])

/-- `2716`: the cell's count (region 15, the cell, read-only). -/
def cDeltaCell : Cut2 :=
  sc 2716 ((.rdi, .var 85) :: (.rsi, .var 86) :: (.r9, .var 84) :: (.rdx, .var 83) :: deltaRegs)
    (words := mw) (rs := [outR, (46, 48), (47, 32)])
    (al := [outAl, (ovBucket, 14, 48), (.bin .add .W64 (.var 85) (.var 86), 15, 0)]) (ro := [15])

/-- `2717` (`.LSegmentsRun_399`): the cell's count in ESI (ghost 89), the bucket's `delta` next. -/
def cDeltaSub : Cut2 :=
  sc 2717 ((.rsi, .var 89) :: (.r9, .var 84) :: (.rdx, .var 83) :: deltaRegs) (words := mw) (rs := [outR, (46, 48)])
    (al := [outAl, (ovBucket, 14, 48)])

/-- `2722` (`.LSegmentsRun_401`): the bucket done, the next. -/
def cDeltaNext : Cut2 := sc 2722 ((.rdx, .var 83) :: deltaRegs) (words := mw) (rs := [outR]) (al := [outAl])

/-- `2758` (`.LSegmentsRun_408`): the deltas done, `ensure` next. -/
def cEnsure : Cut2 := sc 2758 [] (words := mw) (rs := [outR]) (al := [outAl]) (ret := 2767)

/-- `2767`: the links' move next (`Merge.Mid`). -/
def cLinks0 : Cut2 := sc 2767 [] (rs := [outR]) (al := [outAl])

/-- The legacy `2767` state, for the second half's `initRo` walks. -/
def sLinks0 : SState := initRo [] seedRegions [(.rsp, .ptr 0 8)] [] [] seedAliases

/-- The cuts of the deltas. -/
def deltaCuts : List Nat := [2714, 2716, 2717, 2722, 2726, 2729, 2741, 2758, 2767, 4339, 5094]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
