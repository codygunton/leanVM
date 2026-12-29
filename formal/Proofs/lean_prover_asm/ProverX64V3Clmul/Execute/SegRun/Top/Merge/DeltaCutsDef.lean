module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts

/-!
# Part of `DeltaCuts` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts`:
`cDelta0`, `cDeltaCell`, `cDeltaSub`, `cDeltaBucket`, `cDeltaPage`, `cDeltaNext`, `cLinks0`, `cEnsure`, `cDeltaScan`, `cDeltaTest`, `deltaRegs`, `ovBucket`.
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

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
