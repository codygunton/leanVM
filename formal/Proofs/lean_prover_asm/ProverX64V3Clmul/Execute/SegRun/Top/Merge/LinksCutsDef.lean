module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts

/-!
# Part of `LinksCuts` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCuts`:
`cEvents0`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc)

@[expose] public section

/-- `3022` (`.LSegmentsRun_451`): the events next. -/
def cEvents0 : Cut2 := sc 3022 [] (words := mw) (rs := [outR]) (al := [outAl])

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
