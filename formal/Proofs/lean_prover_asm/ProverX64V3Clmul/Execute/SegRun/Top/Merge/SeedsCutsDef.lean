module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts

/-!
# Part of `SeedsCuts` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts`:
`cSeedsIn`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc)

@[expose] public section

/-- `2462`, past the head's checks: no window (`Merge.SeedsP`). -/
def cSeedsIn : Cut2 := sc 2462 [] (words := hw) (rs := [outR]) (al := [outAl])

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
