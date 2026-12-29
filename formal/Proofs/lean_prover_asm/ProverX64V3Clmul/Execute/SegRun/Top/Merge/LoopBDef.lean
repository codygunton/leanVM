module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteKeep
public import Elf.X64.Sym.LoadBytes
public import ProverX64V3Clmul.Execute.SegRun.Launch.Done
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts

/-!
# Part of `LoopB` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB`:
`rest`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

public section

/-- **The entries a vector loop of `k` leaves to the next loop**: `len mod k`, or `k` when `k`
divides `len` (the walks' `(len & (k - 1)) == 0 ? k : len & (k - 1)`). -/
@[expose] def rest (k L : Nat) : Nat := if L % k = 0 then k else L % k

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
