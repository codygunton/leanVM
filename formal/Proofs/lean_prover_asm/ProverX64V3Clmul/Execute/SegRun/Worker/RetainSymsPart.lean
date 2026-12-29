module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainSymsDef

/-!
# Part of `RetainSyms` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Worker.RetainSyms`:
`blsrS`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- Ghost 77 after a bucket (`bucketA`/`mirA` to `headA`, and B's): `x & (x - 1)` on 32 bits. -/
def blsrS (x : Sym) : Sym := .bin .and .W32 x (.bin .sub .W32 x (.lit 1))

end

end ProverX64V3Clmul.Execute.SegRun.Worker
