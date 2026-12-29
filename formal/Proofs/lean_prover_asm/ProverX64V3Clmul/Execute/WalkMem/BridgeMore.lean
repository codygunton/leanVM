module

public import ProverAsm.Model.Segments.SizesBy
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public import ProverX64V3Clmul.Execute.SegWalk.ErrCallees

/-!
# Part of `Bridge` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Bridge`:
`inRange_mono`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

variable {d d' : DataMem}

theorem inRange_mono {a p : BitVec 64} {n N : Nat} (h : n ≤ N) (hp : InRange a n p) :
    InRange a N p := Nat.lt_of_lt_of_le hp h

end

end ProverX64V3Clmul.Execute.WalkMem
