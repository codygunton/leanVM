module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# `JobAt` of an `append` job from its words (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- `JobAt` of an `append` job from its words and its vtable's `call` slot. -/
theorem jobAt_of [Kraken.Labels] {k : RowKind} {data vt p : BitVec 64} {n : Nat} {d : DataMem} (h0 : data ≠ 0)
    (hd : WordAt d (p + BitVec.ofNat 64 poolJob) 8 data.toNat) (hv : WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 vt.toNat)
    (hn : WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 n)
    (hs : WordAt d (vt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! k.trampoline).toBitVec.toNat)
    (hnw : NoWrap vt (vtableCall + 8)) : JobAt p (appendJob k data vt n) d :=
  ⟨h0, hd, hv, hn, hs, hnw⟩

end

#guard_axioms jobAt_of

end ProverX64V3Clmul.Trace.Append.Body
