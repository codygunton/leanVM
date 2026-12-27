module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# `DrainPre` from its parts (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- `DrainPre` from its parts, the pool `p` in RDI. -/
theorem drainPre_of [Kraken.Labels] {S T : Nat} {job : Job} {cell : BitVec 64} {c w0 : Nat} {m : MachineData} {p : BitVec 64}
    (hp : reg m .rdi = p) (hst : StackOk m (S + drainFrame)) (hal : (rspOf m).toNat % 16 = 8) (htopo : TopologyAt T m.dmem)
    (hnw : NoWrap p poolBytes) (hctr : WordAt m.dmem (p + BitVec.ofNat 64 poolCounter) 8 c) (hjob : JobAt p job m.dmem)
    (hcell : WordAt m.dmem cell 8 w0) (hw : w0 < T) (hdf : m.df = false) : DrainPre S T job cell c w0 m := by
  subst hp
  exact ⟨hst, hal, htopo, hnw, hctr, hjob, hcell, hw, hdf⟩

end

#guard_axioms drainPre_of

end ProverX64V3Clmul.Trace.Append.Body
