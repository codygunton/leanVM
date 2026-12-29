module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCalleesPart
public import ProverAsm.Runtime.X64.AllocCut
public import ProverAsm.Heavy

/-!
# Part of `Kit` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit`:
`at_off`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

theorem at_off {b q : BitVec 64} {n : Nat} (h : InRange b n q) : ∃ i < n, q = b + BitVec.ofNat 64 i :=
  ⟨(q - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
