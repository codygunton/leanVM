module

public import ProverX64V3Clmul.Trace.Append.Whole
public import ProverX64V3Clmul.Trace.Drow
public import ProverX64V3Clmul.Trace.Krow
public import ProverX64V3Clmul.Trace.Srow
public import ProverAsm.Runtime.X64.OfContracts
import ProverAsm.Heavy

/-!
# `RowSet::append` from the runtime's contracts

`append_spec_of_contracts`: `append_spec` with every callee discharged: `RawVec<Event>::grow_one`,
`malloc`, `do_reserve_and_handle`, the futex wake, `__tls_get_addr`, `free` and `drain` from the
runtime's contracts, the tables' jobs by their trampolines' proofs (`tblJob_of_placed`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.OfContracts

public section

/-- **Each table's trampoline's contract** (`TblJob`) from the three trampolines' code, for a
worker's stack of at least 56 bytes. -/
theorem tblJob_of_placed [Host] {kd ks kk : Nat}
    (hpd : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code ks)
    (hpk : Placed ProverX64V3Clmul.Execute.TraceRowsClosure02.code kk)
    (rt : Runtime) {Sd : Nat} (hSd : 56 ≤ Sd) (A : AGhost) : ∀ t : Tbl, TblJob rt Sd A t
  | .set => fun L hc ↦
    ProverX64V3Clmul.Trace.Srow.trampoline_spec hps rt A.tbs A.off hSd L hc Tbl.set.vt A.cell _
  | .kec => fun L hc ↦
    ProverX64V3Clmul.Trace.Krow.trampoline_spec hpk rt A.tbs A.off hSd L hc Tbl.kec.vt A.cell _
  | .xor => fun L hc ↦
    ProverX64V3Clmul.Trace.Drow.trampoline_spec hpd rt A.tbs A.off hSd L hc Tbl.xor.vt A.cell _
  | .mul => fun L hc ↦
    ProverX64V3Clmul.Trace.Drow.trampoline_spec hpd rt A.tbs A.off hSd L hc Tbl.mul.vt A.cell _
  | .deref => fun L hc ↦
    ProverX64V3Clmul.Trace.Drow.trampoline_spec hpd rt A.tbs A.off hSd L hc Tbl.deref.vt A.cell _
  | .jump => fun L hc ↦
    ProverX64V3Clmul.Trace.Drow.trampoline_spec hpd rt A.tbs A.off hSd L hc Tbl.jump.vt A.cell _

/-- **`RowSet::append` meets its contract**, from the runtime's contracts at `S0` and the workers'
`SW` and the placed code alone: `append` calls the runtime with `S ≥ S0 + 128` bytes of stack, the
wake and `__tls_get_addr` with `Sw ≥ S0`; `drain` runs its jobs with `Sd` between `S0` and `SW`. -/
theorem append_spec_of_contracts [Host] {K0 kg kr kf kd ks kk : Nat} {rt : Runtime}
    {S0 SW S Sw Sd : Nat} {tb cell : BitVec 64} {off : Nat}
    (hcode : Placed ProverX64V3Clmul.Execute.RowSetAppend.code K0)
    (hpg : Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code kg)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hpd : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code ks)
    (hpk : Placed ProverX64V3Clmul.Execute.TraceRowsClosure02.code kk)
    (h : RuntimeContracts rt S0 SW tb cell off) (hS : S0 + 128 ≤ S) (hSw : S0 ≤ Sw)
    (hSd : S0 ≤ Sd) (hSdW : Sd ≤ SW) (h56 : 56 ≤ Sd) :
    RowSetAppendSpec rt S Sw Sd tb cell off := by
  obtain ⟨hc, hdr, -⟩ := h
  have hgrow := eventGrowOne_of_contracts hpg hpf hc hS
  have hres := reserveCore_of_contracts (size := 24) (align := 8) hpr hpf hc hS (by decide)
    (by decide) (by decide)
  obtain ⟨-, -, -, -, hmal, -, -, -, hfree, hwake, htls, hplt, -⟩ := hc
  exact append_spec hcode hgrow (hmal.up (by omega)) hres (hwake.up hSw) (htls.up hSw) hplt
    (hfree.up (by omega)) (hdr Sd hSd hSdW).1 fun A _ ↦ tblJob_of_placed hpd hps hpk rt h56 A

end

#guard_axioms tblJob_of_placed
#guard_axioms append_spec_of_contracts

end ProverX64V3Clmul.Trace.Append
