module

public import ProverX64V3Clmul.Trace.Append.Whole
public import ProverAsm.Runtime.X64.OfContracts
import ProverAsm.Heavy

/-!
# `RowSet::append` from the runtime's contracts

`append_spec_of_contracts`: `append_spec` with its runtime callees (`RawVec<Event>::grow_one`,
`malloc`, `do_reserve_and_handle`, the futex wake, `__tls_get_addr`, `free`) from
`Contracts rt S0 tb cell off`. Two hypotheses stay: `drain`'s contract at every ghost's
`WORKER_ID` cell and `SCRATCH` offset, which `Contracts` gives only at its own `cell` and `off`
(`RowSetAppendSpec` does not fix the ghost's), and the tables' jobs (`TblJob`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.OfContracts

public section

/-- **`RowSet::append` meets its contract**, from the runtime's contracts at `S0`: `append` calls
the runtime with `S ≥ S0 + 128` bytes of stack, the wake and `__tls_get_addr` with `Sw ≥ S0`. -/
theorem append_spec_of_contracts [Host] {K0 kg kr kf : Nat} {rt : Runtime} {S0 S Sw Sd : Nat}
    {tb cell : BitVec 64} {off : Nat}
    (hcode : Placed ProverX64V3Clmul.Execute.RowSetAppend.code K0)
    (hpg : Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code kg)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) (hSw : S0 ≤ Sw)
    (hdr : ∀ A : AGhost, A.tbk = tb → DrainSpecRaceFree rt Sd A.cell A.off)
    (hjob : ∀ A : AGhost, A.tbk = tb → ∀ t, TblJob rt Sd A t) :
    RowSetAppendSpec rt S Sw Sd tb := by
  have hgrow := eventGrowOne_of_contracts hpg hpf hc hS
  have hres := reserveCore_of_contracts (size := 24) (align := 8) hpr hpf hc hS (by decide)
    (by decide) (by decide)
  obtain ⟨-, -, -, -, hmal, -, -, -, hfree, hwake, htls, hplt, -⟩ := hc
  exact append_spec hcode hgrow (hmal.up (by omega)) hres (hwake.up hSw) (htls.up hSw) hplt
    (hfree.up (by omega)) hdr hjob

end

#guard_axioms append_spec_of_contracts

end ProverX64V3Clmul.Trace.Append
