module

public import ProverX64V3Clmul.Pool.FinishCall.Finish
public import ProverAsm.Runtime.X64.OfContracts
import ProverAsm.Heavy

/-!
# `finish`'s runtime callees from the runtime's contracts

`callees_of_contracts`: the contracts `finish_spec` and `finishSpec` take of the futex wake,
`__rust_alloc`, `do_reserve_and_handle` (200-byte elements), `memcpy` and `free`, each at its own
budget, from `Contracts rt S0 tb cell off`. `finishSpec_of_contracts` is `finishSpec` with them:
`drain`'s contract at every cell and offset and `RowSet::append`'s at every thread pointer,
cell and offset stay.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.OfContracts
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (RowSetAppendSpec)

public section

variable [Host] {k ka kr kfg : Nat} {rt : Runtime} {S0 Sw Sa Sr Sm Sf : Nat}
  {tb cell : BitVec 64} {off : Nat}

/-- **`finish`'s runtime callees**, each at its budget, from the runtime's contracts at `S0`. -/
theorem callees_of_contracts (hpa : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kfg)
    (hc : Contracts rt S0 tb cell off) (hSw : S0 ≤ Sw) (hSa : S0 + 16 ≤ Sa) (hSr : S0 + 128 ≤ Sr)
    (hSm : S0 ≤ Sm) (hSf : S0 ≤ Sf) :
    FutexWakeSpec Sw ∧ RustAllocSpec rt Sa ∧ ReserveSpecFor coreReserveSym 200 8 true rt Sr ∧
      MemcpySpec Sm ∧ FreeSpec rt Sf := by
  have halloc := rustAlloc_of_contracts hpa hc hSa
  have hres := reserveCore_of_contracts (size := 200) (align := 8) hpr hpf hc hSr (by decide)
    (by decide) (by decide)
  obtain ⟨-, -, hcpy, -, -, -, -, -, -, -, hfree, hwake, -⟩ := hc
  exact ⟨hwake.up hSw, halloc, hres, hcpy.up hSm, hfree.up hSf⟩

/-- **`FinishSpec`**, with the runtime's callees from its contracts. -/
theorem finishSpec_of_contracts (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k)
    (hdk : DfKept) {S Sd Sap kF kC : Nat}
    (htrF : Placed ProverX64V3Clmul.Execute.ExecuteRunClosure02.code kF)
    (htrC : Placed ProverX64V3Clmul.Execute.FinishClosure2Closure0.code kC)
    (hpa : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kfg)
    (hc : Contracts rt S0 tb cell off) (hSw : S0 ≤ Sw) (hSa : S0 + 16 ≤ Sa) (hSr : S0 + 128 ≤ Sr)
    (hSm : S0 ≤ Sm) (hSf : S0 ≤ Sf) (hSd : 208 ≤ Sd)
    (hdr : ∀ cell off, DrainSpecRaceFree rt Sd cell off)
    (happ : ∀ tbk cell off, RowSetAppendSpec rt Sap Sw Sd tbk cell off) :
    FinishSpec k rt S Sw Sd Sa Sr Sm Sap Sf :=
  have ⟨hwake, halloc, hres, hcpy, hfree⟩ :=
    callees_of_contracts hpa hpr hpf hc hSw hSa hSr hSm hSf
  finishSpec hp hdk hwake hdr htrF htrC hSd halloc hres hcpy happ hfree

end

#guard_axioms callees_of_contracts
#guard_axioms finishSpec_of_contracts

end ProverX64V3Clmul.Pool.FinishCall
