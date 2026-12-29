module

public import ProverAsm.Layout.X64.GPowInit.OfContracts

/-!
# `TABLES`' initializer stops only at a failed allocation

`gpow_init_fail_of_contracts`: `gpow_init_of_contracts` with the stops named, for `TABLES` not at address `0`.
-/

namespace ProverAsm.Layout.X64.GPowInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64

public section

/-- **`g_pow`'s `TABLES` initializer stops only at a failed allocation**, from the runtime's contracts, the placed code and the address of `TABLES` (`hT0`). -/
theorem gpow_init_fail_of_contracts [Host] {kI kC kF kc kr kf : Nat}
    (hpI : Placed ProverX64V3Clmul.Isa.FieldKClosure0.code kI)
    (hpC : Placed ProverX64V3Clmul.Isa.FieldKClosure05.code kC)
    (hpF : Placed ProverX64V3Clmul.Isa.FieldKFromIter.code kF)
    (hpc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveIsa.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code kf) (hdk : DfKept)
    {rt : Runtime} {S0 Sw Sc : Nat} {tb cell : BitVec 64} {off : Nat}
    (h : RuntimeContracts rt S0 Sw tb cell off) (hSc : S0 + 128 ≤ Sc) (hT0 : addrOf gPowTablesLabel ≠ 0) :
    GPowInitFailSpec rt (Sc + 96 + Closure.gFrame + onceFrame + 48) := by
  obtain ⟨hc, -, honce⟩ := h
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact (Init.gpow_init_to hpI hdk (honce _) (fun _ h ↦ h.atStop)
    (Closure.closure_to hpC hdk (FromIter.from_iter_to hpF (ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec hpc (by omega))
      (hmal.up (by omega)) (fun _ h ↦ h) (.of_fail (Nat.le_refl _) (kReserve_fail hpr hpf hmal hre hSc)) (Nat.le_refl _)))).fail hT0

end

#guard_axioms gpow_init_fail_of_contracts

end ProverAsm.Layout.X64.GPowInit
