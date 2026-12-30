module

public import ProverAsm.Layout.X64.GPowInit.OfContracts

/-!
# Where `TABLES`' initializer stops

`gpow_init_to_of_contracts`: `gpow_init_of_contracts` with the stops named. For `TABLES` not at address `0`, `GPowInitTo.fail` leaves only a failed allocation.
-/

namespace ProverAsm.Layout.X64.GPowInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64

public section

/-- **`g_pow`'s `TABLES` initializer**, from the runtime's contracts and the placed code: it stops at a failed allocation, or at a stop entry when `TABLES` is at address `0`. -/
theorem gpow_init_to_of_contracts [Host] {kI kC kF kc kr kf : Nat}
    (hpI : Placed ProverX64V3Clmul.Isa.FieldKClosure0.code kI)
    (hpC : Placed ProverX64V3Clmul.Isa.FieldKClosure05.code kC)
    (hpF : Placed ProverX64V3Clmul.Isa.FieldKFromIter.code kF)
    (hpc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveIsa.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code kf) (hdk : DfKept)
    {rt : Runtime} {S0 Sw Sc : Nat} {tb cell : BitVec 64} {off : Nat}
    (h : RuntimeContracts rt S0 Sw tb cell off) (hSc : S0 + 128 ≤ Sc) :
    GPowInitTo FailStop rt (Sc + 96 + Closure.gFrame + onceFrame + 48) := by
  obtain ⟨hc, -, honce⟩ := h
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact Init.gpow_init_to hpI hdk (honce _) (fun _ h ↦ h.atStop)
    (Closure.closure_to hpC hdk (FromIter.from_iter_to hpF (ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec hpc (by omega))
      (hmal.up (by omega)) (fun _ h ↦ h) (.of_fail (Nat.le_refl _) (kReserve_fail hpr hpf hmal hre hSc)) (Nat.le_refl _)))

end

#guard_axioms gpow_init_to_of_contracts

end ProverAsm.Layout.X64.GPowInit
