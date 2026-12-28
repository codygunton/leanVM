module

public import ProverAsm.Layout.X64.GPowInit.Spec
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
public import ProverAsm.Runtime.X64.ReserveIsa
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `g_pow`'s `TABLES` initializer from the runtime's contracts

`gpow_init_of_contracts`: `gpow_init` with every callee discharged: `clmul` by its proof, `malloc`
and `isa`'s `do_reserve_and_handle` from the runtime's contracts at `S0`, and `Once::call`, at the
closure's budget, from `RuntimeContracts`, which has it at every budget.
-/

namespace ProverAsm.Layout.X64.GPowInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout.GPowInit

public section

/-- **`g_pow`'s `TABLES` initializer meets `GPowInitSpec`**, from the runtime's contracts and the
placed code alone. -/
theorem gpow_init_of_contracts [Host] {kI kC kF kc kr kf : Nat}
    (hpI : Placed ProverX64V3Clmul.Isa.FieldKClosure0.code kI)
    (hpC : Placed ProverX64V3Clmul.Isa.FieldKClosure05.code kC)
    (hpF : Placed ProverX64V3Clmul.Isa.FieldKFromIter.code kF)
    (hpc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveIsa.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code kf) (hdk : DfKept)
    {rt : Runtime} {S0 Sw Sc : Nat} {tb cell : BitVec 64} {off : Nat}
    (h : RuntimeContracts rt S0 Sw tb cell off) (hSc : S0 + 128 ≤ Sc) :
    GPowInitSpec rt (Sc + 96 + Closure.gFrame + onceFrame + 48) := by
  obtain ⟨hc, -, honce⟩ := h
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  have hres := ProverAsm.Runtime.X64.ReserveIsa.reserve_isa_spec (size := 8) (align := 8) hpr hpf hmal hre hSc
    (by decide) (by decide) (by decide)
  exact gpow_init (Sc := Sc) hpI hpC hpF hdk
    (ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec hpc (by omega)) (hmal.up (by omega)) hres
    (honce _)

end

#guard_axioms gpow_init_of_contracts

end ProverAsm.Layout.X64.GPowInit
