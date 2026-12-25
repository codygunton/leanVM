module

public import ProverAsm.Layout.X64.GPowInit.Spec
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `g_pow`'s `TABLES` initializer's contract from the placed code and the runtime's contracts

`gpow_init` takes its callees' contracts as hypotheses. `gpow_init_closed` takes `clmul`'s from its placed code
(`clmul_spec`), `isa`'s `do_reserve_and_handle`'s from its and `finish_grow`'s (`reserve_isa_spec`), and `malloc`'s,
`realloc`'s and `Once::call`'s from the end statements' `RuntimeContracts`. What stays a hypothesis is `DfKept`, the
host's direction flag kept by every step (`dfKept_stripZmmsDf`, `dfKept_of_all`).
-/

namespace ProverAsm.Layout.X64.GPowInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout.GPowInit

@[expose] public section

/-- The initializer's stack over a runtime with `S0` bytes: `do_reserve_and_handle` and `finish_grow` take `128`,
`spec_from_iter` `96`, then the closure's frame, `Once::call`'s and `initialize`'s `48`. -/
def gpowInitStack (S0 : Nat) : Nat := S0 + 128 + 96 + Closure.gFrame + onceFrame + 48

end

public section

/-- **`g_pow`'s `TABLES` initializer meets `GPowInitSpec`** on the placed code of `OnceLock::initialize` (`kI`), its
closure (`kC`), `spec_from_iter` (`kF`), `clmul` (`kM`), `isa`'s `do_reserve_and_handle` (`kR`) and `finish_grow`
(`kG`), under the runtime's contracts at the budget `S0`. -/
theorem gpow_init_closed [Host] {kI kC kF kM kR kG : Nat}
    (hpI : Placed ProverX64V3Clmul.Isa.FieldKClosure0.code kI)
    (hpC : Placed ProverX64V3Clmul.Isa.FieldKClosure05.code kC)
    (hpF : Placed ProverX64V3Clmul.Isa.FieldKFromIter.code kF)
    (hpM : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kM)
    (hpR : Placed ProverX64V3Clmul.Runtime.ReserveIsa.code kR)
    (hpG : Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code kG) (hdk : DfKept)
    {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat} (hC : RuntimeContracts rt S0 Sw tb cell off) :
    GPowInitSpec rt (gpowInitStack S0) := by
  obtain ⟨⟨-, -, -, -, hmal, -, hre, -⟩, -, honce⟩ := hC
  unfold gpowInitStack
  exact gpow_init hpI hpC hpF hdk (Sc := S0 + 128)
    (ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec hpM (by omega)) (MallocSpec.up hmal (by omega))
    (ProverAsm.Runtime.X64.Reserve.reserve_isa_spec hpR hpG hmal hre (Nat.le_refl _) (by decide)
      (Nat.dvd_refl 8) (by decide)) (honce _)

end

#guard_axioms gpow_init_closed

end ProverAsm.Layout.X64.GPowInit
