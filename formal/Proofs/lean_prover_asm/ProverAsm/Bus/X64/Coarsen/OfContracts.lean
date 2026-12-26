module

public import ProverAsm.Bus.X64.Coarsen.Spec
public import ProverAsm.Runtime.X64.OfContracts
import ProverAsm.Heavy

/-!
# `gkr::coarsen` from the runtime's contracts

`coarsen_spec_of_contracts`: `coarsen_spec` with `malloc` and `do_reserve_and_handle` from the
runtime's contracts.
-/

namespace ProverAsm.Bus.X64.Coarsen

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Bus.Balance

public section

/-- **`gkr::coarsen` meets its contract**, from the runtime's contracts at `S0` and the placed code:
`coarsen`'s 96 bytes and `do_reserve_and_handle`'s 128 above `S0`. -/
theorem coarsen_spec_of_contracts [Host] {k kr kf : Nat} {rt : Runtime} {S0 S : Nat}
    {tb cell : BitVec 64} {off : Nat} (hp : Placed ProverX64V3Clmul.Bus.GkrCoarsen.code k)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveCore.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 224 ≤ S) : CoarsenSpec rt S := by
  have hres := ProverAsm.Runtime.X64.OfContracts.reserveCore_of_contracts (size := 16) (align := 8)
    hpr hpf hc (Nat.le_refl _) (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, -, -, hmal, -⟩ := hc
  exact coarsen_spec hp (hmal.up (by omega)) hres (by omega)

end

#guard_axioms coarsen_spec_of_contracts

end ProverAsm.Bus.X64.Coarsen
