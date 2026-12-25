module

public import ProverAsm.Bus.X64.LayoutTables.Pair.Spec
public import ProverAsm.Runtime.X64.OfContractsRest
import ProverAsm.Heavy

/-!
# `Flushes::pair` from the runtime's contracts

`pair_spec_of_contracts`: `pair_spec` with `RawVec<Vec<Form>>::grow_one` from the runtime's
contracts.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Pair

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`Flushes::pair` meets its contract**, from the runtime's contracts at `S0` and the placed
code: `pair`'s 48 bytes and `grow_one`'s 128 above `S0`. -/
theorem pair_spec_of_contracts [Host] {k kg kf : Nat} {rt : Runtime} {S0 S : Nat}
    {tb cell : BitVec 64} {off : Nat} (hp : Placed ProverX64V3Clmul.Verifier.FlushesPair.code k)
    (hpg : Placed ProverX64V3Clmul.Verifier.LayoutFormGrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 176 ≤ S) : PairSpec rt S :=
  pair_spec hp
    (ProverAsm.Runtime.X64.OfContracts.formsGrowOne_of_contracts hpg hpf hc (Nat.le_refl _))
    (by omega)

end

#guard_axioms pair_spec_of_contracts

end ProverAsm.Bus.X64.LayoutTables.Pair
