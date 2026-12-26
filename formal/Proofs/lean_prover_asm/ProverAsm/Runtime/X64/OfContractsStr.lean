module

public import ProverAsm.Runtime.X64.GrowOneHashPair
public import ProverAsm.Runtime.X64.GrowOneStr
public import ProverAsm.Runtime.X64.GrowOneUsize
public import ProverAsm.Runtime.X64.OfContracts
import ProverAsm.Heavy

/-!
# `grow_one` for `usize`, `&str` and hash pairs from the runtime's contracts

As `OfContracts.lean`, for the copies of `GrowOneUsize.lean` (`verifier`), `GrowOneStr.lean`
(`leanvm_prover_pin`) and `GrowOneHashPair.lean` (`primitives`, whose `finish_grow` takes 48 bytes
of stack, not 80).
-/

namespace ProverAsm.Runtime.X64.OfContracts

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.RawVec

public section

variable [Host] {k kf : Nat} {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`RawVec<usize>::grow_one`** (`verifier`) from the runtime's contracts. -/
theorem usizeGrowOne_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.GrowOneVerifier.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneUsize.usizeGrowOneSym 8 8 rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact GrowOneUsize.usize_spec hp (FinishGrow.fg_spec_verifier hpf hmal hre (Nat.le_refl _))
    (by omega)

/-- **`RawVec<&str>::grow_one`** (`leanvm_prover_pin`) from the runtime's contracts. -/
theorem strGrowOne_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneStr.strGrowOneSym 16 8 rt S :=
  GrowOneStr.str_spec hp (fgPin_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<[[u8; 32]; 2]>::grow_one`** (`primitives`) from the runtime's contracts. -/
theorem hashPairGrowOne_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow2.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 96 ≤ S) :
    GrowOneSpecFor GrowOneHashPair.hashPairGrowOneSym 64 1 rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact GrowOneHashPair.hashPair_spec hp (FinishGrowPrim.fg_spec hpf hmal hre (Nat.le_refl _))
    (by omega)

end

#guard_axioms usizeGrowOne_of_contracts
#guard_axioms strGrowOne_of_contracts
#guard_axioms hashPairGrowOne_of_contracts

end ProverAsm.Runtime.X64.OfContracts
