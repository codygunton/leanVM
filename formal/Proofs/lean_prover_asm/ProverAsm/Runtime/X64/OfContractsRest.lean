module

public import ProverAsm.Runtime.X64.GrowOneRest
public import ProverAsm.Runtime.X64.GrowOneU32
public import ProverAsm.Runtime.X64.OfContracts
import ProverAsm.Heavy

/-!
# The remaining copies of `grow_one` from the runtime's contracts

As `OfContracts.lean`, for the copies of `GrowOneU32.lean` and `GrowOneRest.lean` and for
`keccak_gkr`'s `[F192; 4]`: 128 bytes of stack above the C library's `S0`, 96 for `keccak_gkr`'s,
whose `finish_grow` takes 48.
-/

namespace ProverAsm.Runtime.X64.OfContracts

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.RawVec

public section

variable [Host] {k kf : Nat} {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`RawVec<u32>::grow_one`** from the runtime's contracts. -/
theorem u32GrowOne_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneU32.u32GrowOneSym 4 4 rt S :=
  GrowOneU32.u32_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<(u8, u32)>::grow_one`**, a segment's pending counts, from the runtime's
contracts. -/
theorem u8u32GrowOne_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne4.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneU32.u8u32GrowOneSym 8 4 rt S :=
  GrowOneU32.u8u32_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<leaf::Block>::grow_one`** from the runtime's contracts. -/
theorem blockGrowOne_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.LeafBlockGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneRest.blockGrowOneSym 40 8 rt S :=
  GrowOneRest.block_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<Vec<layout::Form>>::grow_one`** (`verifier`) from the runtime's contracts. -/
theorem formsGrowOne_of_contracts
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Verifier.LayoutFormGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor GrowOneRest.formsGrowOneSym 24 8 rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact GrowOneRest.forms_spec hp (FinishGrow.fg_spec_verifier hpf hmal hre (Nat.le_refl _))
    (by omega)

/-- **`RawVec<[F192; 4]>::grow_one`** (`keccak_gkr`) from the runtime's contracts. -/
theorem f192x4GrowOne_of_contracts (hp : NativeRustcX64.Placed ProverX64V3Clmul.Field.Gf264x3F192GrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow4.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 96 ≤ S) :
    GrowOneSpecFor GrowOneCopies.f192x4GrowOneSym 96 8 rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact GrowOneCopies.f192x4_spec hp
    (GrowOneRest.fgSpecK_of_kg (FinishGrowKg.fg_spec hpf hmal hre (Nat.le_refl _))) (by omega)

end

#guard_axioms u32GrowOne_of_contracts
#guard_axioms u8u32GrowOne_of_contracts
#guard_axioms blockGrowOne_of_contracts
#guard_axioms formsGrowOne_of_contracts
#guard_axioms f192x4GrowOne_of_contracts

end ProverAsm.Runtime.X64.OfContracts
