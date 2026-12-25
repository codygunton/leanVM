module

public import ProverAsm.Bus.X64.BalanceCallees.GrowOne
public import ProverAsm.Bus.X64.BalanceCallees.Send
public import ProverAsm.Runtime.X64.OfContracts
import ProverAsm.Heavy

/-!
# `prove_balance`'s allocating callees from the runtime's contracts

`prove_balance`'s copies of `grow_one` (128 bytes above the C library's `S0`) and
`ProverState::send` (its own 48 and `do_reserve_and_handle`'s 80), from
`Contracts rt S0 tb cell off` and the placed code. Its `__rust_alloc` and
`do_reserve_and_handle` are `Runtime/X64/OfContracts.lean`'s.
-/

namespace ProverAsm.Bus.X64.BalanceCallees

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.OfContracts
open ProverAsm.Contract.Bus.BalanceCallees

public section

variable [Host] {k kf : Nat} {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`RawVec<LeafBlock>::grow_one`** from the runtime's contracts. -/
theorem leafBlockGrowOne_of_contracts
    (hp : Placed ProverX64V3Clmul.Bus.LeafLeafBlockGrowOne.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) : LeafBlockGrowOneSpec rt S :=
  GrowOne.leaf_block_grow_one_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<(Source, F192)>::grow_one`** from the runtime's contracts. -/
theorem termGrowOne_of_contracts (hp : Placed ProverX64V3Clmul.Bus.LeafSourceGrowOne.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) : TermGrowOneSpec rt S :=
  GrowOne.term_grow_one_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<(usize, usize)>::grow_one`** from the runtime's contracts. -/
theorem pairGrowOne_of_contracts (hp : Placed ProverX64V3Clmul.Std.RawVecGrowOne6.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) : PairGrowOneSpec rt S :=
  GrowOne.pair_grow_one_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`RawVec<ColumnClaim>::grow_one`** from the runtime's contracts. -/
theorem columnClaimGrowOne_of_contracts
    (hp : Placed ProverX64V3Clmul.Bus.LeafColumnClaimGrowOne.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) : ColumnClaimGrowOneSpec rt S :=
  GrowOne.column_claim_grow_one_spec hp (fgCore_of_contracts hpf hc (Nat.le_refl _)) (by omega)

/-- **`ProverState::send`** from the runtime's contracts. -/
theorem send_of_contracts {kr : Nat} (hp : Placed ProverX64V3Clmul.Transcript.ProverStateSend.code k)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) : SendSpec rt S :=
  Send.send_spec hp (reserveFs_of_contracts hpr hpf hc (Nat.le_refl _)) (by omega)

end

#guard_axioms leafBlockGrowOne_of_contracts
#guard_axioms termGrowOne_of_contracts
#guard_axioms pairGrowOne_of_contracts
#guard_axioms columnClaimGrowOne_of_contracts
#guard_axioms send_of_contracts

end ProverAsm.Bus.X64.BalanceCallees
