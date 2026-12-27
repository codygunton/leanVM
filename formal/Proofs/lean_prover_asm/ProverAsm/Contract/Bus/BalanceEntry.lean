module

public import ProverAsm.Contract.Bus.Balance

/-!
# `leaf::prove_balance`: what its cut proofs take from the entry

`BalanceEntry` is the part of the entry state that the cuts' frame and the transcript's calls use. It asks more than
`BalancePre`, whose list of regions leaves out the eight stack arguments and the round constants: `BalanceEntry` places
both off the stack, apart from the result and the `ProverState`, and none of them the runtime's.

Open premise. Writer: the call of `prove_balance`, whose contract must then say it.
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.Balance

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus.X64

/-- The regions the entry names: the 64 bytes of the stack arguments, the result, the `ProverState`'s. -/
def preRs (m0 : MachineData) (a : BalanceArgs) : List (BitVec 64 × Nat) :=
  (off (rspOf m0) 8, 64) :: (reg m0 .rdi, 120) :: a.ps.regions (BitVec.ofNat 64 (stackArg m0 8))

/-- **The entry of `prove_balance` as its cuts use it**, with `S` bytes of stack, the runtime at `σ`: the direction flag
clear and RSP `8` modulo `16`; the runtime's precondition; the result and the stack arguments data memory; the
`ProverState` at the eighth stack word and the round constants in place (`PsPre`); all these regions pairwise apart, off
the stack, none of the runtime's and apart from the GOT slots. -/
structure BalanceEntry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : BalanceArgs) (m : MachineData) :
    Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  rt : RtPre rt S σ m
  result : Mapped m.dmem (reg m .rdi) 120
  top : (rspOf m).toNat + 72 ≤ 2 ^ 64
  args : Mapped m.dmem (off (rspOf m) 8) 64
  ps : PsPre σ (BitVec.ofNat 64 (stackArg m 8)) a.ps m.dmem
  regions : Regions σ m S (preRs m a ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)])

end ProverAsm.Contract.Bus.Balance

end
