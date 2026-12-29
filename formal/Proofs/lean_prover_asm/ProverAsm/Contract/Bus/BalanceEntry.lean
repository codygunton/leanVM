module

public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Contract.Bus.JumpTable

/-!
# `leaf::prove_balance`: what its cut proofs take from the entry

`BalanceEntry` is the part of the entry state that the cuts' frame and the transcript's calls use. It asks more than
`BalancePre`, whose list of regions leaves out the eight stack arguments and the round constants: `BalanceEntry` places
both off the stack, apart from the result and the `ProverState`, and none of them the runtime's.

`BalanceInputs` is what the code up to the samples takes besides, and `BalancePool` the pool: the cuts up to 776 change
none of its bytes, so they do not mention it.

Open premises. Writer: the call of `prove_balance`, whose contract must then say them.
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.Balance

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus.X64
open LeanVM.Protocol.Verifier (busBits)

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

/-- **What the code before the samples (0 to 437) also takes from the entry**, with nothing of the pool: the inputs in
memory, in the bytes `inputs` that nothing else holds; the layout's sizes in bounds (`LayoutBounded`), its table blocks
the verifier's (`LayoutBuilt`); the constants in place, off the stack, none of the runtime's and apart from the regions
(`RegionsRo`); `push_terms`' jump table in place and as the constants off the stack, none of the runtime's and apart
from the regions; `stack_offsets`' pools at multiples of 8; the six spans do not wrap.

Open premise. Writer: the call of `prove_balance`. The new `BalancePre` (held) has each clause but `spansWrap`, which
it gets with the port of the code that reads the spans. -/
structure BalanceInputs [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : BalanceArgs) (m : MachineData) :
    Prop extends BalanceEntry rt S σ a m where
  inputsAt : a.InputsAt m m.dmem
  stable : ∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.InputsAt m d
  bounded : LayoutBounded a.L
  len : a.L.bytecode.length = 2 ^ a.L.logBytecode * 2 ^ busBits
  columns : 5 ≤ a.cols.length
  built : LayoutBuilt a.L a.cols.length
  tables : ProverAsm.Statement.TablesAt m S ProverAsm.Statement.Bus.balanceRodata
  regionsRo : RegionsRo σ m S (preRs m a ++ balanceBlocks m a)
    (ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.balanceRodata)
  jumpTable : ProverX64V3Clmul.Shim.RelJtAt m.dmem pushTermsJT pushTermsArms
  jumpRo : RegionsRo σ m S (preRs m a ++ balanceBlocks m a) [jumpTableRegion pushTermsJT pushTermsArms]
  pools : ∀ t ∈ balancePools, (addrOf t.1).toNat % 8 = 0
  spansWrap : NoWrap (BitVec.ofNat 64 (stackArg m 7)) 96
  apart : ∀ p, a.inputs p → ¬InRegions (preRs m a) p ∧ ¬σ.own p ∧ ¬scratchRet m S p ∧ (m.dmem.get? p).isSome

/-- **The pool at `prove_balance`'s entry**: ready with the workers' scratches `sc`, and its memory and the statics a
dispatch reads apart from the result, the `ProverState`'s regions and the stack arguments (`SharedApart`); no byte of a
scratch on the stack.

Open premise. Writer: the call of `prove_balance`. The new `BalancePre` (held) has each clause. -/
structure BalancePool [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BalanceArgs) (m : MachineData) : Prop where
  ready : PoolReady σ T pool wp cell sc m.dmem
  shared : SharedApart σ S pool wp T cell sc (preRs m a) m
  scratch : ScratchPre T sc (preRs m a)
  offStack : ∀ p, InRegions (sc.regions T) p → ¬scratchRet m S p

end ProverAsm.Contract.Bus.Balance

end
