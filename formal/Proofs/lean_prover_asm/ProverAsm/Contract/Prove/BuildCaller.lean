module

public import ProverAsm.Model.End.Repr
import ProverAsm.Heavy

/-!
# Where the caller of `prove_execution` puts the program

`BuildCaller`: the clauses on the program's bytes that `prove_execution`'s precondition does not have. `cpu::prove`'s walk gives them (`PublishStart.entry`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock)

@[expose] public section

/-- **Where the caller puts the program**, for the entry `m` of `prove_execution`: its 216 bytes are off the GOT slots,
the run, the lanes' `Vec` and the heap blocks; its blocks are off the run's bytes and the `Vec`'s, and are none of the
run's blocks. -/
structure BuildCaller [Kraken.Labels] (bl rbl : List HeapBlock) (m : MachineData) : Prop where
  got : GotApart (reg m .rsi) 216
  exec : Apart (reg m .rsi) 216 (reg m .rdx) 296
  lanes : Apart (reg m .rsi) 216 (reg m .rcx) 24
  blocks : ∀ b ∈ bl ++ rbl, ∀ q, InRange b.1 b.2 q → ¬ InRange (reg m .rsi) 216 q
  code : ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → ¬ InRange (reg m .rdx) 296 q ∧ ¬ InRange (reg m .rcx) 24 q
  new : ∀ b ∈ bl, b ∉ rbl

end

end ProverAsm.Contract.Prove.EntryImage
