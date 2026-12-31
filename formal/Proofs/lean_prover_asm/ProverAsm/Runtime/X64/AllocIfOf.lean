module

public import ProverAsm.Runtime.X64.FailStop
public import ProverAsm.Runtime.X64.GrowOneSmall
import ProverAsm.Heavy

/-!
# The sites that stop only at a failed allocation, in the form `SpecOrAllocIf` (C12.18)

`rawVecNullFailureSource`, corrected, is the contract's form `SpecOrAllocIf c` (`AllocStop.lean`): the run returns, or it
is at a stop that is an allocation failure (`handle_alloc_error`, or `handle_error` with a layout's alignment in RDI),
unless the size bound `c` fails, which is the capacity overflow. A contract that stops only at a failed allocation
(`SpecOrFail`, `FailStop.lean`) has it for every `c`: the padding of the tables, `GPowInit`'s reserve, the driftsort
buffer, and `RawVec<u16>::grow_one` for a small capacity (`GrowOneSmallFail`).

A contract in plain `SpecOrStop` has it for no `c` by this lemma: its stops are any stop entries (a panic included), and
the proof of its function does not keep which.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

/-- **A contract that stops only at a failed allocation is `SpecOrAllocIf c`, for every `c`.** -/
theorem SpecOrFail.allocIf [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : SpecOrFail entry P Q) (c : Prop) : SpecOrAllocIf c entry P Q := fun m hm ↦
  (h m hm).mono fun _ h ↦ h.imp_right fun hf ↦ ⟨hf.atStop, fun _ ↦ hf.alloc⟩

end

#guard_axioms SpecOrFail.allocIf

end ProverAsm.Runtime

namespace ProverAsm.Runtime.X64.GrowOne

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

public section

/-- `grow_one` for a small capacity, stopping only at a failed allocation, as `SpecOrAllocIf`. -/
theorem GrowOneSmallFail.allocIf [Host] {sym : Label} {size align : Nat} {rt : Runtime} {S : Nat}
    (h : GrowOneSmallFail sym size align rt S) (c : Prop) :
    ∀ σ hd, hd.cap.toNat ≤ 2 ^ 15 → SpecOrAllocIf c (Kraken.label! sym)
      (GrowOnePreFor size rt S σ hd) (GrowOnePostFor size align rt S σ hd) :=
  fun σ hd hc ↦ (h σ hd hc).allocIf c

end

#guard_axioms GrowOneSmallFail.allocIf

end ProverAsm.Runtime.X64.GrowOne
