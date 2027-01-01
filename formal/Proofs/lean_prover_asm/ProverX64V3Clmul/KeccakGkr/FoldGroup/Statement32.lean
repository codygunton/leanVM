module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head32Mem
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Tail

/-!
# `fold_group::<32>` meets its contract (x86-64)

`foldGroupStatement32`: `FoldGroupStatement 32`, the head (`head32`, entry to the cut) and the tail
(`tailSpec`, cut to the return) composed by `foldGroupSpec_of`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`fold_group::<32>`'s contract under any step relation that takes confined steps.** -/
theorem foldGroupSpecR32 [Host] {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {k S S' : Nat}
    (hp : PlacedN 32 k) (hS : frame 32 + S' ≤ S) (hset : MemsetR tr Rd Wr S') : FoldGroupSpecR tr Rd Wr 32 S :=
  foldGroupSpecR_of (H32.head32 hp hS hset) (tailSpec (by decide) hp)

/-- **`fold_group::<32>`'s contract.** -/
theorem foldGroupStatement32 [Host] {rt : Runtime} (k S S' : Nat) : FoldGroupStatement rt 32 k S S' :=
  fun _ hp hS hset ↦ foldGroupSpec_of (foldGroupSpecR32 hp hS (.of_spec hset fun _ h ↦ h))

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupSpecR32
#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupStatement32

end ProverX64V3Clmul.KeccakGkr.FoldGroup
