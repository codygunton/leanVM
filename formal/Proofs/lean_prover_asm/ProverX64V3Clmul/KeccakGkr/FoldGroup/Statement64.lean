module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head64Mem
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Tail

/-!
# `fold_group::<64>` meets its contract (x86-64)

`foldGroupStatement64`: `FoldGroupStatement 64`, the head (`head64`, entry to the cut) and the tail
(`tailSpec`, cut to the return) composed by `foldGroupSpec_of`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`fold_group::<64>`'s contract under any step relation that takes confined steps.** -/
theorem foldGroupSpecR64 [Host] {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {k S S' : Nat}
    (hp : PlacedN 64 k) (hS : frame 64 + S' ≤ S) (hset : MemsetR tr Rd Wr S') : FoldGroupSpecR tr Rd Wr 64 S :=
  foldGroupSpecR_of (head64 hp hS hset) (tailSpec (by decide) hp)

/-- **`fold_group::<64>`'s contract.** -/
theorem foldGroupStatement64 [Host] {rt : Runtime} (k S S' : Nat) : FoldGroupStatement rt 64 k S S' :=
  fun _ hp hS hset ↦ foldGroupSpec_of (foldGroupSpecR64 hp hS (.of_spec hset fun _ h ↦ h))

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupSpecR64
#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupStatement64

end ProverX64V3Clmul.KeccakGkr.FoldGroup
