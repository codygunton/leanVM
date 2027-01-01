module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head8Mem
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Tail

/-!
# `fold_group::<8>` meets its contract (x86-64)

`foldGroupStatement8`: `FoldGroupStatement 8`, the head (`head8`, entry to the cut) and the tail
(`tailSpec`, cut to the return) composed by `foldGroupSpec_of`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`fold_group::<8>`'s contract under any step relation that takes confined steps.** -/
theorem foldGroupSpecR8 [Host] {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {k S S' : Nat}
    (hp : PlacedN 8 k) (hS : frame 8 + S' ≤ S) (hset : MemsetR tr Rd Wr S') : FoldGroupSpecR tr Rd Wr 8 S :=
  foldGroupSpecR_of (head8 hp hS hset) (tailSpec (by decide) hp)

/-- **`fold_group::<8>`'s contract.** -/
theorem foldGroupStatement8 [Host] {rt : Runtime} (k S S' : Nat) : FoldGroupStatement rt 8 k S S' :=
  fun _ hp hS hset ↦ foldGroupSpec_of (foldGroupSpecR8 hp hS (.of_spec hset fun _ h ↦ h))

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupSpecR8
#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupStatement8

end ProverX64V3Clmul.KeccakGkr.FoldGroup
