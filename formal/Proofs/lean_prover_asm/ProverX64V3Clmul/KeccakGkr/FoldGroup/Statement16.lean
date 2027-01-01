module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head16Mem
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Tail

/-!
# `fold_group::<16>` meets its contract (x86-64)

`foldGroupStatement16`: `FoldGroupStatement 16`, the head (`head16`, entry to the cut) and the tail
(`tailSpec`, cut to the return) composed by `foldGroupSpec_of`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **`fold_group::<16>`'s contract under any step relation that takes confined steps.** -/
theorem foldGroupSpecR16 [Host] {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {k S S' : Nat}
    (hp : PlacedN 16 k) (hS : frame 16 + S' ≤ S) (hset : MemsetR tr Rd Wr S') : FoldGroupSpecR tr Rd Wr 16 S :=
  foldGroupSpecR_of (H16.head16 hp hS hset) (tailSpec (by decide) hp)

/-- **`fold_group::<16>`'s contract.** -/
theorem foldGroupStatement16 [Host] {rt : Runtime} (k S S' : Nat) : FoldGroupStatement rt 16 k S S' :=
  fun _ hp hS hset ↦ foldGroupSpec_of (foldGroupSpecR16 hp hS (.of_spec hset fun _ h ↦ h))

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupSpecR16
#guard_axioms ProverX64V3Clmul.KeccakGkr.FoldGroup.foldGroupStatement16

end ProverX64V3Clmul.KeccakGkr.FoldGroup
