module

public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.WalkIn
public import ProverX64V3Clmul.Runtime.FailStop

/-!
# `walk::<Mem>`'s contract from the states that `WalkIn` permits (x86-64)

`WalkMemSpecIn` is not `WalkMemSpec`: it takes `WalkIn`, and a run stops only at a failed allocation, or, where the
model's walk gives an error, at an allocation failure's entry. The precondition and the postcondition are the same.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (walk)
open ProverX64V3Clmul.Runtime (SpecOrFail)

@[expose] public section

/-- **The contract of `walk::<Mem>` without the hole**, from the states that `WalkIn` permits: what the loop's proof
gives at one runtime `rt`. -/
def WalkMemRetSpecIn [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan prog x es stop bl tb, WalkIn stop x →
    SpecOrFail (Kraken.label! ExecuteMem.entryLabel) (WalkMemPre K rt S σ plan prog x es stop bl tb)
      (fun _ ↦ ∃ e, walk plan stop x.2.2 x.1 x.2.1 = .error e) (WalkMemRet K rt S σ plan prog x es stop bl)

/-- **The contract of `walk::<Mem>`**, from each state and to each stop that `WalkIn` permits. -/
def WalkMemSpecIn [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan prog x es stop bl tb, WalkIn stop x →
    SpecOrFail (Kraken.label! ExecuteMem.entryLabel) (WalkMemPre K rt S σ plan prog x es stop bl tb)
      (fun _ ↦ ∃ e, walk plan stop x.2.2 x.1 x.2.1 = .error e) (WalkMemPost K rt S σ plan prog x es stop bl)

end

end ProverX64V3Clmul.Execute.WalkMem
