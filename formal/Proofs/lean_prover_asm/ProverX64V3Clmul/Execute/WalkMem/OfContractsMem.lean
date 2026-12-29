module

public import ProverX64V3Clmul.Execute.WalkMem.GrowAllocs
public import ProverAsm.Runtime.X64.GrowOneU32
public import ProverX64V3Clmul.Hints.Insert.GrowEnd
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ReadsGrow
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Note
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s calls on the `Mem` that allocate, from the runtime's contracts

`RawVec<u32>::grow_one` on the unwritten reads (`ReadsGrowOneSpec`) and
`Index::insert` on the g-power table's index (`MemNoteSpec`), from `malloc`'s and
`realloc`'s contracts at `rt` and the placed code. The runtime `rt` is any: the walk
applies them at `rt.holed H` (`ProverAsm/Runtime/Holed.lean`), whose allocator's contracts are
`MallocSpec.holed`, `CallocSpec.holed`, `ReallocSpec.holed` and `FreeSpec.holed`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- **`RawVec<u32>::grow_one` on the unwritten reads as a call on the `Mem`**, from the runtime's
contracts: 128 bytes of stack above `S0`. -/
theorem readsGrowOne_of_contracts {k kf : Nat} (hp : Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hS : S0 + 128 ≤ S) :
    ReadsGrowOneSpec rt S :=
  Swap.readsGrowOne_spec
    (ProverX64V3Clmul.Runtime.u32_abort hp (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (by omega))

/-- **`Index::insert` on the g-power table's index as a call on the `Mem`**, from the runtime's
contracts: 80 bytes of stack above `S0`, and 160 in all. -/
theorem memNote_of_contracts {k : Nat} (hp : Placed ProverX64V3Clmul.Execute.IndexInsert.code k)
    (hC : (seqCfg rt).OkW) (hb : rt.budget ≤ S0) (hS : S0 + 80 ≤ S) (hS' : 160 ≤ S) : MemNoteSpec rt S := by
  obtain ⟨T, rfl⟩ : ∃ T, S = T + Hints.insertFrame :=
    ⟨S - Hints.insertFrame, by unfold Hints.insertFrame; omega⟩
  have hT : S0 ≤ T ∧ 80 ≤ T := by unfold Hints.insertFrame at hS hS'; omega
  exact Swap.memNote_spec (Hints.Insert.insert_alloc_spec hC hp (hb.trans hT.1)) hT.2

end

#guard_axioms readsGrowOne_of_contracts
#guard_axioms memNote_of_contracts

end ProverX64V3Clmul.Execute.WalkMem
