module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCallees
public import ProverAsm.Runtime.X64.GrowOneAllocCopies
import ProverAsm.Heavy

/-!
# `grow_one` for the names' `Vec`

`GrowOneFn`, the contract that `Plan::new`'s numbering takes of `RawVec<Vec<Drow>>::grow_one` (`PlanCallees`), from the code of that copy and of
`lean_vm_core`'s `finish_grow` (`GrowOneCopies.drowVec_alloc`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64

public section

theorem HeapSeen.growGot [Kraken.Labels] {m : MachineData} {S : Nat} (h : HeapSeen m S) : FinishGrow.GrowGot S m := fun l hl ↦
  h l (by revert l; decide) (by rintro rfl; revert hl; decide)

/-- **`grow_one` in a claim**, with 128 bytes of stack above the allocator's. -/
theorem growOneFn [Host] {k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) {rt : Runtime} {S : Nat} (hS : rt.budget + 128 ≤ S)
    {tb : BitVec 64} {stop : MachineState → Prop} (hstp : ∀ st, ProverAsm.Statement.AtAllocFailure st → stop st) :
    GrowOneFn rt S tb stop := fun h ↦
  (GrowOneCopies.drowVec_alloc hp hpf hS (fun _ hpc ↦ hstp _ ⟨_, by simp [ProverAsm.Statement.allocFailureEntries], hpc⟩) h).mono
    (fun _ _ _ _ P ↦ ⟨P.fn.df, P.fn.stack, P.fn.got.growGot, ⟨P.cap, P.ptr⟩, P.noWrap, fun q hq ↦ ⟨P.wr q hq, (P.fn.own q (.inr (P.wr q hq))).2⟩,
      by have := P.fits; omega, P.block, fun q ⟨b, hb, hq⟩ ↦ (P.fn.held.each b hb).2.2.2.2.2 q hq⟩)
    fun _ _ _ _ _ _ _ ⟨h1, h', h2, h3, _, h4, h5, h6, h7⟩ ↦ ⟨h1, h', h5, h3, h2.1, h2.2, h4, h6, h7⟩

end

#guard_axioms growOneFn

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
