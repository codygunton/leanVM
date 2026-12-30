module

public import ProverAsm.Runtime.X64.Reserve
public import ProverX64V3Clmul.Execute.GrowOneAlloc
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.GrowOneCopies

/-!
# `Vec`'s growth stops only at an allocation failure's entry (x86-64)

`do_reserve_and_handle` and `grow_one` have one stop, `raw_vec::handle_error`, which is one of the entries of an
allocation failure (`AtAllocFailure`). `ReserveAllocFor`: `ReserveSpecFor` with that stop, `reserve_core_allocFor` from the
allocator's contracts; `event_alloc`: `RawVec<segments::Event>::grow_one`. A capacity overflow stops there too (RDI `0`);
`ReserveAlloc` and `GrowOneAbortFor` exclude it, for lists with a bound.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.Reserve ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Runtime.X64.GrowOneAlloc (GrowOneAllocFor grow_one_alloc)
open ProverAsm.Runtime.X64.GrowOneCopies
open ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Shim (SpecOrAlloc)

/-- **`do_reserve_and_handle`'s copy `sym` stops only at an allocation failure's entry**, for elements of `size` bytes
aligned to `align`. -/
@[expose] public def ReserveAllocFor [Host] (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAlloc (Kraken.label! sym) (ReservePreFor size align true rt S σ h) (ReservePostFor size align rt S σ h)

public section

variable [Host] {k kf : Nat} {rt : Runtime} {S Sr : Nat}

/-- **`lean_vm_core`'s `do_reserve_and_handle`**, from `malloc` and `realloc`: `finish_grow` takes 80 bytes of stack and it
takes 48 more. -/
theorem reserve_core_allocFor (hp : NativeRustcX64.Placed ReserveCore.code k)
    (hpf : NativeRustcX64.Placed FinishGrowCore.code kf) {size align : Nat} (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) (hsize : 0 < size) (hdvd : align ∣ 8) (h0 : 0 < align) :
    ReserveAllocFor coreReserveSym size align rt S := fun σ h m hm ↦
  (reserve_he_relabel id (by rwa [map_relabel_id])
    (fgSpecQ_of_fgSpec (fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) hdvd) rfl (by omega) hsize h0 σ h m hm).mono
      fun _ h ↦ h.imp_right fun h ↦ ⟨_, by simp [ProverAsm.Statement.allocFailureEntries, handleErrorSym], h.1⟩

/-- **`RawVec<segments::Event>`'s `grow_one`**, from `malloc` and `realloc`. -/
theorem event_alloc (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code k)
    (hpf : NativeRustcX64.Placed FinishGrowCore.code kf) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hS : Sr + 128 ≤ S) : GrowOneAllocFor eventGrowOneSym 32 8 rt S :=
  grow_one_alloc hp rfl (eventWE.trans (rfl : _ = some [ProverAsm.Runtime.X64.GrowOne.callLeaf fgSym 8 (some 32) 16])) (eventWP.trans rfl)
    (fg_spec hpf hmal hre (Nat.le_refl _)) (show Sr + 80 + 48 ≤ S by omega)
    (by decide) (by decide) (by decide) (by decide)

end

end ProverX64V3Clmul.Runtime

#guard_axioms ProverX64V3Clmul.Runtime.reserve_core_allocFor
#guard_axioms ProverX64V3Clmul.Runtime.event_alloc
