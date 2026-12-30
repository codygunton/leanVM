module

public import ProverX64V3Clmul.Runtime.ReserveAlloc
public import ProverX64V3Clmul.Runtime.StopIn
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.GrowOneCopies

/-!
# `Vec`'s growth in bounds stops only at a failed allocation (x86-64)

`reserve_core_few`: `lean_vm_core`'s `do_reserve_and_handle` for less than `2 ^ 52` elements of at most `2 ^ 8` bytes. `event_abort`:
`RawVec<segments::Event>::grow_one` for a list that `GrowFits`. Both from the C library's `malloc` and `realloc`.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.Reserve ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Runtime.X64.GrowOneCopies
open ProverAsm.Statement.RawVec

public section

variable [Host] {k kf : Nat} {rt : Runtime} {S Sr : Nat}

/-- **`lean_vm_core`'s `do_reserve_and_handle`, in bounds.** -/
theorem reserve_core_few (hp : NativeRustcX64.Placed ReserveCore.code k) (hpf : NativeRustcX64.Placed FinishGrowCore.code kf) {size align : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) (hsize : 0 < size) (hs : size ≤ 2 ^ 8) (hdvd : align ∣ 8) (h0 : 0 < align) :
    ReserveStopFor AllocAbort coreReserveSym size align rt S := fun σ h m hm hc hl ↦
  (reserve_alloc_relabel id (by rwa [map_relabel_id]) (fgSpecQ_of_fgSpec (fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) hdvd) rfl (by omega) hsize h0
    σ h m hm (by omega) (by
      have h1 : newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat size ≤ 2 ^ 53 := by
        unfold newCap
        split <;> omega
      have h2 := Nat.mul_le_mul hs h1
      have h3 := Nat.le_of_dvd (by decide) hdvd
      omega)).mono fun _ h ↦ h.imp_right fun h ↦ .of_raw h.1 h.2

/-- **`RawVec<segments::Event>`'s `grow_one`, in bounds.** -/
theorem event_abort (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code k) (hpf : NativeRustcX64.Placed FinishGrowCore.code kf)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) : GrowOneAbortFor eventGrowOneSym 32 8 rt S :=
  grow_one_abort hp rfl (eventWE.trans (rfl : _ = some [ProverAsm.Runtime.X64.GrowOne.callLeaf fgSym 8 (some 32) 16])) (eventWP.trans rfl)
    (fg_spec hpf hmal hre (Nat.le_refl _)) (show Sr + 80 + 48 ≤ S by omega) (by decide) (by decide) (by decide) (by decide)

end

end ProverX64V3Clmul.Runtime

#guard_axioms ProverX64V3Clmul.Runtime.reserve_core_few
#guard_axioms ProverX64V3Clmul.Runtime.event_abort
