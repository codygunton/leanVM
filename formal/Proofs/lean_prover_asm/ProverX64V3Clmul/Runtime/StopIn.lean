module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Runtime.GrowthAlloc
import ProverAsm.Heavy

/-!
# A run's stops as a parameter (x86-64)

A proof that stops only where a callee stops, or where an allocation fails, holds for each set of stops `Stp` with the failed allocations
(`AllocEnds`). `ReserveStopFew`, `ReserveStopFor`, `GrowOneStopFor`: the contracts of `Vec`'s growth with the stops `Stp`, for a list that has no room and whose
new size is in bounds. The bounds exclude a capacity overflow, so the contracts hold at `AllocAbort` (`Runtime.StopAbort`), as at `AtStop` and at
`AtAllocFailure` (`stop`, `stopFew`), where the bounds are not used.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.RawVec

@[expose] public section

/-- **A failed allocation is among the stops `Stp`.** -/
class AllocEnds [Kraken.Labels] (Stp : MachineState → Prop) : Prop where
  alloc : ∀ {st : MachineState}, AllocAbort st → Stp st

instance [Kraken.Labels] : AllocEnds AllocAbort := ⟨id⟩

instance [Kraken.Labels] : AllocEnds AtAllocFailure := ⟨(·.1)⟩

instance [Kraken.Labels] : AllocEnds AtStop := ⟨fun h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1⟩

/-- **`do_reserve_and_handle`'s copy `sym`**, for a list with no room for what comes, the elements in all being `few`: it returns with its postcondition, or
stops in `Stp`. -/
def ReserveStopFew [Host] (Stp : MachineState → Prop) (few : Nat → Prop) (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h m, ReservePreFor size align true rt S σ h m → h.cap.toNat ≤ (reg m .rsi).toNat + (reg m .rdx).toNat →
    few ((reg m .rsi).toNat + (reg m .rdx).toNat) → Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ReservePostFor size align rt S σ h m st.data) ∨ Stp st) ⟨m, Kraken.label! sym⟩

/-- **`ReserveStopFew`** for less than `2 ^ 52` elements. -/
def ReserveStopFor [Host] (Stp : MachineState → Prop) (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ReserveStopFew Stp (· < 2 ^ 52) sym size align rt S

/-- **`grow_one`'s copy `sym`**, for a list that `GrowFits`: it returns with its postcondition, or stops in `Stp`. -/
def GrowOneStopFor [Host] (Stp : MachineState → Prop) (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h m, GrowOnePreFor size rt S σ h m → GrowFits size h → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ GrowOnePostFor size align rt S σ h m st.data) ∨ Stp st) ⟨m, Kraken.label! sym⟩

end

public section

variable [Host] {few : Nat → Prop} {sym : Label} {size align S : Nat} {rt : Runtime}

theorem _root_.ProverAsm.Statement.RawVec.ReserveSpecFor.stopFew (h : ReserveSpecFor sym size align true rt S) :
    ReserveStopFew AtStop few sym size align rt S := fun σ v m hm _ _ ↦ h σ v m hm

theorem _root_.ProverAsm.Statement.RawVec.ReserveSpecFor.stop (h : ReserveSpecFor sym size align true rt S) :
    ReserveStopFor AtStop sym size align rt S := h.stopFew

theorem _root_.ProverAsm.Statement.RawVec.GrowOneSpecFor.stop (h : GrowOneSpecFor sym size align rt S) :
    GrowOneStopFor AtStop sym size align rt S := fun σ v m hm _ ↦ h σ v m hm

theorem ReserveAllocFor.stopFew (h : ReserveAllocFor sym size align rt S) : ReserveStopFew AtAllocFailure few sym size align rt S :=
  fun σ v m hm _ _ ↦ h σ v m hm

theorem ReserveAllocFor.stop (h : ReserveAllocFor sym size align rt S) : ReserveStopFor AtAllocFailure sym size align rt S := h.stopFew

theorem _root_.ProverAsm.Runtime.X64.GrowOneAlloc.GrowOneAllocFor.stop (h : ProverAsm.Runtime.X64.GrowOneAlloc.GrowOneAllocFor sym size align rt S) :
    GrowOneStopFor AtAllocFailure sym size align rt S := fun σ v m hm _ ↦ h σ v m hm

theorem GrowOneAbortFor.stop (h : GrowOneAbortFor sym size align rt S) : GrowOneStopFor AllocAbort sym size align rt S :=
  fun σ v m hm hf ↦ h σ v m ⟨hm, hf⟩

end

end ProverX64V3Clmul.Runtime
