module

public import ProverX64V3Clmul.Runtime.GrowthAlloc
import ProverAsm.Heavy

/-!
# A run's stops as a parameter (x86-64)

A proof that stops only where a callee stops, or where an allocation fails, holds for each set of stops `Stp` with the entries of an
allocation failure (`AllocEnds`). `ReserveStopFor`, `GrowOneStopFor`: the contracts of `Vec`'s growth with the stops `Stp`. At `AtStop`
they are `ReserveSpecFor` and `GrowOneSpecFor`, at `AtAllocFailure` `ReserveAllocFor` and `GrowOneAllocFor`.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.RawVec

@[expose] public section

/-- **The entries of an allocation failure are among the stops `Stp`.** -/
class AllocEnds [Kraken.Labels] (Stp : MachineState → Prop) : Prop where
  alloc : ∀ {st : MachineState}, AtAllocFailure st → Stp st

instance [Kraken.Labels] : AllocEnds AtAllocFailure := ⟨id⟩

instance [Kraken.Labels] : AllocEnds AtStop := ⟨ProverX64V3Clmul.Shim.atStop_of_atAllocFailure⟩

/-- **`do_reserve_and_handle`'s copy `sym`** returns with its postcondition, or stops in `Stp`. -/
def ReserveStopFor [Host] (Stp : MachineState → Prop) (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h m, ReservePreFor size align true rt S σ h m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ReservePostFor size align rt S σ h m st.data) ∨ Stp st) ⟨m, Kraken.label! sym⟩

/-- **`grow_one`'s copy `sym`** returns with its postcondition, or stops in `Stp`. -/
def GrowOneStopFor [Host] (Stp : MachineState → Prop) (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h m, GrowOnePreFor size rt S σ h m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ GrowOnePostFor size align rt S σ h m st.data) ∨ Stp st) ⟨m, Kraken.label! sym⟩

end

end ProverX64V3Clmul.Runtime
