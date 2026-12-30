module

public import ProverAsm.Contract.Sort.Hole
public import ProverAsm.Contract.Layout.Build
public import Bridge.ProverAsm.Statement.RawVec

/-!
# The build's callees with their stops as a parameter (x86-64)

`split_stack`'s sort, `do_reserve_and_handle` on its pairs and `block_lanes_into`, each contract with a run that ends at
the return or at `Stp`. For `Stp` every stop entry (`AtStop`) they follow from the contracts of the statement; for the
stops of a failed allocation `Runtime.X64.ReservePairs`, the sort (which has no stop) and `block_lanes_into`'s proof
give them.

`do_reserve_and_handle` reports a capacity overflow by a panic, so its form has one premise more: the layout of the new
block is valid (`PairsFit`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Sort (ipnsortLabel SortPre SortPost TripleAt IpnsortHoleSpec)
open ProverAsm.Statement.RawVec (coreReserveSym ReservePreFor ReservePostFor ReserveSpecFor)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Sort (SpecS)

@[expose] public section

/-- `ipnsort<(usize, Placement)>`'s contract with the hole left alone, a run ending at its return or at `Stp`. -/
def SortS [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecS Stp (Kraken.label! ipnsortLabel) (SortPre rt S σ TripleAt 24 21 xs) (fun m m' =>
    SortPost rt S σ TripleAt 24 (List.Pairwise fun x y ↦ x.2.2 ≤ y.2.2) xs m m' ∧ HoleKept m m')

/-- **The layout of the pairs' new block is valid**: the largest capacity that the code can take, `24` bytes each, is at
most `2^63 - 8` bytes. -/
def PairsFit (h : VecHdr) (m : MachineData) : Prop :=
  24 * max ((reg m .rsi).toNat + (reg m .rdx).toNat) (max (2 * h.cap.toNat) 4) + 8 ≤ 2 ^ 63

/-- `do_reserve_and_handle`'s contract for the pairs, a run ending at its return or at `Stp`. -/
def ReserveS [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecS Stp (Kraken.label! coreReserveSym) (fun m => ReservePreFor 24 8 true rt S σ h m ∧ PairsFit h m)
    (ReservePostFor 24 8 rt S σ h)

/-- `block_lanes_into`'s contract, a run ending at its return or at `Stp`. -/
def BlockLanesS [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ depth, SpecS Stp (Kraken.label! blockLanesIntoLabel) (BlockLanesIntoPre rt S σ depth)
    (BlockLanesIntoPost rt S σ depth)

end

public section

variable [Host] {rt : Runtime} {S : Nat}

theorem SortS.of_spec (h : IpnsortHoleSpec rt S) : SortS AtStop rt S := h

theorem ReserveS.of_spec (h : ReserveSpecFor coreReserveSym 24 8 true rt S) : ReserveS AtStop rt S :=
  fun σ v m hm => h σ v m hm.1

theorem BlockLanesS.of_spec (h : BlockLanesIntoSpec rt S) : BlockLanesS AtStop rt S := h

end

end ProverAsm.Layout.X64.Build
