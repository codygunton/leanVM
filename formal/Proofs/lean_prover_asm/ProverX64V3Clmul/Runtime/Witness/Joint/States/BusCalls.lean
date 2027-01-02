module

public import ProverAsm.Contract.Bus.Rows.Kit
public import ProverAsm.Runtime.LibcWitness.HoleLib
public import ProverAsm.Witness.CallerCall
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Witness.ColdLibHolds
import ProverAsm.Witness.CallHost
import ProverAsm.Heavy

/-!
# The code and the library of the examples, on one host

On `ColdLib.host2` with the model library `holeLib`: the witness's runtime with 1312 bytes of stack, which owns the hole.

- `holeOff_lib`: no state of it has data in the hole;
- **`library_hole`**: all of `RuntimeContracts`, a worker having 68736 bytes of stack more than the library's budget, and the direction flag (`LibDf`);
- **`busCalls_two`**: `BusCalls`, the premise of the rows from the bus to the opening: with these contracts all the prover's functions are placed.

`library_unmapped` is the same for a library that owns any bytes `U` besides.

**What this is**: the host of the examples with two threads, where the one library is code. The second thread and a ready pool are in the states of the examples, not in this library's answers: its `pthread_create` refuses, which the
contracts allow, and `drain` is run by one thread. The contracts of one thread and the library of the threads' model are not joined here. The library is not glibc. Nothing may use where its code stands.
-/

namespace ProverAsm.Witness.States

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Contract.Bus.Rows (BusCalls)
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost
open ProverAsm.Witness.EntryProve (tbP)

public section

/-- The library's budget. -/
@[expose] def libBudget : Nat := 1312

/-- A worker's stack. -/
@[expose] def workerStack : Nat := 1312 + 68736

/-- **The model library**: its states own the hole, which is not mapped. -/
@[expose] def holeLib : Runtime := (wrt libBudget).unmapped InHole

theorem holeOff_lib : HoleOff holeLib := holeOff_unmapped fun _ h ↦ h

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The library's contracts**, for the library that owns the bytes `U` too. -/
theorem library_unmapped (U : BitVec 64 → Prop) (off : Nat) :
    RuntimeContracts ((wrt libBudget).unmapped U) libBudget workerStack tbP (tbP + addrOf workerIdDtpoffLabel) off ∧ ProverX64V3Clmul.DispKit.LibDf ((wrt libBudget).unmapped U) libBudget tbP off := by
  obtain ⟨k, hp⟩ := cold_placed
  have h := (cold_contracts_unmapped (fun _ h ↦ h) (by show True; trivial) U hp current2 topology_wrap2 pool_ne2 (Sl := 0) (lib := 0) (Sc := 416) (B := libBudget) (Sw := workerStack) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun rt hb ↦ by unfold ProverAsm.Runtime.Spawn.StackLeft ProverAsm.Runtime.Spawn.threadStack workerStack; unfold libBudget at hb; omega) off).2.1
  exact ⟨h, .of_contracts dfKept2 h⟩

/-- **The library's contracts.** -/
theorem library_hole (off : Nat) : RuntimeContracts holeLib holeLib.budget workerStack tbP (tbP + addrOf workerIdDtpoffLabel) off ∧ ProverX64V3Clmul.DispKit.LibDf holeLib holeLib.budget tbP off := library_unmapped _ off

/-- **The code that the bus and the later stages run, and the contracts of the library.** -/
theorem busCalls_two (off : Nat) : BusCalls holeLib holeLib.budget workerStack tbP (tbP + addrOf workerIdDtpoffLabel) off :=
  ⟨list2, more2, (library_hole off).1, (library_hole off).2, Nat.le_refl _⟩

end

#guard_axioms busCalls_two
#guard_axioms library_unmapped

end ProverAsm.Witness.States
