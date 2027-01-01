module

public import ProverAsm.Witness.ColdLibFacts
public import ProverX64V3Clmul.Runtime.Witness.Joint.FillPool
public import ProverX64V3Clmul.Shim.PoolEntry.FrozenAtProver
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Witness.ColdLibHolds
import ProverAsm.Heavy

/-!
# The premises of the new P.05 on one host (x86-64)

The host is `ColdLib.host2`: all pinned functions of the package, `drain` and the two setups of the pool among them, and a model of the C library that makes no thread.

- **`library_together`**: the premises of `code_at_prover` and `premises_at_prover` hold together. So each premise of `Frozen.P05.P05Fixed` that speaks of no state holds on this host: the code, `RuntimeContracts`, the bounds on the
  stacks, and the contracts of `__rust_alloc`, of `reserve`, of `block_lanes_into`, of `n_committed_columns` and of the memory functions.
- **`fill_together`**: **all premises of the clause on the fills hold together** on this host, at one state: the call of `SET`'s fill with one thread.
- **`fill_returns`**: so the clause says something there: from this state the fill returns, or it is at a stop.

On the same host: `build_together` (`BuildPool.lean`), the clause on the build with one thread; `fill_two` (`FillTwo.lean`), the clause on the fills with a pool of two threads.

**Not shown**: a state for the clause on a build with no pool; the build with two threads or more; `SetupConditions`.
-/

namespace ProverAsm.Witness.ColdFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open Frozen.P05

@[expose] public section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- `SCRATCH`'s offset on the host. -/
abbrev offJ : Nat := startOf cellsAt scratchDtpoffLabel

/-- `WORKER_ID` of the dispatcher on the host. -/
abbrev cellJ : BitVec 64 := tbP + addrOf workerIdDtpoffLabel

/-- The state at the call of `SET`'s fill on the host. -/
def fillJ : MachineState := ⟨mO slotOf (startOf cellsAt), Kraken.label! ProverAsm.Statement.Build.X64.setVtable.fill⟩

end

public section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The code, the runtime's contracts, the flag and the stacks hold together**, with `B` bytes for the library and `Sw` for a worker. -/
theorem library_together : ∃ B Sw, B ≤ 0x10000 ∧ B + 51888 ≤ Sw ∧ ListPlaced ∧ (∃ k, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) ∧ ProverX64V3Clmul.DispKit.LibDf (wrt B) B tbP offJ ∧ ScratchDtpoff offJ ∧
    RuntimeContracts (wrt B) B Sw tbP cellJ offJ := by
  obtain ⟨k, Sc, B, Sw, -, h1, h2, -, h4, -⟩ := cold_holds (Sl := 0) (lib := 0) (by decide) offJ
  exact ⟨B, Sw, by omega, h2, list2, execution2, .of_contracts dfKept2 h4, (hostFacts2.cell _ proveImageAll_statics.scratch).1.symm, h4⟩

/-- **All premises of the clause on the fills hold together.** -/
theorem fill_together : ∃ B Sw, FillMet (wrt B) Sw (B + 124480) cellJ tbP offJ 2 fillJ := by
  obtain ⟨B, Sw, h1, h2, hl, -, hdk, -, hrc⟩ := library_together
  have e2 : drainFrame = 128 := rfl
  have hb : (wrt B).budget = B := rfl
  obtain ⟨hE, hP⟩ := fill_entry_placed (B := B) (S := B + 124480) hostFacts2 (by omega)
  refine ⟨B, Sw, fun c hc ↦ code_at_prover hl c ?_, ⟨B, B + 51888, hrc, by omega, h2, by omega, by omega, by omega, by omega⟩, (loneLib_of_contracts hrc.1 hdk.bcmp).mem,
    ProverAsm.Statement.Build.X64.setVtable, List.mem_of_getElem? (i := 2) rfl, rfl, σC, 1, 0, 0, _, argsC, rfl, rfl, hE, hP⟩
  simp only [List.mem_append] at hc ⊢
  rcases hc with (hc | hc) | hc
  · exact .inl (.inl (.inl (.inl hc)))
  · exact .inl (.inl (.inr hc))
  · exact .inl (.inr hc)

/-- **The clause on the fills applies there**: the fill returns with a pool placed and `IN_TASK` clear, or it is at a stop. -/
theorem fill_returns : Eventually (step1 Host.exe) (fun e ↦ (e.pc = retOf fillJ.data ∧ rspOf e.data = rspOf fillJ.data + 8#64 ∧
    WordAt e.data.dmem (tbP + addrOf inTaskDtpoffLabel) 1 0 ∧ ∃ σ T p wp sc, Wave0.Runtime.PoolPlacement σ T p wp cellJ sc e.data.dmem) ∨ AtStop e) fillJ := by
  obtain ⟨_, _, h⟩ := fill_together
  exact h.run fun _ _ ↦ p05_tableFillReturn_fixed

end

#guard_axioms library_together
#guard_axioms fill_together
#guard_axioms fill_returns

end ProverAsm.Witness.ColdFill
