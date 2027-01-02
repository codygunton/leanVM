import ProverX64V3Clmul.Runtime.Witness.Joint.PreC2C3
import ProverX64V3Clmul.Runtime.Witness.Joint.RandomState
import ProverX64V3Clmul.Runtime.ZeroedSiteEntry
import ProverAsm.Commit.X64.Keep.CalleesNamed
import ProverX64V3Clmul.Field.Inv
import ProverAsm.Contract.Prove.ProveToOod
import ProverAsm.Runtime.LibcWitness.Threads.Spec
import ProverAsm.Runtime.X64.Spawn.WorkerStack
import ProverAsm.Witness.StopLibFacts
import ProverAsm.Witness.StopPoolLibrary
import ProverAsm.Heavy

/-!
# C12.04, C12.05 and C12.18: the premises on the host, the library and the stack hold together

For each target, one host on which its premises hold at once:

- `zeroedWrapperRequestAt_outer`: the placed code, `standard`'s contract, and a state with the frame that the first six ways to a call ask for;
- `rustMinStackAbsent_outer`: std's wrapper of `getenv`, and a `getenv` that finds no variable;
- `claimedStackBudgetAt_example`: all premises, with a thread's stack of `2 MiB`;
- `spawnBranchSource_outer`: the code of the loop, and the library, where each start of a thread is refused.

**What is not shown**: a run of the WHIR function from its entry to directive `4636`, a state inside a turn of the loop that makes the threads, and anything of a real C library.
-/

namespace ProverX64V3Clmul.Runtime.Witness.C12

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.Spawn
open ProverAsm.Contract.Prove.EntryImage (ProveLibraryDf ProveLibraryDf)

attribute [local instance high] instLabelsOfHost

section Stand
open ProverAsm.Witness ProverAsm.Witness.Place.Stand ProverAsm.Witness.Place.All ProverX64V3Clmul.Runtime.Witness.Joint

attribute [local instance] hostS

/-- A state with `0xff8` bytes of data memory from its RSP. -/
def mF : MachineData where
  regs := { rsp := 0x40000008 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- **C12.04: the premises of the six ways that start inside a function hold together.** The state `mF` has the frame of each of them, its direction flag is clear, and the PC of a start is any place of the code, as no premise ties it to the state. The host also has
`standard`'s contract with a failed allocation as its only stop, which the seventh way asks for. -/
theorem zeroedWrapperRequestAt_outer : ∃ kw kr, Placed ProverX64V3Clmul.KeccakGkr.WitnessProve.code kw ∧
    Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code kr ∧
    (∀ σ dim, SpecOrAllocIf True (Kraken.label! ProverAsm.Statement.Commit.X64.standardLabel)
      (ProverAsm.Statement.Commit.X64.StandardPre (wrt 64) (6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) σ dim)
      (ProverAsm.Statement.Commit.X64.StandardPost (wrt 64) (6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) σ dim)) ∧
    ∀ n ≤ 1920, ProverX64V3Clmul.Runtime.ZeroedSite.Frame mF n := by
  obtain ⟨kw, hw⟩ := placedS (f := Place.KeccakGkr5.fWitnessProve) (Place.Lists.in_KeccakGkr5 (by simp [Place.KeccakGkr5.fns])) (by decide +kernel)
  obtain ⟨kr, hr⟩ := placed_whir
  obtain ⟨ks, hs⟩ := placedS_Ntt_AdditiveNttF64Standard
  obtain ⟨ki, hi⟩ := placedS_Field_F64Inv
  obtain ⟨kg, hg⟩ := placedS_Field_Gf264Frobenius
  obtain ⟨⟨-, -, hmc, -, hms, -, hmal, -⟩, -⟩ :=
    stand_contracts (B := 64) (S := max 64 ProverX64V3Clmul.Field.Inv.invStack) (Nat.le_max_left _ _) 0
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩, -⟩ :=
    stand_contracts (B := 64) (S := 6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) (by omega) 0
  refine ⟨kw, kr, hw, hr, ProverAsm.Commit.X64.Keep.standard_alloc hs (Nat.le_refl _) (Nat.le_max_right _ _) hmal hmc hms
    (ProverX64V3Clmul.Field.Inv.inv_spec hi hg) hfree _, fun n hn ↦ ?_⟩
  have hR : (rspOf mF).toNat = 0x40000008 := by decide
  have hlo : (rspOf mF - BitVec.ofNat 64 8) = BitVec.ofNat 64 0x40000000 := by decide
  refine ⟨by omega, by omega, ?_⟩
  rw [hlo]
  exact ColdFill.dX_mapped (by omega)

/-- **C12.05: all premises of `claimedStackBudgetAt` hold together**, on the host of the joint examples: `Sw` is the least that `ProveLibraryDf` takes for a library of `64` bytes, and a thread's stack has std's default size, `2 MiB`, with a guard page, `8192` bytes of
thread-local storage, `4096` for the descriptor, `64` for the alignment, and a trampoline of `4096` bytes. These five numbers are examples, not measurements. -/
theorem claimedStackBudgetAt_example : ProveLibraryDf (wrt 64) 0x20000 51952 0 EntryProve.tbP WarmProve.cellW (PlaceCells.startOf cellsAt scratchDtpoffLabel) ∧
    51952 + 80 + 384 + 4096 + 8 + 4096 + 8192 + 4096 + 64 ≤ 2097152 :=
  ⟨⟨stand_contracts (Nat.le_refl _) _, .of_contracts dfKeptS (stand_contracts (Nat.le_refl _) 51952), by decide, by decide, by decide, by decide⟩, by decide⟩

end Stand

section Stop
open ProverAsm.Witness ProverAsm.Witness.StopLib ProverAsm.Runtime.LibcWitness.Threads ProverAsm.Runtime.X64.PoolInit

attribute [local instance high] hostS

/-- **C12.05: the premises of `rustMinStackAbsent` on the host and the library hold together**, for each stack `S0` of the C library. -/
theorem rustMinStackAbsent_outer (B S0 : Nat) : ∃ kg, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code kg ∧
    ProverAsm.Runtime.X64.EnvLookup.Closure.GetenvUnsetSpec minStackKey (wrt B) S0 := by
  obtain ⟨kg, hg⟩ := placedS (f := Place.Runtime1.fGetenv0) (inRuntime1 _ (by simp [Place.Runtime1.fns]))
  obtain ⟨_, he⟩ := getenv_in
  exact ⟨kg, hg, getenv_unset he _⟩

/-- **C12.18: the premises of `spawnBranchSource` on the host and the library hold together.** The library makes no thread, and a new thread's start would be refused at once. -/
theorem spawnBranchSource_outer (off : Nat) : ∃ (k Sc S0 Sw lib : Nat), LoopPlaced k ∧ SpawnExternal (wrt 4096) Sc S0 off refAttrs noKeys Sw lib StartRefused ∧
    S0 + 400 ≤ Sc ∧ 416 ≤ Sc ∧ MallocSpec (wrt 4096) S0 ∧ ReallocSpec (wrt 4096) S0 ∧ MemcpySpec (wrt 4096) S0 ∧ CxaThreadAtexitSpec (wrt 4096) S0 ∧ CxaThreadAtexitLinked := by
  obtain ⟨Sc, S0, _, _, k, Sw, lib, h⟩ := poolLibrary (B := 4096) (by decide) (by decide)
  have h := h off
  exact ⟨k, Sc, S0, Sw, lib, h.loop, h.spawn, h.stack, h.stack', h.malloc, h.realloc, h.memcpy, h.cxa, hostFactsS.cxa⟩

end Stop

#guard_axioms zeroedWrapperRequestAt_outer
#guard_axioms claimedStackBudgetAt_example
#guard_axioms rustMinStackAbsent_outer
#guard_axioms spawnBranchSource_outer

end ProverX64V3Clmul.Runtime.Witness.C12
