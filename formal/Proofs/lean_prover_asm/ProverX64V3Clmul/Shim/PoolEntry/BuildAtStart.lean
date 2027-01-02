module

public import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed
public import ProverX64V3Clmul.Execute.ExecOnce.BuildOutside
public import ProverX64V3Clmul.Execute.ExecOnce.ProveBuildFirst
import ProverAsm.Heavy

/-!
# P.05: the build from the prover's own start, with the first arrival at each cut (x86-64)

**`P05BuildAtStartFirst`**: P.05's clause on a build from the state of the prover's own call, with a pool or without one, for one execution. **`p05_buildAtStart_first`** proves it: it is `build_outside` in the row's words.
-/

namespace Frozen.P05

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.EntryImage (BuildRest MemSafe proveImageAll)
open ProverAsm.Contract.Prove.PlacedCode (RunCode ListPlaced)
open ProverX64V3Clmul.DispKit ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- **The build from the prover's own start** in one execution `r` that is at directive 118 of `prove_execution` at the place `i`, in a state `m` with the facts of the prover's own call (`Entry`, `ProgramPowersAt`, `BuildRest`) and the memory `M` that the process keeps (`ReadyState`, `MemSafe`).

**It covers each start**: a ready pool; no pool and two threads or more, where the first dispatch sets the pool up; and one thread, where no pool is made and the build runs each job itself.

`r` comes to 1856, from there to 2009, and from there to 2656, or to a stop of the build. Each place before, from the last cut on, at the next cut's address is inside a dispatch of the pool (`OutCuts`, `InDispatch`).

- At 1856 the window of the `KECCAK` state is allocated (`WindowAt`).
- At 2009 the lanes of the state are written.
- At 2656 (`RetainedCut`): the witness that the model's builder gives, with its columns in memory (`PacketAt`, `WitnessKept`), so the six fills have done their work; the tables of powers are built (`TablesBuilt`); the runtime and the pool, ready for the next dispatch; and what the process keeps.
- A stop (`BuildStopOf`) is a failed allocation, or, where there was no pool and two threads or more, one of the seven named ends of `POOL`'s setup, for a call of it that `r` itself makes (`PoolOwn`).

**Premises**: the placed code; the C library, whose answers are as its contracts say (`LibraryAnswers`); `drain`'s contract, and the setups' (in `RuntimeContracts` and `LibDf`); and that the setup of `POOL` and the stub of `__tls_get_addr` pass no cut (`PassesNoCut`). The last rests, beside placed code, on two things at the host with data at the cut:
the contract of a new thread's start (`WorkerStartSpec`), which is an open obligation, and the contracts of the library's functions that the setup calls: `pthread_create`, `pthread_attr_init`, `pthread_attr_setstacksize`, `pthread_attr_destroy`, `sysconf`, `dlsym`, `getenv` (`SetupPasses`, `passesNoCut_of_code`). -/
def P05BuildAtStartFirst [Host] (rt : Runtime) (Sw : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ k S, RunCode k → ListPlaced → RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off → LibDf rt rt.budget tb off → LibraryAnswers rt rt.budget tb → PassesNoCut k rt tb off →
    rt.budget + 124488 ≤ S → rt.budget + 51888 ≤ Sw →
  ∀ σ x pi κ (img : LeanVM.Semantics.MemoryImage κ) (steps : Array LeanVM.Prover.Step) hold a M (m : MachineData),
    Entry rt S σ tb off x pi img steps hold a m → ProgramPowersAt σ m.dmem → BuildRest S σ tb off a m → ProverAsm.Contract.Prove.EntryImage.ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) off M m.dmem → MemSafe proveImageAll σ M →
    ∀ r : Nat → MachineState, Trace r → (r 0).data.fsBase = Host.tp → ∀ i, r i = ⟨m, Host.addrOf (k + 118)⟩ →
      OutCuts r (Host.addrOf (k + 1856)) (Host.addrOf (k + 2009)) (Host.addrOf (k + 2656)) (InDispatch rt rt.budget Sw (tb + addrOf workerIdDtpoffLabel) off r) (BuildStopOf (OrOff (PoolOwn r rt tb off) r) rt k tb off m)
        (fun s ↦ ∃ σw, WindowAt rt S σ σw tb off a m s.data) (fun s e ↦ KsAt e.data.dmem (stateBase s.data) (keccakInputsOf a.blocks (shape a).n).toList) (fun s st ↦ RetainedCut rt S k σ M tb off x pi hold a m s.data st) i

end

public section

/-- **The clause holds.** -/
theorem p05_buildAtStart_first [Host] {rt : Runtime} {Sw : Nat} {tb : BitVec 64} {off : Nat} : P05BuildAtStartFirst rt Sw tb off := by
  intro k S K hl C hdf L P hS hSw σ x pi κ img steps hold a M m F hp R hR hM r hr hb i hi
  obtain ⟨_, hkd⟩ := drain_placed hl
  exact build_outside hr hb hi K hkd F L C hdf hS hSw P hp R hR hM

end

end Frozen.P05

#guard_axioms Frozen.P05.p05_buildAtStart_first
