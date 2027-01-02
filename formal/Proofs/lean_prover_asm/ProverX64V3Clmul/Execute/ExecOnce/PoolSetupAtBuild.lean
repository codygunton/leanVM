module

public import ProverX64V3Clmul.Execute.ExecOnce.PoolAtStart
public import ProverX64V3Clmul.Execute.ExecOnce.PoolBuildEnds
public import ProverX64V3Clmul.Runtime.OwnEnd
import ProverX64V3Clmul.Runtime.HoleCalls
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# The pool's setup inside the build, with its ends by name (x86-64)

At 118 `TOPOLOGY` is set, so the one setup in the build is `POOL`'s. It can run: no dispatch of two tasks or more has come before in the process, and there are two threads or more. The trusted contract gives it seven named ends (`PoolInitEnd`). Here the stop is in the set `Ep`, the same one as for the setups before 118 (`SetupsEnd`).

- **`poolInitIn_hole`**: the setup's contract with the ends `E` holds also for the library that keeps the caller's unmapped bytes unmapped, `holeRt`: the run is the same one, and `E` is about the machine's states only;
- `PoolSetupStartAt Ep`: the build's start at 118 on `r`, and from there the whole build to 2656 on `r`, or its first stop, with the setup's stop in `Ep`; **`PoolStartAt.setup`**: it holds where `PoolStartAt` does, by the premise `SetupsEnd`, asked only where the pool is not set up at 118.

With `SetupEndOn` for `Ep` the ends have names: a failed allocation, a refused thread, an assertion on a thread's attributes, the used up thread ids, an end of a new thread's start, or no memory for a destructor's record. With `PoolOwn`: a call of the setup that `r` makes.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (ReplayFacts)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (holeRt poolInitPre_unhole poolInitPost_hole)

@[expose] public section

/-- **The place `z` of `r` is the build's start at 118**, for the arguments of the caller of this record. `PoolBuildStart`: the pool's state there, and what each run from there does. **`PoolBuildEnds`: what `r` itself does**: the whole build to 2656, with the six fills and the pool, or its first stop. `Ep`: the ends of
the setup in the build. -/
def PoolSetupStartAt [Host] (Ep : MachineState → Prop) (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (ke : Nat) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (z : Nat)
    (σ : RtState) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (_ : BitVec 64 → Prop) : Prop :=
  ∃ (ex : Execution x.prog) (Rp : ReplayFacts x.prog x.input ex), x.execution = .ok ex ∧ PoolBuildStart b.rt (execStack b + 8) (b.rt.budget + 8) ke σ tb off x pi ex.memory Rp.steps hold a (r z).data (r z) ∧
    PoolBuildEnds Ep r b.rt (execStack b + 8) (b.rt.budget + 8) ke σ tb off a (r z).data z

end

public section

/-- **`POOL`'s setup with the ends `E`, with the hole owned.** -/
theorem poolInitIn_hole [Host] {E : MachineState → Prop} {rt : Runtime} {S off : Nat} {tb : BitVec 64} (h : PoolInitIn E rt S tb off) (d : DataMem) : PoolInitIn E (holeRt rt d) S tb off := fun σ T m hm ↦ by
  obtain ⟨σ0, rfl, h0, hn⟩ := poolInitPre_unhole hm
  exact (h σ0 T m h0).mono fun _ h ↦ h.imp_left fun ⟨hpc, hrsp, ⟨σ1, p, wp, h⟩, hdf⟩ ↦ ⟨hpc, hrsp, ⟨_, p, wp, poolInitPost_hole hn h⟩, hdf⟩

/-- **The stop of the setup in the build is in `Ep`**, by the ends that are allowed the setups, where the pool is not set up at `z`. -/
theorem PoolStartAt.setup [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw So ke z : Nat} {Et Ep : MachineState → Prop} {σ : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop} (K : RunCode ke)
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hN : PoolUninit (r z).data.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) (h : PoolStartAt r b ke tb off x z σ pi hold a M) :
    PoolSetupStartAt Ep r b ke tb off x z σ pi hold a M := by
  obtain ⟨ex, Rp, m, hx, h1, -, hR, hM⟩ := h
  have F := h1.build.start
  obtain rfl : (r z).data = m := by rw [F.state]
  have b1 := B.build
  have hS : execStack b = b.S - 3968 := rfl
  have hB := ColdLibsDf.of_contracts (S := execStack b + 8) B.contracts B.df (by omega) B.worker
  exact ⟨ex, Rp, hx, h1, pool_build_ends hr hbase F.state (fun hu d ↦ poolInitIn_hole ((hN hu).pool (Nat.le_add_right _ 8) hB.pool hB.df) d) (fun _ h ↦ h.on) K F.entry hB F.powers F.rest hR hM⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.poolInitIn_hole
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.PoolStartAt.setup
