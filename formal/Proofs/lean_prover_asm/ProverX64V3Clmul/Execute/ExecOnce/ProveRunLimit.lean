module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
import ProverAsm.Heavy

/-!
# One call of Prove, where a stop is at a failed allocation's entry (x86-64)

`prove_run` with more said of a stop of the kind `RunStop.segment`:

- **`prove_run_limit`**: it is at the entry of a failed allocation, or `eventsFit x.adv` is false: some instruction's hints look at more than `2 ^ 30 - 8` cells. The premises are those of `prove_run`;
- **`prove_run_fit`**: with the premise `eventsFit x.adv = true` it is at the entry of a failed allocation (`AllocAbort`). The label of a capacity overflow (`handle_error` with RDI `0`) and that of `resume_unwind` are not in this set;
- **`prove_run_allocOnly`**: with that premise, each state that `RunStop` lists there is at the entry of a failed allocation, or it is inside a call of the setup of `TOPOLOGY` or `POOL`. So a stop inside `layout_of` is at
  such an entry too;
- **`prove_run_allocOnly_setups`**: the same with named ends of the two setups.

**`AllocAbort` speaks of addresses of labels.** That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.

`segment` is not tied to a call of `segments::run`. In `prove_run_limit` and `prove_run_fit` the other kinds of `RunStop` are as in `prove_run`: the setups end at the named ends of their contracts (`TopologyInitEnd`, any stop entry among them; `PoolInitEnd`), and a stop inside `layout_of` can be any stop entry.
Not said: that an input for which `eventsFit` is false overflows a list.

**`prove_run_fit` and the two `prove_run_allocOnly` theorems do not replace `prove_run`.** Where `RunOut` says that no stop is on the path, or that a stop is the first one, it means the stops of its mode. With `.alloc` these are the narrow ones,
so they do not exclude an earlier state at a capacity overflow's entry. `prove_run` excludes it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Layout.X64.Build.S4 (FillsTo)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs Steps SetupStopOf Can namedLeg firstLeg SetupsEnd setupsEnd_of)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open scoped List

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_run`, with the cause of a stop in `segments::run`**: a failed allocation, or some instruction's hints look at more cells than the limit.
Limit: the contract of `start` (`hstart`) is a premise. It excludes a refused request for random bytes. It is asked at the one call that Prove makes (`StartEnds`). -/
theorem prove_run_limit
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut (.limit x.adv) (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_ends (md := .limit x.adv) rfl StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (fun _ ↦ .wide) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **`prove_run` for an input within the limit** (`hfit`): a stop in `segments::run` is a failed allocation.
Limit: the contract of `start` (`hstart`) is a premise. It excludes a refused request for random bytes. It is asked at the one call that Prove makes (`StartEnds`). -/
theorem prove_run_fit
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .alloc (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_ends (md := .alloc) hfit StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (fun _ ↦ .wide) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **`prove_run` with the entries of a failed allocation as the only stops outside the two setups** (`hfit`). Each possible run from the call comes to a state with a listed path of steps to it, and `RunOut` holds of this path. In its case `stopped` the
stop is a state of this path, and it is at the entry of a failed allocation (`AllocAbort`), or at a named end inside a call of the setup of `TOPOLOGY`
or `POOL`. The second part says this of each state that `RunStop` lists here. `stopped` says that the stop is the first state of the path on this narrow list. It does not say that the path has no state
at another entry of `AtStop` before it, so the theorem stands beside `prove_run`. `AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.
`hstart` excludes a refused request for random bytes; coverage of a real process is not established. -/
theorem prove_run_allocOnly
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .alloc (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) ProverAsm.Contract.Prove.EntryImage.AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc (TopologyInitEnd AtStop) (PoolStops b tb off) ProverAsm.Contract.Prove.EntryImage.AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocAbort q ∨ SetupStopOf (TopologyInitEnd AtStop) (PoolStops b tb off) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf (PoolStops b tb off) (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_causes (md := .alloc) ProverAsm.Contract.Prove.EntryImage.hasAlloc_alloc hfit StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (fun _ ↦ .wide) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h, fun _ ↦ RunStop.allocOnly⟩

/-- **`prove_run_allocOnly` with named ends of the two setups**: a stop inside `TOPOLOGY`'s setup is itself in `Et`, one inside `POOL`'s in `Ep`. The contracts `hT` and `hP` are premises beside those of the library (`B`).
`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here.
`hstart` excludes a refused request for random bytes; coverage of a real process is not established. -/
theorem prove_run_allocOnly_setups {Et Ep : MachineState → Prop}
    -- The two setups with their ends named.
    (hT : ProverAsm.Runtime.Topo.TopologyInitDfIn Et b.rt b.rt.budget tb) (hP : ProverX64V3Clmul.DispKit.PoolInitIn Ep b.rt b.rt.budget tb off)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .alloc (fun st ↦ AtStop st ∨ Et st ∨ Ep st) Et Ep ProverAsm.Contract.Prove.EntryImage.AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc Et Ep ProverAsm.Contract.Prove.EntryImage.AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocAbort q ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf Ep (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_causes (md := .alloc) ProverAsm.Contract.Prove.EntryImage.hasAlloc_alloc hfit (W := fun st ↦ AtStop st ∨ Et st ∨ Ep st) (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) (fun _ ↦ setupsEnd_of hT hP) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h, fun _ ↦ RunStop.allocOnly⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_limit
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_fit
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_allocOnly
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_allocOnly_setups
