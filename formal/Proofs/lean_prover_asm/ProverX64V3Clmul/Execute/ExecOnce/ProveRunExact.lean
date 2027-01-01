module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverAsm.Runtime.X64.StopsExact
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunLimit
import ProverAsm.Heavy

/-!
# A stop of `prove_run_fit` and `prove_run_allocOnly` is no overflow's and no panic's entry, where the stop entries have different addresses (x86-64)

`AllocAbort` compares `pc` with addresses of labels. With `StopsInj` (`stops_inj_of_layout`, from the check `stopsApart` on the layout; it speaks of the 40 entries that the file has itself, not of `abort` and `_Unwind_Resume`) it says which entry it is (`AllocExact`):

- `RunStop.exact`: the kinds `alloc` and `segment` of a stop, for any stops of `layout_of`. The two setups and `layout_of` keep their own cases, where another entry is possible;
- **`RunStop.allocOnly_exact`**: where `layout_of` ends at failed allocations too, only the two setups are left;
- **`prove_run_allocOnly_exact`**, `prove_run_fit_exact`: the two theorems with this said of each state that `RunStop` lists.

**Not said**: why the run came to the entry, or that a request for memory was refused; that a file passes `stopsApart`; what an entry inside a setup is. As in `prove_run_allocOnly`, the path may have a state at another stop entry that this narrow list does not
name, so these theorems stand beside `prove_run`.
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

open ProverAsm.Runtime.X64 (AllocExact StopsInj allocAbort_exact allocationStop_exact failStop_exact)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **A stop of the kinds `alloc` and `segment` is a failed allocation's entry and no other stop's**, for any stops `Lc` of `layout_of`. -/
theorem RunStop.exact {Et Ep At : MachineState → Prop} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} {st : MachineState} (hi : StopsInj) (h : RunStop .alloc Et Ep Lc At b tb off cd st) :
    AllocExact st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨
      (∃ (m : MachineData) (Si : Nat), At ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf Ep (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ st) ∨
      ∃ d, At ⟨d, Host.addrOf (cd + 69)⟩ ∧ LayoutStopOf Lc b.rt (execStack b) cd d st := by
  cases h with
  | alloc h => exact .inl (h.elim (allocAbort_exact hi) fun h ↦ h.elim (allocationStop_exact hi) (failStop_exact hi))
  | setup h => exact .inr (.inl h)
  | pool a h => exact .inr (.inr (.inl ⟨_, _, a, h⟩))
  | segment h => exact .inl (allocAbort_exact hi h)
  | layout a h => exact .inr (.inr (.inr ⟨_, a, h⟩))

/-- **`RunStop.allocOnly` with the entry itself**: outside the two setups each listed stop is a failed allocation's entry and no other stop's. -/
theorem RunStop.allocOnly_exact {Et Ep At : MachineState → Prop} {st : MachineState} (hi : StopsInj) (h : RunStop .alloc Et Ep ProverAsm.Contract.Prove.EntryImage.AllocCause At b tb off cd st) :
    AllocExact st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨
      ∃ (m : MachineData) (Si : Nat), At ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf Ep (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ st :=
  h.allocOnly.imp_left (allocAbort_exact hi)

/-- **`prove_run_allocOnly`, with each listed stop outside the two setups at a failed allocation's entry and at no overflow's or panic's.** `hi` is a check on the linked file (`stopsApart`), which no file is shown to pass here.
`hstart` excludes a refused request for random bytes; coverage of a real process is not established. -/
theorem prove_run_allocOnly_exact
    -- The stop entries have different addresses (`stops_inj_of_layout`).
    (hi : StopsInj)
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
      ∀ q, RunStop .alloc (TopologyInitEnd AtStop) (PoolStops b tb off) ProverAsm.Contract.Prove.EntryImage.AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocExact q ∨ SetupStopOf (TopologyInitEnd AtStop) (PoolStops b tb off) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        (∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf (PoolStops b tb off) (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_allocOnly hfit hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, hl, h, _⟩ ↦ ⟨l, hl, h, fun _ ↦ RunStop.allocOnly_exact hi⟩

/-- **`prove_run_fit` with the same.** A stop inside `layout_of` has its own case here (`LayoutCause`). `hstart` excludes a refused request for random bytes; coverage of a real process is not established. -/
theorem prove_run_fit_exact
    -- The stop entries have different addresses (`stops_inj_of_layout`).
    (hi : StopsInj)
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
        Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .alloc (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∧
      ∀ q, RunStop .alloc (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → AllocExact q ∨ SetupStopOf (TopologyInitEnd AtStop) (PoolStops b tb off) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
        (∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf (PoolStops b tb off) (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q) ∨
        ∃ d, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧ LayoutStopOf LayoutCause b.rt (execStack b) cd d q) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_fit hfit hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h, fun _ ↦ RunStop.exact hi⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunStop.exact
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunStop.allocOnly_exact
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_allocOnly_exact
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_fit_exact
