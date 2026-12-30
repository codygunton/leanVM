module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunEach
public import ProverX64V3Clmul.Runtime.OwnEnd
import ProverAsm.Heavy

/-!
# One execution of Prove, where a stop inside a setup has its call in the same execution (x86-64)

**`prove_run_ends_on`**: for one execution `r`, and any ends `Et` and `Ep` that the two setups have on it; `prove_run_ends_on_or` where `start` may also end in a state of `E'`. **`prove_run_own`**: `prove_run_allocOnly_each` for each `md`, where the ends inside the two setups are `TopoOwn` and `PoolOwn`. So for one execution `r` from Prove's entry there is a place `n` where `RunOut` holds of `r 0`, .., `r n`; and if one of these
states is listed as an end inside the setup of `TOPOLOGY` or of `POOL`, then

- it is the entry of a call of the setup that `r` makes, at a place `p`, and `r` comes from there to a stop entry, and never returns from this call; or
- it is at a stop entry, and `r` made a call of the setup which returned, and a possible run goes from that call's entry to this state, with no return of the call on the way.

A setup's return is not an end: the theorem follows `r` after it, to 2658. No premise is added to those of `prove_run`.

**Not said.** In the second case, that `r` is at the stop inside the call. Why a setup stops: any stop entry can be the end. In `RunOut`'s case `stopped` the first case names the setup's entry, and the stop is a later place of `r`, which can be after `n`.
The premises exclude a refused request for random bytes (`hstart`).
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
open ProverX64V3Clmul.DispKit (EachTrace Trace Met Runs Steps Can namedLeg firstLeg SetupsEnd setupsEnd_of OrOff TopoOwn PoolOwn setupsEnd_own Names)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open scoped List

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- A listed end that is a state of `r` has its setup's end in the set itself. -/
private theorem RunStop.on {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Lc : LayoutEnds} {Et Ep At : MachineState → Prop} {r : Nat → MachineState} {i : Nat} (h : RunStop md (OrOff Et r) (OrOff Ep r) Lc At b tb off cd (r i)) :
    RunStop md Et Ep Lc At b tb off cd (r i) := by
  cases h with
  | alloc h => exact .alloc h
  | setup h => exact .setup (h.imp (fun ⟨S, h1, h2, σ, h⟩ ↦ ⟨S, h1, h2, σ, h.1.on, h.2⟩) fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, h.1.on, h.2⟩)
  | pool h0 h =>
    obtain ⟨σ, T, h⟩ := h
    exact .pool h0 ⟨σ, T, h.1.on, h.2⟩
  | segment h => exact .segment h
  | layout h0 h => exact .layout h0 h

omit [Host] in
private theorem names_mem {Z L : List MachineState} {q : MachineState} (h : Names Z L) (hq : q ∈ L) : q ∈ Z := by
  induction h with
  | nil => exact hq
  | cons d _ ih => exact (List.mem_cons.1 hq).elim (fun h ↦ h ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (ih h)
  | again _ ih => exact (List.mem_cons.1 hq).elim (fun h ↦ h ▸ List.mem_cons_self) ih

/-- **`prove_run_ends_on`, with one more end**: a state in `E'`, which the premise allows as a stop of `start` (as in `prove_run_or`). The setups' ends: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s. The last part: each state of the list that is an end inside a setup is in `Et` or in `Ep`. -/
theorem prove_run_ends_on_or {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Lc : LayoutEnds} {Et Ep E' : MachineState → Prop} (hLc : HasAlloc Lc)
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The ends of the two setups on `r`.
    (hN : SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) :
    ∃ n, Met r (fun L ↦ (RunOut md (fun st ↦ AtStop st ∨ OrOff Et r st ∨ OrOff Ep r st) (OrOff Et r) (OrOff Ep r) Lc C₀ b tb off cd S k ks ke M t x Rp L ∨ ∃ q ∈ L.tail, E' q) ∧
      ∀ q ∈ L, RunStop md (OrOff Et r) (OrOff Ep r) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) n := by
  have h := prove_run_causes_or_each (E' := E') (C₀ := C₀) (md := md) (W := fun st ↦ AtStop st ∨ OrOff Et r st ∨ OrOff Ep r st) hLc hmd (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) (fun _ ↦ hN)
    hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts
  obtain ⟨n, h1, L', h2, h3⟩ := EachTrace.met (h0 ▸ h) hr
  refine ⟨n, h1, L', h2, h3, fun q hq h ↦ ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, r i = q := by
    rcases List.mem_cons.1 (names_mem h2 hq) with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨i, -, h⟩ := List.mem_map.1 h
      exact ⟨i, h⟩
  exact h.on

/-- **One execution of Prove, with the ends that the two setups have on it**: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s. The last part: each state of the list that is an end inside a setup is in `Et` or in `Ep`. -/
theorem prove_run_ends_on {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Lc : LayoutEnds} {Et Ep : MachineState → Prop} (hLc : HasAlloc Lc)
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The ends of the two setups on `r`.
    (hN : SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) :
    ∃ n, Met r (fun L ↦ RunOut md (fun st ↦ AtStop st ∨ OrOff Et r st ∨ OrOff Ep r st) (OrOff Et r) (OrOff Ep r) Lc C₀ b tb off cd S k ks ke M t x Rp L ∧
      ∀ q ∈ L, RunStop md (OrOff Et r) (OrOff Ep r) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) n := by
  obtain ⟨n, h1, L, h2, h3, h4⟩ := prove_run_ends_on_or (E' := fun _ ↦ False) hLc hmd hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hex Rp hparts hr h0 hN
  exact ⟨n, h1, L, h2, h3.resolve_right fun ⟨_, _, h⟩ ↦ h, h4⟩

/-- The two setups' trusted contracts, at each stack of at least the library's. -/
theorem setupsEnd_run {r : Nat → MachineState} {So : Nat} (hr : Trace r) (B : ProveLibrary b.rt b.S Sw So tb cell off) : SetupsEnd (OrOff (TopoOwn r b.rt tb) r) (OrOff (PoolOwn r b.rt tb off) r) b.rt tb off :=
  setupsEnd_own hr B.df (fun S hS ↦ by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := contracts_up B.contracts.1 hS; exact h)
    fun S hS ↦ by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := contracts_up B.contracts.1 hS; exact h

/-- **One execution of Prove, where a stop inside a setup has its call in the same execution** (`TopoOwn`, `PoolOwn`). -/
theorem prove_run_own {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ n, Met r (fun L ↦ RunOut md (fun st ↦ AtStop st ∨ OrOff (TopoOwn r b.rt tb) r st ∨ OrOff (PoolOwn r b.rt tb off) r st) (OrOff (TopoOwn r b.rt tb) r) (OrOff (PoolOwn r b.rt tb off) r) AllocCause C₀ b tb off cd S k ks ke M t x Rp L ∧
      ∀ q ∈ L, RunStop md (OrOff (TopoOwn r b.rt tb) r) (OrOff (PoolOwn r b.rt tb off) r) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q) n :=
  prove_run_ends_on hasAlloc_alloc hmd hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts hr h0 (setupsEnd_run hr B)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_ends_on_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_ends_on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_own
