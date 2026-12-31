module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
import ProverAsm.Heavy

/-!
# One call of Prove, where `start` may stop in a further set `E'` (x86-64)

`prove_run` asks of `start` that it returns or fails to allocate (`StartSpecAlloc`). Here `start`'s contract is asked at the one call that Prove makes, with the further stops `E'`
(`StartEnds`), as a refused request for random bytes needs:

- `prove_run_causes_or_each`: each trace from the entry comes to a state up to which `RunOut` holds of its own states, or one of them after the entry is in `E'`;
- `prove_run_causes_or`: the same for some list of all states of a run; **`prove_run_or`**: with `LayoutCause`.

`prove_run_causes_each`, `prove_run_causes` and `prove_run_ends` are the case `E' = ∅` (`StartSpecAlloc` gives `StartEnds AllocAbort`); they keep their own proofs.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (EachTrace Steps CanIn namedLeg SetupsEnd)
open ProverX64V3Clmul.Runtime (AllocAbort)
open scoped List

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_run_causes_each`, where `start` may also stop in `E'`**: each trace from the entry comes to a state up to which `RunOut` holds of its own states, or one of them after the entry is in `E'`
(`EachTrace`); or it has not come so far, and each way on from its end does. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_run_causes_or_each {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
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
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    EachTrace ⟨b.m0, Host.addrOf b.k⟩ (fun L ↦ RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp L ∨ ∃ q ∈ L.tail, E' q) := by
  obtain rfl := I.cellEq
  have hc : CanIn .each ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩ (fun L ↦ ProvePassesWith namedLeg true md W Et Ep Lc PagesOf (EarlyBack C₀ b tb off M x) (LateOn md Et Ep Lc Block b tb off cd M t x)
        (fun st ↦ AllocAbort st ∨ E' st) C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) := by
    refine .next (entry_started I.hyp I.image hp hstart L.path I.hole I.ready.random I.live fun q hq hx ↦
      I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))) fun r hr _ _ ↦ ?_
    rcases hr with hr | hr
    · exact run_passes_of_started_in_with (μ := .each) hLc hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hr
    · exact .pure fun _ hL ↦ ⟨r, hL, .inl hr⟩
  refine hc.each.mono ?_
  intro l st hl h
  -- another end of `start`, or a path without one
  by_cases hE : ∃ q ∈ l, E' q
  · exact .inr hE
  obtain ⟨r, hr, h⟩ := h
  exact .inl (runOut_of_passes hl hv hex ⟨r, hr, h.imp_left fun h ↦ h.resolve_right fun h ↦ hE ⟨r, (List.cons_sublist_cons.1 hr).subset (List.mem_singleton_self r), h⟩⟩ B)

/-- **`prove_run_causes`, where `start` may also stop in `E'`**: a list of all states of a run from the entry with `RunOut`, or with a state in `E'` on it. -/
theorem prove_run_causes_or {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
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
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_causes_or_each hLc hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).steps

/-- **`prove_run_ends`, where `start` may also stop in `E'`.** `hstart` is asked at each state that `AtStart` allows for this call. The further end: a state in `E'` is on the list. -/
theorem prove_run_or {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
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
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (RunOut md W Et Ep LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_causes_or hasAlloc_cause hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_causes_or_each
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_causes_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_or
