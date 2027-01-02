module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOr
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# One call of Prove for any valid input, where `start` may stop in a further set `E'` (x86-64)

`prove_call`, `prove_fault` and `prove_rate` ask of `start`, at the one call that Prove makes, that it returns or fails to allocate (`StartEnds AllocAbort`). Here it may also stop in `E'`, as a
refused request for random bytes needs. From `cpu::prove`'s call on, `rate_of_known`, `fault_of_known` and `prove_run_or` say the rest:

- `prove_to_call_or`: from Prove's entry to `cpu::prove`'s call, a return before it, a failed allocation, or a state in `E'`;
- `prove_fault_if_or`, **`prove_fault_or`**, **`prove_fault_closed_or`**: the ends of `prove_fault_if`, or a state in `E'`;
- `prove_rate_or`: the ends of `prove_rate`, or a state in `E'`;
- `prove_call_if_or`, **`prove_call_or`**, **`prove_call_closed_or`**: the ends of `prove_call_if` on the list of all states of the run, or a state in `E'` on it.

The theorems without `_or` keep their own proofs.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts EntryPost)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy Steps runs_steps eventually_runsBy)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (GPowHdr)
open scoped List

public section

variable [Host] {E' : MachineState → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_to_call`, where `start` may also stop in `E'`.** `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_to_call_or {So : Nat} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibraryDf b.rt b.S Sw So tb cell off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q)
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R) :
    Eventually (step1 Host.exe) (fun st ↦ ((((EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st)) ∨ E' st) ∧
      Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨-, -, c3⟩ := execCode_of_listPlaced hl
  have b1 := B.build
  have b2 := B.once
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  refine eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) ((entry_started I.hyp I.image hp hstart hpath I.hole
    I.ready.random I.live fun q hq hx ↦ I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))).bind fun r hr ↦ ?_)
  rcases hr with hr | hr | hr
  rotate_left
  · exact .done _ (.inl (.inl (.inr hr)))
  · exact .done _ (.inr hr)
  refine (started_to_ends (C := C₀) (G := fun PR' _ ↦ PR' = shimRepr) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp I.keys I.inputMapped
    (fun _ _ _ _ _ _ ↦ ⟨shimRepr, fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) _ hkd hkh hf (by omega), rfl, fun _ _ h ↦ h⟩) I.live hlib'.2.2.2.2.2.2.2.2.1
    hlib0.2.2.2.2.2.2.2.2.1 hr).mono fun st h ↦ ?_
  rcases h with ⟨hpc, PR', σ, program, bl, rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ | ⟨h1, σ, t', hk⟩
  · exact .inl (.inr ⟨hpc, σ, program, bl, ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩, a7, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3, a9, a10⟩)
  · have hK := hk.state I hxo hMx
    exact .inl (.inl (.inl ⟨h1, σ, t', ⟨hk.inv, hk.live, hk.got⟩, hk.fresh, hK, hk.blocks, hK.laterCalls I hxo hk.live hk.got⟩))

/-- **`prove_fault_if`, where `start` may also stop in `E'`.** -/
theorem prove_fault_if_or {Ln : Prop} {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ ((Ln → FaultEndClosed C₀ b tb off S M t x pc f st) ∧ (¬ Ln → FaultEnd C₀ b tb off S M t x pc f st)) ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain rfl := I.cellEq
  exact (prove_to_call_or (C₀ := C₀) hl hp L.path hlk hxo B I hMx hstart).bind fun _ ⟨h, hr⟩ ↦
    h.elim (fun h ↦ (fault_of_known hl hm hp hcd L hxo B hge h1 h2 h3 I hv hρ hx h hr).mono fun _ ↦ .inl) fun h ↦ .done _ (.inr h)

/-- **`prove_fault`, where `start` may also stop in `E'`.** -/
theorem prove_fault_or {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ FaultEnd C₀ b tb off S M t x pc f st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_fault_if_or (Ln := False) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx).mono fun _ h ↦ h.imp_left (·.2 id)

/-- **`prove_fault_closed`, where `start` may also stop in `E'`.** -/
theorem prove_fault_closed_or {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ FaultEndClosed C₀ b tb off S M t x pc f st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_fault_if_or (Ln := True) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx).mono fun _ h ↦ h.imp_left (·.1 trivial)

/-- **`prove_rate`, where `start` may also stop in `E'`.** -/
theorem prove_rate_or {So : Nat} (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q)
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R) (hρ : ¬ x.RateOk) :
    Eventually (step1 Host.exe) (fun st ↦ (ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain rfl := I.cellEq
  exact (prove_to_call_or (C₀ := C₀) hl hp hpath hlk hxo B I hMx hstart).bind fun _ ⟨h, _⟩ ↦
    h.elim (fun h ↦ (rate_of_known hl hm hp hcd hpath hxo B I hρ h).mono fun _ ↦ .inl) fun h ↦ .done _ (.inr h)

/-- **`prove_call_if`, where `start` may also stop in `E'`**: on the list of all states of the run, an end of `prove_call_if`, or a state in `E'`. -/
theorem prove_call_if_or {Ln : Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (((Ln → CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∧
      (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l))) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  -- an end at one state is an end on the path to it
  have path : ∀ {P : MachineState → Prop}, Eventually (step1 Host.exe) (fun st ↦ P st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ →
      (∀ st l, st ∈ l → P st → (Ln → CallEndClosed Block b tb off cd S k ks ke M t x l) ∧ (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x l)) →
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (((Ln → CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∧
        (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l))) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ := fun h f ↦
    (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun st ⟨h, hr⟩ ↦ by
      obtain ⟨l, hl⟩ := runs_steps hr
      exact ⟨_, hl, h.imp (f _ _ (by simp)) fun h ↦ ⟨st, by simp, h⟩⟩
  by_cases hρ : x.RateOk
  swap
  · exact path (prove_rate_or (C₀ := noRun) hl hm hp hcd L.path hlk hxo B I hMx hstart hρ) fun st l hm h ↦
      h.elim (fun h ↦ ⟨fun _ ↦ .returned hm h, fun _ ↦ .returned hm h⟩) (callEnds_early I hv hrate hm)
  rcases hx : x.execution with ⟨pc, f⟩ | ex
  · -- the statement's executor fails
    exact path (prove_fault_if_or (Ln := Ln) (C₀ := noRun (Block := Block)) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx) fun st l hm h ↦ callEnds_of_fault I hv hrate hρ hx hm h
  · -- it halts
    obtain ⟨Rp, hparts⟩ := hrep ex hx
    refine (prove_run_or (md := .any) (C₀ := noRun (Block := Block)) trivial StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (fun _ ↦ (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨b.m0, Host.addrOf b.k⟩)))
      hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx Rp hparts).mono fun st ⟨l, hs, h⟩ ↦ ⟨l, hs, ?_⟩
    rcases h with h | h
    swap
    · exact .inr h
    refine .inl ?_
    have last : ∀ {l' L' : List MachineState} {q : MachineState}, l' ++ [q] <+ L' → q ∈ L' := fun h ↦ h.subset (List.mem_append_right _ (List.mem_singleton_self _))
    cases h with
    | refused path _ back => exact callEnds_early I hv hrate (last path) (.inl back)
    | late path _ _ made serial back =>
      have ret := back.ret
      have back := (⟨ret.1, ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.2.2.2.2.2, .stack hρ hx (back.large.proof_none hv made serial hx Rp hparts) back.status back.output, back.state⟩ : ErrorBack b tb off M t x _)
      exact ⟨fun _ ↦ .returned (last path) back, fun _ ↦ .returned (last path) back⟩
    | built path started at_ made serial fits call steps passes ready => exact ⟨fun _ ↦ .built hρ hx path started at_ made serial fits call steps passes ready, fun _ ↦ .built hρ hx path started at_ made serial fits call steps passes ready⟩
    | stopped mem stop _ _ _ => exact ⟨fun _ ↦ .stopped mem (.run stop), fun _ ↦ .stopped mem (.run stop)⟩

/-- **`prove_call`, where `start` may also stop in `E'`**: on the list of all states of the run, an end of `CallEnd`, or a state in `E'`. -/
theorem prove_call_or
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_call_if_or (Ln := False) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate hstart hrep).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.imp_left (·.2 id)⟩

/-- **`prove_call_closed`, where `start` may also stop in `E'`**: on the list of all states of the run, an end of `CallEndClosed`, or a state in `E'`. -/
theorem prove_call_closed_or
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_call_if_or (Ln := True) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate hstart hrep).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.imp_left (·.1 trivial)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_call_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_if_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_closed_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_rate_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_if_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_closed_or
