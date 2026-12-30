module

public import ProverX64V3Clmul.Execute.ExecOnce.ProvePages
public import ProverAsm.Contract.Prove.Handoff.PublishedArgs
public import ProverAsm.Contract.Prove.PublishedRun
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# The publication on the run of Prove (x86-64)

**`prove_publication`**: a legal call of Prove, on an input for which the statement's executor halts, comes to directive 23 of `cpu::prove`, where `execute_with` has returned the serial run in memory
(`AtPublished`), or to an end before it. From that state the same call comes to 69 (`RunAt69`), and to the build's start and its cuts, with the same run in the same `P` pages: the arguments of the
build are the fields of that run (`RunFields`). A `TABLES` that was built at `cpu::prove`'s entry is there with the same bytes at 23, at 69 and at 118 (`PowersKept`).

It stands beside `prove_pages` and has its premises, with the place of `cpu::prove`'s code named. It assumes no contract of `execute_once`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Shim.ProveExec (headPre_of headRepr_run)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-- **The ends of the run** from Prove's entry `b`, for the statement's execution `ex` on the input and its replay `Rp`:

- `published`: `st` is directive 23 of `cpu::prove`, of the call from `m` that got the program that `start` made (`at_`, `called`), and has the published run: `y` and `es` are the end and the steps of the serial run,
  in `P` pages, the serial run's number or one more, and that only if its cells fill its pages. From `st`, if each read of the run was written, 69 (`layout`); and `prove_execution`'s entry `mx`, and
  from there the build's start with its cuts, `FrontErr` or a stop (`build`);
- `early`, `inside`: the ends before it, as in `PagesEnd`. -/
inductive PublicationEnd [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off kp cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop
  | published {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {ebl kbl σ1 H1}
      (at_ : AtProve b tb cell off Hm x σ program bl m) (serial : SerialRun x program m1 y es)
      (pages : P = y.1.pages ∨ P = y.1.pages + 1 ∧ y.1.used = y.1.pages * ProverAsm.Model.Execute.page)
      (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩) (runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st)
      (at23 : AtPublished (Block := Block) kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σ1 H1 st)
      (tables : PowersKept σ1 m.dmem st.data.dmem)
      (layout : (serialExec (Block := Block) program y es).unconstrainedReads = [] → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (cd + 69) ∧ ∃ mx σ2, ExecutionArgs m mx ∧
        RunAt69 (Block := Block) b.rt (execStack b) (withPages (serialExec program y es) P) program ⟨y.2.2.toList⟩ ebl kbl σ2 mx st'.data ∧ PowersKept σ2 m.dmem st'.data.dmem) st)
      (build : Eventually (step1 Host.exe) (fun st' ↦ ∃ (C : Callees (EntryTypes RunTrace Block)) (mx : MachineData) (σ2 : RtState) (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
        ExecutionArgs m mx ∧ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧
        FromEntry cold C b.rt (execStack b) cd σ2 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl ebl kbl x.rho ex.memory Rp.steps mx
          (fun σ' hold a m' st ↦ RetainedFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m' st ∧
            RunFields (Block := Block) (withPages (serialExec program y es) P) program ⟨y.2.2.toList⟩ a ∧ PowersKept σ' m.dmem m'.dmem) st') st)
  | early (end_ : ReturnK C₀ b tb x st ∨ AllocAbort st) (notMet : RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | inside {σ program bl m} {y : WalkState GPow} {es : List Emit} (at_ : AtProve b tb cell off Hm x σ program bl m)
      (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (in_ : InOnce (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) b.rt (S + segRunFrame + frameSize) x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st)
      (stop : AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc kp cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_publication`, with one more end `E'`**: a state in `E'`, which the premise allows as a stop of `start`. Before it the run did not come to
`AtCpuProve`. -/
theorem prove_publication_or {E' : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ PublicationEnd C₀ b tb cell off kp cd S (callMem tb M t) x Rp st ∨ E' st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh B.df hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  -- to `cpu::prove`'s entry
  have start : Eventually (step1 Host.exe) (fun st ↦ (AtCpuProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x st ∨ ReturnK C₀ b tb x st ∨ AllocAbort st ∨ E' st) ∧
      RunsBy Host.exe (AtCpuProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ :=
    eventually_runsBy (fun _ ↦ .inl) ((prove_to_cpu_prove_kept (S := fun st ↦ AllocAbort st ∨ E' st) (C := C₀) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp
      hstart L.path
      I.keys I.inputMapped I.live hlib'.2.2.2.2.2.2.2.2.1 hdrop).mono fun _ h ↦ h.imp_left fun ⟨hpc, σ, program, bl, a1, a2, a3, a4, a5, a6, a7, a8⟩ ↦
        ⟨hpc, σ, program, bl, ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩, publish_start a2 a3 a7 hρ L.path, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3, a4.2⟩)
  refine start.bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with ⟨hpc, σ, program, bl, A, hs, hld, hb⟩ | h
  swap
  · exact .done _ (h.elim (fun h ↦ .inl (.early (.inl h) hr)) fun h ↦ h.elim (fun h ↦ .inl (.early (.inr h) hr)) fun h ↦ .inr ⟨h, hr⟩)
  suffices h : Eventually (step1 Host.exe) (PublicationEnd C₀ b tb (tb + addrOf workerIdDtpoffLabel) off kp cd S (callMem tb M t) x Rp) st from h.mono fun _ ↦ .inl
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  have hr := hr.mono (R' := fun _ ↦ False) fun _ h ↦ h.elim
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have once := once_inside (G := fun st ↦ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
    (fun _ h ↦ h.elim (fun h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1) fun h ↦ h.elim (·.setupStop.1) fun h ↦ joinStop_ok.1 _ h.1)
    (once_tied_exact (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩)
  -- to 23
  refine (untie hr ((publish_to_call hcp hcw hs A.shared once hlib.1 (by omega) (by omega)).mono fun _ h ↦ h.symm)).bind fun st ⟨h, hrx⟩ ↦ ?_
  rcases h with ⟨h, hi⟩ | ⟨P, ebl, kbl, σ1, H1, hP, h23, hev⟩
  · exact .done _ (.inside A hr hi h)
  obtain ⟨C, hC, -⟩ := callees_one (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩
  have hX := runsProg_of_serial hv A.made hser hex Rp hparts hP.1 (hC _ _ _)
  refine .done _ (.published A hser (hser.pages_cases hv A.made hP.1 hP.2) hr hrx h23 (powers_of_publish h23.state) (fun hu ↦ hev.bind fun st' h ↦ ?_)
    ((untie (G := fun _ ↦ False) hrx (hev.mono fun _ h ↦ .inr h)).bind fun st' ⟨h, hrm⟩ ↦ ?_))
  · obtain ⟨mx, σ2, H2, rfl, ha, he, hc, hkb, hk⟩ := h
    obtain ⟨hE, hL, -⟩ := prove_execution_published K L E B hv hX A (hC _ _ _) he hc hkb (hk.built hb) hk
    rw [hE] at he
    obtain ⟨_, _, hh, hlen, -⟩ := headPre_of (headRepr_run Block) he.1
    rw [show Kraken.label! proveExecutionLabel = Host.addrOf cd from hcd.label (j := 0) rfl]
    exact (ProverX64V3Clmul.Shim.ProveExec.head_ok hcd B.df hh (hlen.trans (congrArg List.length hu))).mono fun st' ⟨hpc, hA⟩ ↦
      ⟨hpc, mx, σ2, ha, run_at69 he.1 hL hA, tables_at69 he.1 hL hA he.2.1 hk⟩
  · obtain ⟨mx, σ2, H2, rfl, ha, he, hc, hkb, hk⟩ := h.resolve_left id
    rw [show Kraken.label! proveExecutionLabel = Host.addrOf cd from hcd.label (j := 0) rfl] at hrm ⊢
    obtain ⟨-, -, cold, T, pool, wp, sc, hrun⟩ := prove_execution_published K L E B hv hX A (hC _ _ _) he hc hkb (hk.built hb) hk
    refine hrun.mono fun _ hx ↦ ⟨C, mx, σ2, cold, T, pool, wp, sc, ha, hrm, ?_⟩
    cases hx with
    | build d m1 σ' a runs at_ entry cut => exact .build d m1 σ' a runs at_ entry ⟨⟨cut.1.1, cut.1.2.1, let ⟨M, t, h1, h2, _, h3⟩ := cut.1.2.2; ⟨M, t, h1, h2, h3⟩⟩, cut.2⟩
    | front err => exact .front err
    | layout d runs h69 stop => exact .layout d runs h69 stop

/-- **`leanvm_prover_prove` publishes the serial run**, and passes that run to `layout_of` and to the build, or the run is at one of the ends before 23. -/
theorem prove_publication
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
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
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PublicationEnd C₀ b tb cell off kp cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_publication_or (E' := fun _ ↦ False) (C₀ := C₀) hl hm hp hcd hcp L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hex Rp hparts).mono
    fun _ h ↦ h.resolve_right (·.1)

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_publication_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_publication
