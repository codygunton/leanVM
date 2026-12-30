module

public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# The page count of the published run, on the run of Prove (x86-64)

**`prove_pages`**: a legal call of Prove, on an input for which the statement's executor halts, runs to `prove_execution`'s entry for the published run and to the build's cuts, or to a named end:
`PagesEnd`. The number `P` of the pages of that run's memory is there the serial run's, or one more, and that only if the serial run's cells fill their last page (`PagesEnd.build`).

It stands beside `prove_published` and has its premises. That theorem has the lower bound of `P` alone, and says more of the ends before the build, for its entry of `prove_execution` asks for
no upper bound.

The one page more is the code's: a dispatch reserves the page of the cell after the loop's last heap cell (`Mem::reserve`), and the serial run covers cells only. No thread count is in the
bound: each dispatch that is merged ends where the serial run also goes (`loops_pages`), and a run whose dispatch fails is thrown away.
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
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-- **The ends of the run** from Prove's entry `b`, for the statement's execution `ex` on the input and its replay `Rp`:

- `build`: a possible run from `b` comes to `cpu::prove`'s entry `m` (`called`), and one comes to `prove_execution`'s entry `mx` (`runs`) with the published run in `P` pages, and `P` is the page count of the serial run `y` of the program that `start` made, or
  one more, and that only if `y`'s cells fill its pages (`pages`). It has all that `PublishedEnd.build` has, and `called`. From `mx`, for the same run and the same `P` (`run`): a cut of the build with `RetainedFrom`, `FrontErr`, or a stop;
- `early`: Prove's return with an error of the input (`ReturnK`), or a failed allocation of `start` (`AllocAbort`), before `cpu::prove`'s entry (`notMet`);
- `inside`: a possible run from `b` comes to `cpu::prove`'s entry (`called`), and the end is in that call, at the entry of a failed allocation, or at a stop of a setup or of `segments::run`, in a call of `execute_once` (`in_`),
  whose contract has both bounds on the pages (`pagedReprExact`). -/
inductive PagesEndCalled [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop
  | build {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)}
      {σ1 ebl kbl cold T pool wp sc} {mx : MachineData}
      (at_ : AtProve b tb cell off Hm x σ program bl m) (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (loaded : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) (serial : SerialRun x program m1 y es)
      (pages : P = y.1.pages ∨ P = y.1.pages + 1 ∧ y.1.used = y.1.pages * ProverAsm.Model.Execute.page)
      (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
      (runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩)
      (entry : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
      (tables : TablesBuilt mx.dmem)
      (run : FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl ebl kbl x.rho ex.memory Rp.steps mx
        (RetainedFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg mx .r8) · · ·) st)
  | early (end_ : ReturnK C₀ b tb x st ∨ AllocAbort st) (notMet : RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | inside {σ program bl m} {y : WalkState GPow} {es : List Emit} (at_ : AtProve b tb cell off Hm x σ program bl m)
      (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (in_ : InOnce (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) b.rt (S + segRunFrame + frameSize) x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st)
      (stop : AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **The ends of the run** from Prove's entry `b`, for the statement's execution `ex` on the input and its replay `Rp`:

- `build`: this call reached `prove_execution`'s entry `mx` (`runs`) with the published run in `P` pages, and `P` is the page count of the serial run `y` of the program that `start` made, or
  one more, and that only if `y`'s cells fill its pages (`pages`). From `mx`, for the same run and the same `P` (`run`): a cut of the build with `RetainedFrom`, `FrontErr`, or a stop;
- `early`: Prove's return with an error of the input (`ReturnK`), or a failed allocation of `start` (`AllocAbort`), before `cpu::prove`'s entry (`notMet`);
- `inside`: a possible run from `b` comes to `cpu::prove`'s entry (`called`), and the end is in that call, at the entry of a failed allocation, or at a stop of a setup or of `segments::run`, in a call of `execute_once` (`in_`),
  whose contract has both bounds on the pages (`pagedReprExact`). -/
inductive PagesEnd [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop
  | build {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)}
      {σ1 ebl kbl cold T pool wp sc} {mx : MachineData}
      (at_ : AtProve b tb cell off Hm x σ program bl m) (serial : SerialRun x program m1 y es)
      (pages : P = y.1.pages ∨ P = y.1.pages + 1 ∧ y.1.used = y.1.pages * ProverAsm.Model.Execute.page)
      (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
      (runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩)
      (entry : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
      (run : FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl ebl kbl x.rho ex.memory Rp.steps mx
        (RetainedFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg mx .r8) · · ·) st)
  | early (end_ : ReturnK C₀ b tb x st ∨ AllocAbort st) (notMet : RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | inside {σ program bl m} {y : WalkState GPow} {es : List Emit} (at_ : AtProve b tb cell off Hm x σ program bl m)
      (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (in_ : InOnce (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) b.rt (S + segRunFrame + frameSize) x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st)
      (stop : AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)

/-- `PagesEndCalled` gives `PagesEnd`. -/
theorem PagesEndCalled.main [CallShape] [Host] {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off cd S : Nat}
    {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {st : MachineState} (h : PagesEndCalled C₀ b tb cell off cd S Hm x Rp st) :
    PagesEnd C₀ b tb cell off cd S Hm x Rp st := by
  cases h with
  | build at_ _ _ serial pages gives runs entry _ run => exact .build at_ serial pages gives runs entry run
  | early end_ notMet => exact .early end_ notMet
  | inside at_ called in_ stop => exact .inside at_ called in_ stop

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_pages_called`, with one more end `E'`**: a state in `E'`, which the premise allows as a stop of `start`. Before it the run did not come to
`AtCpuProve`. -/
theorem prove_pages_called_or {E' : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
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
    Eventually (step1 Host.exe) (fun st ↦ PagesEndCalled C₀ b tb cell off cd S (callMem tb M t) x Rp st ∨ E' st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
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
  suffices h : Eventually (step1 Host.exe) (PagesEndCalled C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S (callMem tb M t) x Rp) st from h.mono fun _ ↦ .inl
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  have hr := hr.mono (R' := fun _ ↦ False) fun _ h ↦ h.elim
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have once := once_inside (G := fun st ↦ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
    (fun _ h ↦ h.elim (fun h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1) fun h ↦ h.elim (·.setupStop.1) fun h ↦ joinStop_ok.1 _ h.1)
    (once_tied_exact (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩)
  -- to `prove_execution`'s
  refine (untie hr ((publish_to_execution_pages hcp hcw hs A.shared hb once hlib.1 (by omega) (by omega)).mono fun _ h ↦ h.symm)).bind fun st ⟨h, hrx⟩ ↦ ?_
  rcases h with ⟨h, hi⟩ | ⟨C, P, hP, hC, e1, e2⟩
  · exact .done _ (.inside A hr hi h)
  obtain ⟨mx, pc⟩ := st
  obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
  -- to the cuts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hran, hrun⟩ := prove_execution_retained K L E B hv (runsProg_of_serial hv A.made hser hex Rp hparts hP.1 (hC _ _ _)) A e1.at_ e2
  obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
  obtain rfl := Except.ok.inj he
  exact hrun.mono fun _ hx ↦ .build A hr hld hser (hser.pages_cases hv A.made hP.1 hP.2) hC hrx e1.at_ e2 hx

/-- **`prove_pages`, with one more end `E'`**: a state in `E'`, which the premise allows as a stop of `start`. Before it the run did not come to
`AtCpuProve`. -/
theorem prove_pages_or {E' : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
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
    Eventually (step1 Host.exe) (fun st ↦ PagesEnd C₀ b tb cell off cd S (callMem tb M t) x Rp st ∨ E' st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_pages_called_or hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ↦ Or.imp_left PagesEndCalled.main

/-- **`leanvm_prover_prove` publishes the serial run in the serial run's pages, or in one more**, to the cuts of its build, or the run is at one of the other ends of `PagesEndCalled`. -/
theorem prove_pages_called
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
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
    Eventually (step1 Host.exe) (PagesEndCalled C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_pages_called_or (E' := fun _ ↦ False) (C₀ := C₀) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hex Rp hparts).mono
    fun _ h ↦ h.resolve_right (·.1)

/-- **`leanvm_prover_prove` publishes the serial run in the serial run's pages, or in one more**, to the cuts of its build, or the run is at one of the other ends of `PagesEnd`. -/
theorem prove_pages
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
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
    Eventually (step1 Host.exe) (PagesEnd C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_pages_called hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ↦ PagesEndCalled.main

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_pages_called_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_pages_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_pages
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_pages_called
