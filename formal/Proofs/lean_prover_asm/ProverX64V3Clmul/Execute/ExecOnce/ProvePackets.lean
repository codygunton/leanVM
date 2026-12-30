module

public import ProverAsm.Contract.Prove.StartedToCall
public import ProverX64V3Clmul.Execute.ExecOnce.ExecAtCpu
public import ProverX64V3Clmul.Execute.ExecOnce.OnceOfExecution
public import ProverX64V3Clmul.Execute.ExecOnce.OnceStopIn
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTied
public import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
public import ProverX64V3Clmul.Execute.ExecOnce.RunsProgOf
public import ProverAsm.Contract.Prove.Handoff.FromProve
public import ProverAsm.Contract.Prove.Handoff.Window118
public import ProverAsm.Contract.Prove.PublishToExecution
public import ProverAsm.Contract.Prove.PublishCaller
public import ProverX64V3Clmul.Shim.StartK.OrStop
public import ProverX64V3Clmul.Runtime.SetupNarrow
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# From `leanvm_prover_prove`'s entry to `prove_execution`'s entry and the cuts of its build, for the published run (x86-64)

**`prove_published`**: a legal call of Prove, on an input for which the statement's executor halts, runs from its entry to `prove_execution`'s entry for the run that `execute_once` publishes: the
serial run, in memory with at least its pages. From there it runs to a cut of the build, with the memory that the process keeps (`RetainedFrom`), to an error before the build (`FrontErr`), or to a
stop. Or the call ends before `prove_execution`'s entry, in one of the other ends of `PublishedEnd`. The theorem does not say that the build finishes.

`prove_to_packets` takes `execute_once`'s contract at each call, and that `execute_with` returns a run of the input's program (`RunsProg`). Here the contract is proved at the one call that the run
reaches (`once_tied`), and `runsProg_of_serial` gives `RunsProgAt` for the memory of the statement's execution and the steps of its replay.

**`prove_to_published_entry`** (`prove_to_published_entry_ends` for named ends): the run up to `prove_execution`'s entry, with nothing said of what follows. The state is that entry itself, or an end before it.

**`prove_published_setups`**: `prove_published` with the setups' contracts for named ends as added premises. Then a stop inside a setup is itself one of these ends.

**Open**: at Prove's entry, the linked and loaded program (`LegalCall.image`, `ExecOnlyAt`, `ExecLink`, `BuildRunLink`, `LayoutSecs`, the placed code:
`ListPlaced`, `MorePlaced`, Prove and `prove_execution`) and, for a later call, that the memory `M` of the call before has no byte of `execOnly` (`hMx`); the library's contracts and the stacks; the contract of `start`;
that `DBG_PROF` is not set; on the statement alone,
that its executor halts (`hex`) and the facts on the replay (`ReplayFacts`, `ReplayParts`).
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
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd setupsEnd_of eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

/-- **`cpu::prove`'s entry in Prove's call**: the state `st` is that entry on a program that `start` made, with what the call has there (`AtProve`, `PublishStart`), the executor's image
(`ExecLoaded`) and `TABLES` built. -/
@[expose] def AtCpuProve [CallShape] [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop :=
  st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, AtProve b tb cell off Hm x σ program bl st.data ∧
    PublishStart b.rt tb off b.S x program bl x.rho σ (Hm st.data.dmem) st.data ∧
    ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (Hm st.data.dmem) p) σ st.data tb off ∧ TablesBuilt st.data.dmem

/-- **`prove_execution`'s entry with the published run**: the state `st` is that entry (`AtExecution`) in a call of `cpu::prove` from `m` on the program that `start` made (`AtProve`), for
callees that return the program's serial run, with at least its pages. `ExecLoaded`: the executor's image at `cpu::prove`'s entry, off all that the call may write. -/
@[expose] def AtPublishedEntry [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (st : MachineState) : Prop :=
  ∃ σ program bl m, ∃ (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit) (P : Nat) (C : Callees (EntryTypes RunTrace Block)),
    AtProve b tb cell off Hm x σ program bl m ∧ ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off ∧ SerialRun x program m1 y es ∧ y.1.pages ≤ P ∧
      (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧
      AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st ∧ TablesBuilt st.data.dmem

/-- **A run from Prove's entry `b` reaches `st` inside `execute_once`**, before `prove_execution`: it reaches `cpu::prove`'s entry `m` on the program that `start` made (`at_`, `called`), and
in that call an entry of `execute_once` which has not returned with its postcondition, where that contract holds, with its ends in `W` and the stack `S` for the callees of `segments::run` (`inside`). `before`: a run from `b` to `st` that does not meet `prove_execution`'s entry with the published run. The three runs need not be the same one. -/
structure InExecuteOf [CallShape] [Host] (W : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off S : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (y : WalkState GPow) (es : List Emit) (st : MachineState) : Prop where
  at_ : AtProve b tb cell off Hm x σ program bl m
  serial : ∃ m1, SerialRun x program m1 y es
  called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩
  inside : InOnceOf W (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) x
    (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st
  before : RunsBy Host.exe (AtPublishedEntry Block b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st

/-- **`InExecuteOf` where that contract's ends are the stop entries.** -/
abbrev InExecute [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off S : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (y : WalkState GPow) (es : List Emit) (st : MachineState) : Prop :=
  InExecuteOf AtStop Block b tb cell off S Hm x σ program bl m y es st

/-- **The ends of the run** from Prove's entry `b`, for the statement's execution `ex` on the input and its replay `Rp`:

- `build`: this call reached `prove_execution`'s entry `mx` (`runs`) with the published run. One `program` is in all clauses: `start` made it (`at_`), its serial run is `y`, `es`, the
  callees `C` return that run with `P` pages (`gives`), and `AtExecution` is for `C` and it. `loaded`: the executor's image at
  `cpu::prove`'s entry, off all that the call may write. From `mx`, for the same run (`run`): a cut of the build with `RetainedFrom`, `FrontErr`, or a stop. The build's rows are those of
  `ex`: its memory and the steps of its replay. It is the arrival at `mx` that the clause gives, not the end of the build;
- `final`: Prove's return with an error of the input (`ReturnK`), before `cpu::prove`'s entry (`early`) and `prove_execution`'s (`before`);
- `startup`: a failed allocation of `start`, no capacity overflow (`AllocAbort`), before the same two entries. Prove's own code allocates nothing there;
- `claim`: inside a call of `execute_once`, before `prove_execution`'s entry (`InExecute`): a failed allocation, no capacity overflow (`AllocAbort`), or a stop inside a call of
  `segments::run` (`SegStopIn`);
- In `build` a stop inside `POOL`'s setup, at the build's own dispatch, is itself in `Ep` too;
- `setup`: inside such a call of `execute_once`, an end that a run from the entry reaches inside a setup: `st` itself is in `Et` for `TOPOLOGY`'s, in `Ep` for `POOL`'s.

`W`: the ends of `execute_once`'s contract, in `claim` and `setup`.

`cpu::prove` does not return before `prove_execution`'s entry. -/
inductive PublishedEndOf [CallShape] [Host] (W Et Ep : MachineState → Prop) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop
  | build {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)}
      {σ1 ebl kbl cold T pool wp sc} {mx : MachineData}
      (at_ : AtProve b tb cell off Hm x σ program bl m) (loaded : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off)
      (serial : SerialRun x program m1 y es) (pages : y.1.pages ≤ P)
      (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
      (runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩)
      (entry : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
      (tables : TablesBuilt mx.dmem)
      (run : FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl ebl kbl x.rho ex.memory Rp.steps mx
        (RetainedFromOf Ep (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg mx .r8) · · ·) st)
  | final (end_ : ReturnK C₀ b tb x st) (early : RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
      (before : RunsBy Host.exe (AtPublishedEntry Block b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | startup (stop : AllocAbort st) (early : RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
      (before : RunsBy Host.exe (AtPublishedEntry Block b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | claim {σ program bl m} {y : WalkState GPow} {es : List Emit} (in_ : InExecuteOf W Block b tb cell off S Hm x σ program bl m y es st)
      (stop : AllocAbort st ∨ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
  | setup {σ program bl m} {y : WalkState GPow} {es : List Emit} (in_ : InExecuteOf W Block b tb cell off S Hm x σ program bl m y es st)
      (stop : SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **The ends of the run where the setups' stops are any stop entry**, as the trusted contracts allow. -/
abbrev PublishedEnd [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop :=
  PublishedEndOf AtStop AtStop AtStop C₀ b tb cell off cd S Hm x Rp st

/-- **The run from Prove's entry `b` up to `prove_execution`'s**: the state `st` is that entry with the published run (`AtPublishedEntry`), and a run from `b` to it meets no such state before; or an end
before it: outside `execute_once` (`ReturnK`, `AllocAbort`, or `E`, before `cpu::prove`'s entry), or inside it (`InExecuteOf`). -/
@[expose] def UpToEntryOf [CallShape] [Host] (W Et Ep E : MachineState → Prop) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop :=
  (AtPublishedEntry Block b tb cell off Hm x st ∨
    ((ReturnK C₀ b tb x st ∨ AllocAbort st ∨ E st) ∧ RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st) ∨
    ∃ σ program bl m y es, InExecuteOf W Block b tb cell off S Hm x σ program bl m y es st ∧
      (AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)) ∧
    RunsBy Host.exe (AtPublishedEntry Block b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **From `cpu::prove`'s call to `prove_execution`'s entry with the published run**, or to an end inside `execute_once`. `st` is that call (`AtCpuProve`), and the run from Prove's entry came there (`hr`). -/
theorem published_entry_of_call {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st)
    -- The ends of the two setups.
    (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t) (hv : ProverAsm.Statement.ValidInput x)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- The state at the call of `cpu::prove`.
    {st : MachineState} (h : AtCpuProve b tb cell off (callMem tb M t) x st) (hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) :
    Eventually (step1 Host.exe) (fun st ↦ AtPublishedEntry Block b tb cell off (callMem tb M t) x st ∨
      ∃ σ program bl m y es, AtProve b tb cell off (callMem tb M t) x σ program bl m ∧ (∃ m1, SerialRun x program m1 y es) ∧
        Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
        (AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ∧
        InOnceOf W (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) x
          (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb M t m.dmem) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st) st := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  obtain rfl := I.cellEq
  obtain ⟨hpc, σ, program, bl, A, hs, hld, hb⟩ := h
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have once := once_inside_of (G := fun st ↦ AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
    (fun st h ↦ h.elim (fun h ↦ hW st (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1)) fun h ↦ h.elim (·.ends.elim (hEt st) (hEp st)) fun h ↦ hW st (joinStop_ok.1 _ h.1))
    (once_ends hW hEt hEp (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ (fun _ ↦ hN))
  exact (untie hr ((publish_to_execution hcp hcw hs A.shared hb once hlib.1 (by omega) (by omega)).mono fun _ h ↦ h.symm)).mono fun _ ⟨h, _⟩ ↦ h.symm.imp
    (fun ⟨C, P, hP, hC, e1, e2⟩ ↦ ⟨σ, program, bl, m, m1, y, es, P, C, A, hld, hser, hP, hC, e1, e2⟩)
    fun ⟨h, hi⟩ ↦ ⟨σ, program, bl, m, y, es, A, ⟨m1, hser⟩, hr, h, hi⟩

/-- **From `start`'s return to `cpu::prove`'s call**, or to Prove's return with an error of the input. -/
theorem cpu_prove_of_started {So : Nat}
    -- The placed code.
    (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks.
    (B : ProveLibrary b.rt b.S Sw So tb cell off)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    Eventually (step1 Host.exe) (fun st ↦ AtCpuProve b tb cell off (callMem tb M t) x st ∨ ReturnK C₀ b tb x st) r := by
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  have b1 := B.build
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh B.df hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  refine (started_to_cpu_prove (C := C₀) (G := fun PR' _ ↦ PR' = shimRepr) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp
    I.keys I.inputMapped (fun _ _ _ _ _ _ ↦ ⟨shimRepr, hdrop, rfl, fun _ _ h ↦ h⟩) I.live hlib'.2.2.2.2.2.2.2.2.1 hr).mono fun _ h ↦ h.imp_left fun ⟨hpc, PR', σ, program, bl, a0, a1, a2, a3, a4, a5, a6, a7, a8, _⟩ ↦ ?_
  subst a0
  exact ⟨hpc, σ, program, bl, ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩, publish_start a2 a3 a7 hρ L.path, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3, a4.2⟩

/-- **`leanvm_prover_prove` from its entry to `prove_execution`'s entry with the published run**, or to an end before it (`UpToEntryOf`). The state of the run is that entry itself. -/
theorem prove_to_published_entry_ends {W Et Ep E : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st)
    -- The ends of the two setups.
    (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`, at the call that Prove makes.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E st) shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (UpToEntryOf W Et Ep E C₀ b tb cell off S (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  have b1 := B.build
  have b2 := B.once
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh B.df hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  -- to `cpu::prove`'s entry, which the run meets at its end only
  have start : Eventually (step1 Host.exe) (fun st ↦ (AtCpuProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x st ∨ ReturnK C₀ b tb x st ∨ AllocAbort st ∨ E st) ∧
      RunsBy Host.exe (AtCpuProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ :=
    eventually_runsBy (fun _ ↦ .inl) ((prove_to_cpu_prove_kept (C := C₀) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp hstart L.path
      I.keys I.inputMapped I.live hlib'.2.2.2.2.2.2.2.2.1 hdrop).mono fun _ h ↦ h.imp_left fun ⟨hpc, σ, program, bl, a1, a2, a3, a4, a5, a6, a7, a8⟩ ↦
        ⟨hpc, σ, program, bl, ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩, publish_start a2 a3 a7 hρ L.path, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3, a4.2⟩)
  -- to `prove_execution`'s
  have front : Eventually (step1 Host.exe) (fun st ↦ AtPublishedEntry Block b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x st ∨
      ((ReturnK C₀ b tb x st ∨ AllocAbort st ∨ E st) ∧ RunsBy Host.exe (AtCpuProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ∨
      ∃ σ program bl m y es, AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ program bl m ∧ (∃ m1, SerialRun x program m1 y es) ∧
        Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
        (AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ∧
        InOnceOf W (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) x
          (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb M t m.dmem) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
    refine start.bind fun st ⟨h, hr⟩ ↦ ?_
    rcases h with hc | h
    swap
    · exact .done _ (.inr (.inl ⟨h, hr⟩))
    have hr := hr.mono (R' := fun _ ↦ False) fun _ h ↦ h.elim
    exact (published_entry_of_call hW hEt hEp hN hl hm hcd B hge h1 h2 h3 I hv hex hc hr).mono fun _ h ↦ h.imp_right .inr
  -- the run meets that entry at its end only
  refine (eventually_runsBy (R := AtPublishedEntry Block b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x) (fun _ ↦ .inl) front).mono fun _ ⟨h, hr⟩ ↦ ⟨?_, hr⟩
  exact h.imp_right fun h ↦ h.imp_right fun ⟨σ, program, bl, m, y, es, A, hser, hc, h, hi⟩ ↦ ⟨σ, program, bl, m, y, es, ⟨A, hser, hc, hi, hr⟩, h⟩

/-- **From `prove_execution`'s entry with the published run**, for a run that came there from Prove's entry: to the cuts of the build and its other ends. No premise is on `start`. -/
theorem published_of_entry {W Et Ep : MachineState → Prop}
    -- The ends of the two setups.
    (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (Es : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t) (hv : ProverAsm.Statement.ValidInput x)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    {st : MachineState} (h : AtPublishedEntry Block b tb cell off (callMem tb M t) x st) (hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) :
    Eventually (step1 Host.exe) (PublishedEndOf W Et Ep C₀ b tb cell off cd S (callMem tb M t) x Rp) st := by
  have K := runCode hl hm hcd
  obtain rfl := I.cellEq
  obtain ⟨σ, program, bl, m, m1, y, es, P, C, A, hld, hser, hP, hC, e1, e2⟩ := h
  obtain ⟨mx, pc⟩ := st
  obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hran, hrun⟩ := prove_execution_retained_ends (hN.hole B.df (Nat.le_add_right _ 8) (pool_at_build B)) K L Es B hv (runsProg_of_serial hv A.made hser hex Rp hparts hP (hC _ _ _)) A e1 e2
  obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
  obtain rfl := Except.ok.inj he
  exact hrun.mono fun _ hx ↦ .build A hld hser hP hC hr e1 e2 hx

/-- **`prove_published_or`, where the two setups end in `Et` and `Ep` only** (`hN`). `W`: any set with the stop entries and these ends. -/
theorem prove_published_ends {W Et Ep E : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st)
    -- The ends of the two setups.
    (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (Es : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`, at the call that Prove makes.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ PublishedEndOf W Et Ep C₀ b tb cell off cd S (callMem tb M t) x Rp st ∨
      E st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  refine (prove_to_published_entry_ends (Block := Block) (C₀ := C₀) (S := S) hW hEt hEp hN hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with h | ⟨h | h | h, early⟩ | ⟨σ, program, bl, m, y, es, hin, h⟩
  · exact (published_of_entry (C₀ := C₀) hN hl hm hcd L Es B I hv hex Rp hparts h (hr.mono fun _ h ↦ h.elim)).mono fun _ h ↦ .inl h
  · exact .done _ (.inl (.final h early hr))
  · exact .done _ (.inl (.startup h early hr))
  · exact .done _ (.inr ⟨h, early⟩)
  · exact .done _ (.inl <| h.elim (.claim hin <| .inl ·) (Or.elim · (.setup hin) (.claim hin <| .inr ·)))

/-- **`leanvm_prover_prove` from its entry to `prove_execution`'s entry, with the published run there**; or to an end before it. The state `st` of this run is that entry, or that end. The premises are those
of `prove_published` that are used up to there. In the last case a possible run from the entry comes to `cpu::prove`'s call `m`. -/
theorem prove_to_published_entry_called
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦
      (AtPublishedEntry Block b tb cell off (callMem tb M t) x st ∧ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ∨ ReturnK C₀ b tb x st ∨ AllocAbort st ∨
      ∃ σ m, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
        (SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_published_entry_ends (E := fun _ ↦ False) (Block := Block) (C₀ := C₀) (S := S) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) .wide hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ
    (fun m _ ↦ hstart _ _ _ _ _ m) hex).mono fun _ ⟨h, hr⟩ ↦ h.elim (fun h ↦ .inl ⟨h, hr.mono fun _ h ↦ h.elim⟩) fun h ↦ .inr <| h.elim
      (fun ⟨h, _⟩ ↦ h.elim .inl fun h ↦ h.elim (.inr ∘ .inl) False.elim)
      fun ⟨σ, _, _, m, _, _, hi, h⟩ ↦ .inr (h.imp_right fun h ↦ ⟨σ, m, hi.called, h⟩)

/-- **`leanvm_prover_prove` from its entry to `prove_execution`'s entry, with the published run there**; or to an end before it. The state `st` of this run is that entry, or that end. The premises are those
of `prove_published` that are used up to there. `prove_to_published_entry_called` says more of the last case. -/
theorem prove_to_published_entry
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦
      (AtPublishedEntry Block b tb cell off (callMem tb M t) x st ∧ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ∨ ReturnK C₀ b tb x st ∨ AllocAbort st ∨
      ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_published_entry_called hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex).mono fun _ h ↦
    h.imp_right (Or.imp_right (Or.imp_right fun ⟨σ, m, _, h⟩ ↦ ⟨σ, m, h⟩))

/-- **`prove_published`, where `start` may also stop in `E`**, before `cpu::prove`'s entry. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_published_or {E : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (Es : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`, at the call that Prove makes.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ PublishedEnd C₀ b tb cell off cd S (callMem tb M t) x Rp st ∨
      E st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_published_ends (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) .wide hl hm hp hcd L Es hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **`leanvm_prover_prove` from its entry to `prove_execution`'s entry and the cuts of its build**, for the published run, or to one of the other ends of `PublishedEnd`. -/
theorem prove_published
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
    Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_published_or (E := fun _ ↦ False) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ ↦ hstart _ _ _ _ _ m) hex Rp hparts).mono
    fun _ h ↦ h.resolve_right And.left

/-- **`prove_published` with named ends of the two setups**: a stop inside `TOPOLOGY`'s setup is itself in `Et`, one inside `POOL`'s in `Ep`. An end need not be a stop entry.
`hT`, `hP`: the setups' contracts with these ends, at the library's stack `b.rt.budget`. They are added to the trusted contracts of the library (`B`), not in their place. -/
theorem prove_published_setups {Et Ep : MachineState → Prop}
    -- The two setups with their ends named.
    (hT : ProverAsm.Runtime.Topo.TopologyInitIn Et b.rt b.rt.budget tb) (hP : ProverX64V3Clmul.DispKit.PoolInitIn Ep b.rt b.rt.budget tb off)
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
    Eventually (step1 Host.exe) (PublishedEndOf (fun st ↦ AtStop st ∨ Et st ∨ Ep st) Et Ep C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_published_ends (E := fun _ ↦ False) (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) (setupsEnd_of B.df hT hP) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ ↦ hstart _ _ _ _ _ m) hex Rp hparts).mono
    fun _ h ↦ h.resolve_right And.left

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_published_entry_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_published_entry_called
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_published_entry
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_published_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_published
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_published_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_published_setups
