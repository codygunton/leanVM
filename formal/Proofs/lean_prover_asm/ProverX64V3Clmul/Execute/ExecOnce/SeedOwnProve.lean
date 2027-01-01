module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.SeedAtRunElems
public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwn
public import ProverX64V3Clmul.Execute.ExecOnce.ExecAtCpu
public import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
public import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
public import ProverX64V3Clmul.Shim.StartK.OrStop
public import ProverAsm.Contract.Prove.ProveToOod
import ProverAsm.Contract.Prove.ColdEnv
import ProverAsm.Contract.Prove.Handoff.FromProve
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# From Prove's entry to the interpreter's call in `execute_once`, with the witness's own blocks (x86-64)

- `OwnOnce`: a call of `execute_once` in the run from Prove's entry, with its precondition; the runtime's state and the shared memory are those of `cpu::prove`'s call, and the
  elements' own blocks are live, have no shared byte and are none of the lanes' buffer;
- `prove_to_own`: a legal call of Prove reaches `OwnOnce`, or a return of Prove (`ReturnK`), or a stop of `start`;
- `SeedOwnEnd`: the ends of the run up to the interpreter's call in that call, each at its place: the interpreter's call (`AtSeedOwn`); before any such call of `execute_once`, Prove's
  return or a failed allocation, no capacity overflow (`AllocAbort`); inside the call, before the interpreter's, a failed allocation or a stop of a setup of the pool;
- **`prove_to_seed_own`**: a legal call of Prove reaches one of them. Each premise is one of Prove's entry, as `prove_published` takes them. Those on the replay are not needed.

`resume_unwind` can be a stop only inside a setup, as `SetupStopIn` allows each stop entry there.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock ProgramRepr EntryTypes elemsBlocks)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (planNew)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd eventually_runsBy setupStops_ends)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (startWrites)

@[expose] public section

/-- **A call of `execute_once` at `m`** in the run from Prove's entry `b`, with `So` bytes of stack:

- `made`, `shared`, `runs`: `start` made `program`, and the run reached `cpu::prove`'s call at `m0`, with the shared memory there;
- `start`, `loaded`, `built`: that call's start, the executor's image there, and `isa::g_pow`'s `TABLES` built;
- `pre`: `execute_once`'s precondition at `m`, in the state `σ0` of the runtime and with the shared memory of `cpu::prove`'s call;
- `own`: the elements' own blocks;
- `reach`: the run from `cpu::prove`'s call reached `execute_once` at `m`. -/
structure OwnOnce [CallShape] [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off So : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (bl0 : List HeapBlock) (σ0 : RtState) (m0 : MachineData) (bl : List HeapBlock) (seg : Bool) (m : MachineData) : Prop where
  made : ProverX64V3Clmul.Shim.StartProgram x program
  shared : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) b.S σ0 program bl0 m0
  runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m0, Kraken.label! cpuProveLabel⟩
  start : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0
  loaded : ExecLoaded (fun q ↦ callMine b.S m0 q ∨ HeldMem σ0 (Hm m0.dmem) q) σ0 m0 tb off
  built : TablesBuilt m0.dmem
  pre : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine b.S m0 q ∨ HeldMem σ0 (Hm m0.dmem) q) σ0 m0 callRepr b.rt So σ0 (Hm m0.dmem) x program bl seg m
  own : ∀ b ∈ elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length, b ∈ σ0.live ∧ ¬ Meets (Hm m0.dmem) b ∧ b ∉ onceBuf m
  reach : Runs Host.exe ⟨m0, Kraken.label! cpuProveLabel⟩ ⟨m, Kraken.label! executeOnceLabel⟩

/-- **The state `st` is at such a call of `execute_once`.** -/
def AtOwnOnce [CallShape] [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off So : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop :=
  st.pc = Kraken.label! executeOnceLabel ∧ ∃ program bl0 σ0 m0 bl seg, OwnOnce b tb off So Hm x program bl0 σ0 m0 bl seg st.data

/-- **The interpreter's call at `st`** for the call of `execute_once` at `m`, with the pool `P` that memory shows at `m`: `EndAt`, and `TABLES` as at `m`. -/
def SeedOf [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (σ0 : RtState) (m0 : MachineData) (seg : Bool) (m : MachineData) (P : PoolSt) (st : MachineState) : Prop :=
  ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
    (GPowTablesAt r st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
      ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ ProverAsm.Statement.TranscriptTier.InRegions (gPowBlocks m.dmem) q → st.data.dmem.get? q = m.dmem.get? q) ∧
    EndAt b.rt (callOf b.rt (S + segRunFrame) σ0 program m) (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
      (DispatchWr σ0 tb P m.dmem T)
      (CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0
        (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem σ0 (Hm m0.dmem) m (· ∈ onceBuf m)) S T r t st.data)
      S T k ke ks seg r t st

/-- **The interpreter's call in that call of `execute_once`**: `OwnOnce` at `m`, the pool `P` that memory shows there, the run from `m` to `st`, and `SeedOf` at `st`. -/
def AtSeedOwn [CallShape] [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (st : MachineState) : Prop :=
  ∃ (program : ProverAsm.Model.Shim.Program) (bl0 : List HeapBlock) (σ0 : RtState) (m0 : MachineData) (bl : List HeapBlock) (seg : Bool) (m : MachineData) (P : PoolSt),
    OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl seg m ∧ P.At σ0 tb (tb + addrOf workerIdDtpoffLabel) off m.dmem ∧
    Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ st ∧ SeedOf b tb off S k ks ke Hm x program σ0 m0 seg m P st

/-- **The ends of the run** from Prove's entry `b` up to the interpreter's call in `execute_once`:

- `seed`: the interpreter's call, in the call of `execute_once` that this run reached;
- `final`: Prove returned, and up to there this run met no call of `execute_once` with `OwnOnce`;
- `startup`: a failed allocation of `start`, no capacity overflow (`AllocAbort`), and up to there this run met no such call;
- `inside`: this run reached such a call at `m` and `st` from `m`, and met no interpreter's call (`SeedOf`) in between, for the pool `P` or any other that memory shows at `m`. `st` is a
  failed allocation, no capacity overflow (`AllocAbort`), or a stop of a setup of the pool that this run calls. The latter only if there is no pool at Prove's entry. -/
inductive SeedOwnEndOf [CallShape] [Host] (Et Ep : MachineState → Prop) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop
  | seed (at_ : AtSeedOwn b tb off S k ks ke Hm x st)
  | final (end_ : ReturnK C₀ b tb x st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | startup (stop : AllocAbort st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | inside {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {seg : Bool} {m : MachineData} {P : PoolSt}
      (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl seg m)
      (pool : P.At σ0 tb (tb + addrOf workerIdDtpoffLabel) off m.dmem)
      (early : RunsBy Host.exe (fun s ↦ ∃ P' : PoolSt, P'.At σ0 tb (tb + addrOf workerIdDtpoffLabel) off m.dmem ∧ SeedOf b tb off S k ks ke Hm x program σ0 m0 seg m P' s) ⟨m, Kraken.label! executeOnceLabel⟩ st)
      (stop : AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **`SeedOwnEndOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev SeedOwnEnd [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop :=
  SeedOwnEndOf (TopologyInitEnd AtStop) (PoolStops b tb off) C₀ b tb off S k ks ke Hm x st

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S So Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **`leanvm_prover_prove` from its entry to a call of `execute_once`**, with its precondition and the witness's own blocks; or to Prove's
return, or to a stop `Sp` of this run's one call of `start`. -/
theorem prove_to_own {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks.
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds Sp shimRepr b tb x R) :
    Eventually (step1 Host.exe) (fun st ↦ AtOwnOnce b tb off So (callMem tb M t) x st ∨ ReturnK C₀ b tb x st ∨ Sp st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨-, -, c3⟩ := execCode_of_listPlaced hl
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := ProverAsm.Contract.Prove.Handoff.isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := ProverAsm.Contract.Prove.Handoff.isa_placed hl 19 rfl
  have hdrop := fun PR ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) PR hkd hkh hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  -- `start` returns the witness in blocks that `owned` names
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (prove_to_cpu_prove_in (C := C₀)
    (G := fun PR l ↦ ∃ Lw : List HeapBlock, PR = owned Lw ∧ ∀ c ∈ Lw, c ∈ l) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp hstart L.path
    I.keys I.inputMapped (fun _ _ _ _ h ha ↦ by
      obtain ⟨Lw, h1, h2⟩ := startPost_owned h ha
      exact ⟨owned Lw, hdrop _, ⟨Lw, rfl, h1⟩, h2⟩) I.live hlib'.2.2.2.2.2.2.2.2.1)).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with ⟨hpc, _, σ0, program, bl0, ⟨Lw, rfl, hLw⟩, a1, a2, a3, a4, a5, a6, a7, a8⟩ | h
  swap
  · exact .done _ (.inr h)
  obtain ⟨m0, pc⟩ := st
  obtain rfl : pc = Kraken.label! cpuProveLabel := hpc
  have a2' := cpuPre_owned a2
  have a3' : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t m0.dmem) b.S σ0 program bl0 m0 := { a3 with inputs := inputsOff_owned a3.inputs }
  have hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 := publish_start a2' a3' a7 hρ L.path
  have hld := ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (once_of_prove (V := publishVocab tb off σ0 m0 m0.dmem) (Sc := b.S - 1024) (So := So) hcp hcw hρ a2 ⟨tabled_start hs.shared.1, hs.shared.2⟩ a3.inputs a3.hole
    (fun q hq ↦ a3.live q (.inl hq)) hlib.1 (by omega) (by omega))).mono fun st' ⟨⟨h0, bl, seg, h1⟩, hr'⟩ ↦ .inl ⟨h0, program, bl0, σ0, m0, bl, seg, ?_⟩
  obtain ⟨h2, h3⟩ := h1.own hLw
  obtain ⟨m, pc⟩ := st'
  obtain rfl : pc = _ := h0
  exact ⟨a1, a3', hr, hs, hld, a4.2, h2, h3, hr'⟩

/-- **A pool that is set up at Prove's entry is set up at `cpu::prove`'s call.** -/
theorem OwnOnce.warm [CallShape] {Hm : DataMem → BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 : RtState} {m0 m : MachineData} {seg : Bool}
    (A : OwnOnce b tb off So Hm x program bl0 σ0 m0 bl seg m) (hu : ¬ PoolUninit b.m0.dmem) : ¬ PoolUninit m0.dmem := by
  obtain ⟨M, t, h, -⟩ := vocab_iff.1 A.shared.shared.1
  exact (h.thr.2 hu).2

/-- `EndAt` with less said of the shared memory. -/
private theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.EndAt.share {rt : Runtime} {c : Call} {plan : ProverAsm.Model.Execute.Plan} {pr : LeanIsaProgram}
    {s : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow} {W : BitVec 64 → Prop} {D D' : (BitVec 64 → Prop) → List ProverAsm.Statement.TranscriptTier.Region → Prop} {T : Nat} {seg : Bool}
    {r : RtState} {t : Option Hints.GPowHdr} {st : MachineState} (h : EndAt rt c plan pr s W D S T k ke ks seg r t st) (hD : ∀ R bl, D R bl → D' R bl) :
    EndAt rt c plan pr s W D' S T k ke ks seg r t st := by
  obtain ⟨h1, h2, pb, bl, h3, h4⟩ := h
  refine ⟨h1, h2, pb, bl, h3, ?_⟩
  cases seg with
  | true => exact ⟨h4.1, h4.2.1, h4.2.2.1, hD _ _ h4.2.2.2⟩
  | false => exact h4

/-- **`prove_to_seed_own_ends`, with one more end `E'`**: a state in `E'`, which the premise allows as a stop of `start`. Before it the run did not come to
`AtOwnOnce`. -/
theorem prove_to_seed_own_ends_or {E' : MachineState → Prop} {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ SeedOwnEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x st ∨ E' st ∧ RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨c1, -, -⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, -, ⟨_, hvar⟩, ⟨_, hget⟩⟩ := execFns_of_listPlaced hl hm
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  have run := prove_to_own (C₀ := C₀) hl hm hp hcd L hlk hxo B I hMx hρ (Sp := fun st ↦ AllocAbort st ∨ E' st) hstart
  obtain rfl := I.cellEq
  have hlock : (envLockLabel, 12) ∈ proveImageAll.statics := by decide +kernel
  have hnw : NoWrap (addrOf envLockLabel) 12 := (I.image.imageLink L.path).link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hlock, rfl⟩))
  have henv : EnvLookupSite b.rt (S + segRunFrame) off := .of_getenv hvar hget hge hlib0.1 (by omega) hnw
  refine (eventually_runsBy (R := AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) (fun _ h ↦ .inl h) run).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with ⟨hpc, program, bl0, σ0, m0, bl, seg, A⟩ | h | h
  rotate_left
  · exact .done _ (.inl (.final h hr))
  · exact .done _ (h.elim (fun h ↦ .inl (.startup h hr)) fun h ↦ .inr ⟨h, hr⟩)
  suffices h : Eventually (step1 Host.exe) (SeedOwnEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x) st from h.mono fun _ ↦ .inl
  obtain ⟨m, pc⟩ := st
  have hk : Kraken.label! executeOnceLabel = Host.addrOf k := hpl.label (j := 0) rfl
  obtain rfl : pc = Kraken.label! executeOnceLabel := hpc
  have hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! executeOnceLabel⟩ := hr.mono fun _ h ↦ h.elim
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have hs : PublishStart (b.rt.withBudget b.rt.budget) tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 := A.start
  let G (st : MachineState) : Prop := AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st
  obtain ⟨P, hP, seed⟩ := seed_at_run_elems (rt := b.rt) (Sl := b.rt.budget) (S := S) (Cs := AllocAbort)
    (Stp := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hpl hks hke c1 hs A.loaded A.built A.made hv
    hser.frame B.contracts B.df henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok
    ⟨fun _ h ↦ .inl (.inl h), fun hu ↦ setupStops_ends hN (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨Classical.byContradiction fun hn ↦ A.warm hn hu, h⟩⟩ A.pre A.own
  rw [← hk] at seed
  refine (eventually_runsBy (R := fun s ↦ ∃ P' : PoolSt, P'.At σ0 tb (tb + addrOf workerIdDtpoffLabel) off m.dmem ∧ SeedOf b tb off S k ks ke (callMem tb M t) x program σ0 m0 seg m P' s)
    (fun _ h ↦ .inr h) (seed.mono fun _ h ↦ h.imp_right fun ⟨T, r, t, h1, h2⟩ ↦ ⟨P, hP, T, r, t, h1, h2.share fun _ _ h ↦ h.1⟩)).mono fun st' ⟨h, hr'⟩ ↦ ?_
  have hrs : Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ st' := hr'.mono fun _ h ↦ h.elim
  rcases h with h | ⟨P', hP', h⟩
  · exact .inside A hP hr' (h.resolve_right fun hn ↦ hn (hr.trans hrs))
  · exact .seed ⟨program, bl0, σ0, m0, bl, seg, m, P', A, hP', hrs, h⟩

/-- **`prove_to_seed_own`, where the two setups end in `Et` and `Ep` only** (`hN`). -/
theorem prove_to_seed_own_ends {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SeedOwnEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_seed_own_ends_or (E' := fun _ ↦ False) (C₀ := C₀) hN hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m h hm ↦ (hstart m h hm).mono fun _ ↦ Or.imp_right .inl) hex).mono
    fun _ h ↦ h.resolve_right (·.1)

/-- **`leanvm_prover_prove` from its entry to the interpreter's call in `execute_once`**, or to one of the other ends of `SeedOwnEnd`. No premise is on a
state past Prove's entry. -/
theorem prove_to_seed_own
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SeedOwnEnd C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_to_seed_own_ends .wide hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex

end

#guard_axioms prove_to_own
#guard_axioms OwnOnce.warm
#guard_axioms prove_to_seed_own_ends_or
#guard_axioms prove_to_seed_own_ends
#guard_axioms prove_to_seed_own

end ProverX64V3Clmul.Execute.ExecOnce
