module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwnProve
public import ProverX64V3Clmul.Execute.ExecOnce.TightKit
public import ProverX64V3Clmul.Execute.SegRun.Top.OnceCallees
public import ProverX64V3Clmul.Execute.SegRun.Top.SegCuts
public import ProverX64V3Clmul.Shim.StartK.OrStop
import ProverAsm.Contract.Prove.SegSerial
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
import ProverX64V3Clmul.Execute.ExecOnce.TightShare
import ProverX64V3Clmul.Execute.SegRun.Top.PoolShare
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# The cuts of `segments::run` in the run from Prove's entry (x86-64)

- `RunCall`: a call of `segments::run` that the call of `execute_once` at `m` makes, at the seed of the program's run;
- `seed_heap`: `execute_once` to the interpreter's call, whose precondition holds for each write set of heap bytes;
- `call_tight`: the call, with the pool there; `call_cuts`: from such a call to the first dispatch, with its cuts (`DispatchCuts`);
- **`prove_to_segcuts`**: a legal call of Prove reaches one of the ends of `SegCutEnd`. The premises are those of `prove_to_seed_own`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_laws callRepr_name)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes shimRepr_name)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (Plan WalkState planNew maxCells)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.Commit.X64 (PoolReady)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStops SetupStopIn SetupStopOf SetupsEnd eventually_runsBy setupStops_ends)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch DispatchCuts segRun_cuts cuts_of_launch loopBy_seed pool_of_call joinLib_of_contracts workerPlaced_of_codes gpowNew_of_contracts)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop allocAbort_ok)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy ShortBy CallLib LaunchLib lib_of_entry)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel WitnessIn)
open ProverX64V3Clmul.Shim.StartK (startWrites)

@[expose] public section

/-- **A call `c` of `segments::run`** that the call of `execute_once` at `m` makes: the runtime `rt`, `S` bytes of stack, the plan of `program`, the seed of its run, and the call's
precondition, with an environment that writes only what a dispatch writes of the pool there. -/
structure RunCall [Host] (rt : Runtime) (tb : BitVec 64) (off S ks : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) :
    Prop where
  k : c.k = ks
  rt : c.rt = rt
  stack : c.S = S
  tls : c.σ0.tls 0 = tb
  plan : c.plan = (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
  prog : c.prog = x.prog
  seed : c.x0 = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1
  emits : c.es0 = []
  pre : SegRun.Top.Leave.StartPre c
  layout : SegRun.Top.Layout c
  /-- The callees' contracts at this call, for a claim's stack `Sc`: what each pass takes (`cuts_of_ready`, `segRun_libs`). -/
  libs : ∃ Sc, CallLib c tb (tb + addrOf workerIdDtpoffLabel) off (Sc + SegRun.workerFrame) ∧ LaunchLib c off Sc
  runs : Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ ⟨c.m0, Host.addrOf c.k⟩

/-- **`RunCall`, and few shared reads**: the kit is without names, its reads `R` are some of those of `execute_once`'s call, and no `2 ^ 59` consecutive bytes are all in `R`. -/
def RunCallTight [WalkMem.SitesLaw] [Host] (rt : Runtime) (tb : BitVec 64) (off S ks : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) : Prop :=
  RunCall rt tb off S ks x program m c ∧ ∃ R, c.K = tightKit R ∧ SegWalk.NoLong R

/-- **At the call of `walk::<Mem>`** in the call of `execute_once` at `m`, without segments, in the runtime's state `σ0`: the arguments, the return address (directive 1250), and
`walk::<Mem>`'s precondition at the seed of the program's run (`EndAtOf`), the witness read in blocks `wb` that hold it. -/
def SerialSeed [CallShape] [Host] (rt : Runtime) (S k ks ke : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState) (m : MachineData) (st : MachineState) : Prop :=
  ∃ (wb : List HeapBlock) (T : Nat) (r : RtState) (t : Option Hints.GPowHdr), WitnessIn callRepr m.dmem (reg m .rdx).toNat program.decoded.witness wb ∧
    EndAtOf rt (callOf rt (S + segRunFrame) σ0 program m) wb (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
      (fun _ ↦ False) (fun _ _ ↦ True) S T k ke ks false r t st

/-- **The call of `execute_once` at `m` has come to one of its three ends here**, at `st`: at the call of `walk::<Mem>`, without segments; or in the call `c` of `segments::run`, at its
epilogue, or at the launch of a dispatch. The third has no clause on what comes after the launch: each launch has its cuts (`cuts_of_launch`). -/
def PastSeed [CallShape] [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState) (seg : Bool)
    (m : MachineData) (st : MachineState) : Prop :=
  (seg = false ∧ SerialSeed b.rt S k ks ke x program σ0 m st) ∨ (seg = true ∧ ∃ c, RunCall b.rt tb off S ks x program m c ∧ Runs Host.exe ⟨c.m0, Host.addrOf c.k⟩ st ∧
    (AtRet c st ∨ ∃ s t yp p n, LoopBy s ∧ AtLaunch c s t yp p n st))

/-- **`PastSeed`, the call with few shared reads** (`RunCallTight`). -/
def PastSeedTight [CallShape] [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState) (seg : Bool)
    (m : MachineData) (st : MachineState) : Prop :=
  (seg = false ∧ SerialSeed b.rt S k ks ke x program σ0 m st) ∨ (seg = true ∧ ∃ c, RunCallTight b.rt tb off S ks x program m c ∧ Runs Host.exe ⟨c.m0, Host.addrOf c.k⟩ st ∧
    (AtRet c st ∨ ∃ s t yp p n, LoopBy s ∧ AtLaunch c s t yp p n st))

/-- **The ends of the run** from Prove's entry `b`, for each call of `execute_once` that it reaches:

- `cuts`: at the launch (2006) of the first dispatch of `segments::run`, the pass from `s`, with the cuts after it. The stops after the launch: those of a claim (`JoinStop`: a
  failed allocation, a capacity overflow, or a claim's panic raised again), or a stop that a run from the entry reaches inside a setup;
- `none`: `segments::run` is at its epilogue (that no launch came before is not said); `serial`: `execute_once` was called without segments, and is at the call of `walk::<Mem>`, with its
  precondition (`SerialSeed`);
In these three, `first`: a run from `m` to `st` meets none of the three states (`PastSeed`) before `st`.

- `inside`: a run from the entry reaches such a call at `m`, and one from `m` to `st` meets none of the three states above (`PastSeed`) before `st`: a failed allocation (RDI not `0`), or a stop inside a setup, with
  no pool at Prove's entry;
- `final`: Prove returned with an error of the input or no value; `startup`: a failed allocation (RDI not `0`). In both, a run from the entry to `st` meets no call of `execute_once` (`AtOwnOnce`) before `st`. -/
inductive SegCutEndOf [CallShape] [Host] (Et Ep : MachineState → Prop) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : Input) (st : MachineState) : Prop
  | cuts {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {m : MachineData} {c : SegRun.Top.Ctx}
      {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m)
      (at_ : RunCall b.rt tb off S ks x program m c) (runs : Runs Host.exe ⟨c.m0, Host.addrOf c.k⟩ st) (bounds : LoopBy s)
      (first : RunsBy Host.exe (PastSeed b tb off S k ks ke x program σ0 true m) ⟨m, Kraken.label! executeOnceLabel⟩ st)
      (cuts : DispatchCuts (fun st ↦ JoinStop st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) off c s t yp p n st)
  | none {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {m : MachineData} {c : SegRun.Top.Ctx}
      (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m) (at_ : RunCall b.rt tb off S ks x program m c)
      (runs : Runs Host.exe ⟨c.m0, Host.addrOf c.k⟩ st)
      (first : RunsBy Host.exe (PastSeed b tb off S k ks ke x program σ0 true m) ⟨m, Kraken.label! executeOnceLabel⟩ st) (ret : AtRet c st)
  | serial {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {m : MachineData}
      (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl false m)
      (first : RunsBy Host.exe (PastSeed b tb off S k ks ke x program σ0 false m) ⟨m, Kraken.label! executeOnceLabel⟩ st)
      (at_ : SerialSeed b.rt S k ks ke x program σ0 m st)
  | inside {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {seg : Bool} {m : MachineData}
      (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl seg m)
      (early : RunsBy Host.exe (PastSeed b tb off S k ks ke x program σ0 seg m) ⟨m, Kraken.label! executeOnceLabel⟩ st)
      (stop : AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)
  | final (end_ : ReturnK C₀ b tb x st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | startup (stop : AllocAbort st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **`SegCutEndOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev SegCutEnd [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : Input) (st : MachineState) : Prop :=
  SegCutEndOf (TopologyInitEnd AtStop) (PoolStops b tb off) C₀ b tb off S k ks ke Hm x st

end

public section

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {ρ : Nat} {σ0 : RtState}
  {H0 : BitVec 64 → Prop} {m0 : MachineData}

/-- **`seed_at_run` before its last step**: the interpreter's precondition holds for each write set of heap bytes (`HeapByte`), not only for those of the pool at `m`. So it holds for the
write set of a pool that `Plan::new` set up on the way. -/
theorem seed_heap [CallShape] {Sl Sw Sc k ks ke : Nat} {seg : Bool} {Stp Cs : MachineState → Prop} (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hke : Placed ExecuteMem.code ke) (hcode : OnceCode)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hb : TablesBuilt m0.dmem) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hmf : program.decoded.mainFrame < maxCells)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : PlanJob.StartStops AllocAbort Stp (rt.withBudget Sl) tb off m0)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl seg m) :
    ∃ G : BitVec 64 → Prop, (∀ q, G q → HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 q) ∧
      ∃ wb : List HeapBlock, WitnessIn callRepr m.dmem (reg m .rdx).toNat program.decoded.witness wb ∧
      Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
        EndAtOf (rt.withBudget Sl) (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) wb
          (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
          x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
          (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
          (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 G S T r t st.data R bl ∧
            TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) S T k ke ks seg r t st)
        ⟨m, Host.addrOf k⟩ := by
  obtain ⟨wb, hw, hwl⟩ := h.witness
  have hTa := h.tabled hb
  have hws : ∀ V w, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) → WitSrc wb w program.decoded.witness
      (witWe (onceCall V (rt.withBudget Sl) (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })) := fun V w keep ↦
    witSrc_in (c := onceCall V (rt.withBudget Sl) (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (fun b hb ↦ (h.rt.2.2.1.2.2 b (hwl b hb).1).2.2.2.2.2) fun d' hd' ↦ hw d' fun b hb i hi ↦ (hd' b hb i hi).trans (keep _ fun hx ↦
        (hwl b hb).2.1 ((heldMem_held h.rt.2.2.1 (hwl b hb).1).1 ⟨_, hx, inRange_offset hi⟩))
  have hR := hRC.withBudget
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have e5 : (rt.withBudget Sl).budget = Sl := rfl
  have e6 : onceCallRoom = 1584 := rfl
  obtain ⟨-, -, -, -, -, hbc, -, -, -, -, -, -, -, -, -, -, topo, pool, -⟩ := id hR.1
  have drain := hR.2.1 (Sc + SegRun.workerFrame) (by omega) h2
  have lone := ProverX64V3Clmul.Execute.loneLib_of_contracts hRC hdk.bcmp
  have hl := loaded.image
  have hroom : (rt.withBudget Sl).budget + onceCallRoom ≤ S + segRunFrame := by omega
  have roomS : Sl ≤ Sl ∧ Sl + 8 ≤ S + segRunFrame := by omega
  have roomD : Sc + SegRun.workerFrame + drainFrame ≤ S + segRunFrame := by omega
  obtain ⟨hI, hX⟩ := call_image hs hl h
  have h : ExecuteOncePre (onceVocab tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem).whole (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr
      (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H x program bl seg m := { h with shared := ⟨tabled_start h.shared.1.1, h.shared.2⟩ }
  -- a live block has no byte of the call's stack and of the lanes' `Vec`
  have live : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m (S + segRunFrame + frameSize) q ∨ InRange (reg m .r9) 24 q) := fun b hb q hq hx ↦
    h.notSrc q hx (h.run.1.live b hb q hq)
  have hlive := stackOff_of_bytes h.rt fun q hq b hb hx ↦ live b hb q hx (.inl hq)
  have hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24 := fun b hb ↦ by
    obtain ⟨-, hn, -, -, hb0, -⟩ := h.rt.2.2.1.2.2 b hb
    exact Fragment.apart_of_disjoint hb0 (by decide) hn (h.objs (reg m .r9, 24) (by simp [onceWr])).2.1 fun q hq hs ↦ live b hb q hq (.inr hs)
  obtain ⟨s1, s2, s3, s4, s5⟩ := hl.site _ _ _ _ _ _ _ _ _ _ (h.preVocab hX) hI
  have hnm : (program.decoded.witness.map (·.1)).Nodup := by
    obtain ⟨-, -, hwit, -⟩ := hsp.context hv
    rw [hwit]
    exact hv.2.2.2.2
  refine ⟨_, fun q hq ↦ entryWr_heap h hq, wb, hw, (seed_end_of hpl hke hks h hsp hv hl.once hl.loop hl.seg hlive hvec hwl hws hmf hnm hTa hset hcs hst
    ⟨s1, s2, s3, s4, s5, roomS, roomS, topo, pool, ⟨hdk.withBudget.topology, hdk.withBudget.pool⟩, roomD, by omega, drain, lone, once_claim hcode (by omega) hca⟩ hX
    (fun q hq ↦ own_image hs.image.loader.scratch hq) hI (once_format hcode lone hroom) (once_errNew hcode lone hroom) (lone.tls.up (by omega))
    (once_lib hcode lone hdk.bcmp hroom) hl.errno
    (fun w _ h2 ↦ envLookup_call henv (entry_of_shared h2 hsp hv hl.once callRepr_laws callRepr_name).1 h2 hs.image hl.fixed loaded.key)
    (fun q hq hf ↦ hl.fixed q hf (h.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩)))).mono fun st a ↦ a.imp_right fun ⟨T, r, t, _, he⟩ ↦ ⟨T, r, t, he⟩⟩

/-- **The pool at the call of `segments::run`**, for `ready_start`: what a dispatch writes is the bytes of the pool that is there, or with no pool those of the setup and of the pool that it makes. -/
theorem poolCall_entry {c : SegRun.Top.Ctx} {cell : BitVec 64} {off Sd : Nat} (h : SegRun.Top.PoolCall c cell off Sd) :
    (∃ P l, PoolReady c.σ0 c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ c.m0.dmem ∧ P.tbs 0 = c.σ0.tls 0 ∧ P.off = off ∧ P.cell = cell ∧ ∀ q, c.E.writes c.m0 q → SegRun.Top.WarmW c P l q) ∨
      ∃ (J : Image) (line : BitVec 64 × Nat), SegRun.Top.ColdSite J c c.σ0 (c.σ0.tls 0) off line c.m0.dmem ∧ ∀ q, c.E.writes c.m0 q → SegRun.Top.ColdW c line q := by
  rcases h with ⟨P, l, A, h0, h1, h2, -, hw⟩ | ⟨line, C, -, hw⟩
  · refine .inl ⟨P, l, A.ready, h0, h1, h2, fun q hq ↦ ?_⟩
    rcases (hw q).1 hq with h | h | h | ⟨b, hb, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨h.1, .inl h⟩)
    · exact .inr (.inl ⟨h.1, .inr h.2⟩)
    · obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
      refine .inr (.inr ⟨i, List.mem_range.1 hi, ?_⟩)
      rcases List.mem_cons.1 hb with rfl | hb
      · exact .inl h
      · rw [List.mem_singleton.1 hb] at h
        exact .inr h
  · refine .inr ⟨_, line, C, fun q hq ↦ ?_⟩
    rcases (hw q).1 hq with h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · rw [scratchCell_obj C.cold.loader.scratch] at h
      exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))

/-- **The call of `segments::run` at `st`**, with few shared reads, and the pool there. `h`: the interpreter's precondition there (`seed_heap`). A dispatch may write `POOL` only if it was not set up at `cpu::prove`'s call. -/
theorem call_tight [WalkMem.SitesLaw] {Sl Sw Sc k ks ke T : Nat} {G Z : BitVec 64 → Prop} {wb : List Region} {m m2 : MachineData} {σ r : RtState}
    {t : Option Hints.GPowHdr} {st : MachineState} {σ2 : RtState}
    (hks : Placed SegmentsRun.code ks) (hcode : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced) (loaded : ExecLoaded Z σ2 m2 tb off)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hG : ∀ q, G q → HeapByte Z σ2 m2 q)
    (hr : Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ st)
    (h : EndAtOf (rt.withBudget Sl) (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) wb
      (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
      (HeapByte Z σ2 m2)
      (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 G S T r t st.data R bl ∧
        TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) S T k ke ks true r t st) :
    ∃ c, RunCallTight (rt.withBudget Sl) tb off S ks x program m c ∧ st = ⟨c.m0, Host.addrOf c.k⟩ ∧ (c.E.writes c.m0 (addrOf poolLabel) → PoolUninit m0.dmem) ∧
      SegRun.Top.PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem := by
  obtain ⟨-, hnw, pb, bl', -, hpc, -, hP, hC, R', hTi⟩ := h
  let e0 : SegRun.Top.Ctx :=
    { K := tightKit R', KSreads := R', KSentries := fun _ _ _ ↦ True, E := topoEnv fun _ ↦ False, rt := rt.withBudget Sl, S := S, σ0 := r,
      plan := (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1, prog := x.prog, threads := T,
      x0 := seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1,
      es0 := [], bl0 := bl', tb0 := t, m0 := st.data, k := ks }
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : drainFrame = 128 := rfl
  obtain ⟨W, -, hst, hcall, hpool, hro, hrd, ht, hfit⟩ := pool_of_call (c := e0) (Sd := 0) (hC.sub hTi.sub) (fun W hW ↦ (hP W hW).tight hTi) hG (by show 0 + drainFrame + 232 ≤ S + _; omega)
  have hR := hRC.withBudget
  have hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
    intro q hq
    simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact loaded.align (by decide +kernel)
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  have hS : Sl + 3344 ≤ S := by omega
  have hS' : Sl ≤ S := by omega
  have B : SegRun.Top.Serial.Lib (e0.withW W) := lib_of_entry (.inl hks) hst (fun _ hq ↦ hq) hnw hC.here.noWrap.1 hal hR.1 hS'
  have J := joinLib_of_contracts B hR hcode hx hdk.bcmp hS
  have w : WalkMem.WalkMemSpecIn (e0.withW W).K (e0.withW W).rt (e0.withW W).S := WalkMem.walkMem_placed (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hR hal' (by
      rw [List.map_map]
      exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
      exact hcode.walk b hb) hS
  have L : CallLib (e0.withW W) tb (tb + addrOf workerIdDtpoffLabel) off (Sc + SegRun.workerFrame) := .of_contracts hks J w hR hcode.merge (hcode.finish hx)
    (hcode _ (by simp only [SegRun.Top.segRunCode, List.mem_append, List.mem_cons, true_or, or_true])) hdk.bcmp (by show Sl + 1008 ≤ S + _; omega) (by omega) h2 (by omega) h3 ht hfit hro hrd
  have F : LaunchLib (e0.withW W) off Sc := .of_contracts hR hdk.withBudget.pool ht
    (hcode _ (by simp only [SegRun.Top.segRunCode, List.mem_append, List.mem_cons, true_or, or_true])) loaded.tableAt J.counts.own (gpowNew_of_contracts hR hcode hS)
    (workerPlaced_of_codes hcode hx hal') h1 h2 h3 ⟨W, rfl⟩
  have hcold : (e0.withW W).E.writes (e0.withW W).m0 (addrOf poolLabel) → PoolUninit m0.dmem := by
    obtain ⟨H, hR, -⟩ := hC.pool
    have hI := hC.here
    rw [← ht] at hR hI
    exact SegRun.Top.writes_pool_cold (e := e0.withW W) hR hI proveImage_statics (poolCall_entry (ht ▸ hcall))
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = Host.addrOf ks := hpc
  exact ⟨e0.withW W, ⟨⟨rfl, rfl, rfl, ht, rfl, rfl, rfl, rfl, hst, B.layout, ⟨Sc, L, F⟩, hr⟩, R', rfl, hTi.few⟩, rfl, hcold, hpool⟩

/-- **From the call of `segments::run` at `st` to its first dispatch, with its cuts.** `j2`: the stops of the two setups, asked only if the pool was not set up at `cpu::prove`'s call. `h`: the interpreter's precondition there (`seed_heap`). The call has few shared reads. -/
theorem call_cuts_tight [WalkMem.SitesLaw] {Stop : MachineState → Prop} {Sl Sw Sc k ks ke T : Nat} {G Z : BitVec 64 → Prop} {wb : List Region} {m m2 : MachineData} {σ r : RtState}
    {t : Option Hints.GPowHdr} {st : MachineState} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} {σ2 : RtState}
    (hks : Placed SegmentsRun.code ks) (hcode : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced) (loaded : ExecLoaded Z σ2 m2 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stop st) (j2 : PoolUninit m0.dmem → SetupStops Stop (rt.withBudget Sl) tb off) (hG : ∀ q, G q → HeapByte Z σ2 m2 q)
    (hr : Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ st)
    (h : EndAtOf (rt.withBudget Sl) (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) wb
      (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
      (HeapByte Z σ2 m2)
      (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 G S T r t st.data R bl ∧
        TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) S T k ke ks true r t st) :
    ∃ c, RunCallTight (rt.withBudget Sl) tb off S ks x program m c ∧ st = ⟨c.m0, Host.addrOf c.k⟩ ∧ (c.E.writes c.m0 (addrOf poolLabel) → PoolUninit m0.dmem) ∧
      Eventually (step1 Host.exe) (fun st ↦ AtRet c st ∨ AllocAbort st ∨ ∃ s t yp p n, LoopBy s ∧ DispatchCuts Stop off c s t yp p n st) st := by
  obtain ⟨c, hc, hst, hcold, hpool⟩ := call_tight hks hcode hx loaded hRC hdk h1 h2 h3 hG hr h
  have C := hc.1
  obtain ⟨Sc', L, F⟩ := C.libs
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  refine ⟨c, hc, hst, hcold, hst ▸ segRun_cuts j1 (fun h ↦ C.rt ▸ (j2 (hcold h)).poolEnds) L F C.pre (C.rt ▸ hRC.withBudget.1) (by rw [C.stack]; omega) hpool (C.seed ▸ loopBy_seed) (C.seed ▸ .start hv hsp) fun e he ↦ ?_⟩
  rw [SegRun.Top.Ctx.Run', C.plan, C.seed, seedState_start hser.start] at he
  exact run_no_error hv hsp hser he


/-- `call_cuts_tight` for the call alone. -/
theorem call_cuts [WalkMem.SitesLaw] {Stop : MachineState → Prop} {Sl Sw Sc k ks ke T : Nat} {G Z : BitVec 64 → Prop} {wb : List Region} {m m2 : MachineData} {σ r : RtState}
    {t : Option Hints.GPowHdr} {st : MachineState} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} {σ2 : RtState}
    (hks : Placed SegmentsRun.code ks) (hcode : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced) (loaded : ExecLoaded Z σ2 m2 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stop st) (j2 : PoolUninit m0.dmem → SetupStops Stop (rt.withBudget Sl) tb off) (hG : ∀ q, G q → HeapByte Z σ2 m2 q)
    (hr : Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ st)
    (h : EndAtOf (rt.withBudget Sl) (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) wb
      (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
      (HeapByte Z σ2 m2)
      (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 G S T r t st.data R bl ∧
        TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) S T k ke ks true r t st) :
    ∃ c, RunCall (rt.withBudget Sl) tb off S ks x program m c ∧ st = ⟨c.m0, Host.addrOf c.k⟩ ∧ (c.E.writes c.m0 (addrOf poolLabel) → PoolUninit m0.dmem) ∧
      Eventually (step1 Host.exe) (fun st ↦ AtRet c st ∨ AllocAbort st ∨ ∃ s t yp p n, LoopBy s ∧ DispatchCuts Stop off c s t yp p n st) st :=
  (call_cuts_tight hks hcode hx loaded hsp hv hser hRC hdk h1 h2 h3 j1 j2 hG hr h).imp fun _ h ↦ ⟨h.1.1, h.2⟩

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **From a call of `execute_once` in the run of a legal call of Prove** to one of its three ends here, with few shared reads (`PastSeedTight`), or to a failed allocation, or a stop inside a
setup, with no pool at Prove's entry. The premises are those of `prove_to_segcuts_ends`. -/
theorem past_of_own {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off) (hl : ListPlaced) (hm : MorePlaced)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb cell off M t) (hv : ValidInput x) (hex : Exec.execute x.prog x.input x.adv = .ok ex) {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock}
    {σ0 : RtState} {m0 m : MachineData} {seg : Bool} (A : OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl seg m)
    (hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! executeOnceLabel⟩) :
    Eventually (step1 Host.exe) (fun st ↦ (AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ∨
      PastSeedTight b tb off S k ks ke x program σ0 seg m st) ⟨m, Kraken.label! executeOnceLabel⟩ := by
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, -, ⟨_, hvar⟩, ⟨_, hget⟩⟩ := execFns_of_listPlaced hl hm
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain rfl := I.cellEq
  have hlock : (envLockLabel, 12) ∈ proveImageAll.statics := by decide +kernel
  have hnw : NoWrap (addrOf envLockLabel) 12 := (I.image.imageLink L.path).link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hlock, rfl⟩))
  have henv : EnvLookupSite b.rt (S + segRunFrame) off := .of_getenv hvar hget hge hlib0.1 (by omega) hnw
  have hk : Kraken.label! executeOnceLabel = Host.addrOf k := hpl.label (j := 0) rfl
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have hs : PublishStart (b.rt.withBudget b.rt.budget) tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 := A.start
  let G (st : MachineState) : Prop := AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st
  obtain ⟨Gw, hGw, wb, hw, seed⟩ := seed_heap (rt := b.rt) (Sl := b.rt.budget) (S := S) (Cs := AllocAbort)
    (Stp := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hpl hks hke c1 hs A.loaded A.built A.made hv
    hser.frame B.contracts B.df henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok
    ⟨fun _ h ↦ .inl (.inl h), fun hu ↦ setupStops_ends hN (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨Classical.byContradiction fun hn ↦ A.warm hn hu, h⟩⟩ A.pre
  rw [← hk] at seed
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) seed).bind fun st' ⟨h, hrs⟩ ↦ ?_
  rcases h with h | ⟨T, r, t', h⟩
  · exact .done _ (.inl (h.resolve_right fun hn ↦ hn (hr.trans hrs)))
  cases seg with
  | false =>
    exact .done _ (.inr (.inl ⟨rfl, wb, T, r, t', hw, h⟩))
  | true =>
    obtain ⟨c, hc, rfl, -, hcut⟩ := call_cuts_tight (rt := b.rt) (Sl := b.rt.budget)
      (Stop := fun st ↦ (JoinStop st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hks c2 c3 A.loaded A.made hv hser
      B.contracts B.df h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ ↦ setupStops_ends hN (fun _ h _ ↦ .inl (.inl h.1)) fun _ h ↦ .inr h) hGw hrs h
    refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) hcut).mono fun st2 ⟨h, hr2⟩ ↦ ?_
    rcases h with h | h | ⟨s, t1, yp, p, n, hb, h⟩
    · exact .inr (.inr ⟨rfl, c, hc, hr2, .inl h⟩)
    · exact .inl (.inl h)
    · exact .inr (.inr ⟨rfl, c, hc, hr2, .inr ⟨s, t1, yp, p, n, hb, h.1⟩⟩)

/-- **`prove_to_segcuts_ends`, with one more end `E'`**: a state in `E'`, which the premise allows as a stop of `start`. Before it the run did not come to
`AtOwnOnce`. -/
theorem prove_to_segcuts_ends_or {E' : MachineState → Prop} {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ SegCutEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x st ∨ E' st ∧ RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have run := prove_to_own (C₀ := C₀) hl hm hp hcd L hlk hxo B I hMx hρ (Sp := fun st ↦ AllocAbort st ∨ E' st) hstart
  obtain rfl := I.cellEq
  refine (eventually_runsBy (R := AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) (fun _ h ↦ .inl h) run).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with ⟨hpc, program, bl0, σ0, m0, bl, seg, A⟩ | h | h
  rotate_left
  · exact .done _ (.inl (.final h hr))
  · exact .done _ (h.elim (fun h ↦ .inl (.startup h hr)) fun h ↦ .inr ⟨h, hr⟩)
  suffices h : Eventually (step1 Host.exe) (SegCutEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x) st from h.mono fun _ ↦ .inl
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = Kraken.label! executeOnceLabel := hpc
  have hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! executeOnceLabel⟩ := hr.mono fun _ h ↦ h.elim
  have whole := (past_of_own hN hl hm hpl hks hke L B hge h1 h2 h3 I hv hex A hr).mono fun st h ↦ h.imp_right fun h : PastSeedTight b tb off S k ks ke x program σ0 seg m st ↦
    (h.imp_right fun ⟨h0, c, hc, h⟩ ↦ ⟨h0, c, hc.1, h⟩ : PastSeed b tb off S k ks ke x program σ0 seg m st)
  refine (eventually_runsBy (R := PastSeed b tb off S k ks ke x program σ0 seg m) (fun _ h ↦ .inr h) whole).mono fun st' ⟨h, hrs⟩ ↦ ?_
  rcases h with h | ⟨rfl, hpc⟩ | ⟨rfl, c, hc, hr2, h | ⟨s, t1, yp, p, n, hb, h⟩⟩
  · exact .inside A hrs h
  · exact .serial A hrs hpc
  · exact .none A hc hr2 hrs h
  · obtain ⟨_, L1, F⟩ := hc.libs
    refine .cuts A hc hr2 hb hrs ((cuts_of_launch (Stop := fun st ↦ (JoinStop st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st)
      (fun _ h ↦ .inl (.inl h)) ?_ L1 F hb h).tied (((A.runs.trans A.reach).trans hc.runs).trans hr2))
    rw [hc.rt]
    exact setupStops_ends hN (fun _ h _ ↦ .inl (.inl h.1)) fun _ h ↦ .inr h

/-- **`prove_to_segcuts`, where the two setups end in `Et` and `Ep` only** (`hN`). -/
theorem prove_to_segcuts_ends {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SegCutEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_segcuts_ends_or (E' := fun _ ↦ False) (C₀ := C₀) hN hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m h hm ↦ (hstart m h hm).mono fun _ ↦ Or.imp_right .inl) hex).mono
    fun _ h ↦ h.resolve_right (·.1)

/-- **`leanvm_prover_prove` from its entry to the first dispatch of `segments::run`, with its cuts**, or to one of the other ends of `SegCutEnd`. The premises are those of
`prove_to_seed_own`. -/
theorem prove_to_segcuts
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (SegCutEnd C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_to_segcuts_ends .wide hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex

end

#guard_axioms seed_heap
#guard_axioms call_cuts
#guard_axioms call_cuts_tight
#guard_axioms past_of_own
#guard_axioms prove_to_segcuts_ends_or
#guard_axioms prove_to_segcuts_ends
#guard_axioms prove_to_segcuts

end ProverX64V3Clmul.Execute.ExecOnce
