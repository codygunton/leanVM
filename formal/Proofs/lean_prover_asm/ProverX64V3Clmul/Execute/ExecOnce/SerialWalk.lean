module

public import ProverX64V3Clmul.Execute.ExecOnce.FirstWalk
public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwnProve
public import ProverX64V3Clmul.Execute.WalkMem.General
public import ProverX64V3Clmul.Shim.StartK.OrStop
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverAsm.Heavy

/-!
# The serial walk at the actual run (x86-64)

`walk::<Mem>`'s contract asks for bounds on the model's state at its start (`WalkIn`). Here they are proved for the states of the run that `leanvm_prover_prove` makes.

- `MarkStop`: the stops that `execute_once` and `segments::run` give a walk: none, the first mark, or a number of entries of the stream of a mark of the plan;
- `walkIn_reached`, `walk_ok_reached`: at each state that the serial run reaches, for such a stop, `WalkIn` holds and the model's walk gives no error;
- **`serial_walk`**: so each call of `walk::<Mem>` from such a state returns with its postcondition, or the process ends at a failed allocation. That the run makes a call is its premise
  (`WalkMemPre` at the state `m`);
- **`prove_to_walk`**: a legal call of Prove reaches the first call of `walk::<Mem>` in `execute_once`, with all of that there (`AtFirstWalk`), or one of the ends of `SeedOwnEnd`
  before it. The walk is `execute_once`'s own, with no stop, if the call has no segments (`seg = false`), and `segments::run`'s, with `Stop::First`, if it has.

"First" is the walk's place in the code: that the run was not at the entry of `walk::<Mem>` before is not stated.

**Open**: that the run reaches the later walks of `segments::run` (`Stop::At`) is not stated here. `serial_walk` is for them too, from their precondition.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (Plan PlanWF Stop WalkState interpMark)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Segments (Walk Reaches execInterp toExecStop walk_walk)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd eventually_runsBy)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (startWrites)

@[expose] public section

/-- The first state of the walk in `execute_once`, for `start`'s program and the public input of `x`. -/
abbrev firstState (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) : WalkState GPow :=
  seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1

/-- **The stops that the executor gives a walk**: none, the first mark, or the stream of a mark of the plan. -/
inductive MarkStop (plan : Plan) : Stop → Prop
  | never : MarkStop plan .never
  | first : MarkStop plan .first
  | at_ {pc pc' q n : Nat} (mark : interpMark plan pc = some q) : MarkStop plan (.at pc' q n)

/-- **The return of a walk** from the entry `m`, with its postcondition, or a failed allocation. -/
def WalkDone [Kraken.Labels] (K : MemWalkKit) (rt : Runtime) (S : Nat) (σ : RtState) (plan : Plan) (prog : LeanIsaProgram) (s : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (stop : Stop) (bl : List Region) (m : MachineData) (st : MachineState) : Prop :=
  AllocAbort st ∨ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ WalkMemPost K rt S σ plan prog s es stop bl m st.data

/-- **The run is at a call of `walk::<Mem>` whose model state `s` is within the bounds**: the precondition; the bounds; the model's walk gives no error; and from here the call returns
with its postcondition, or an allocation fails. -/
structure WalkCall [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) (σ : RtState) (plan : Plan) (prog : LeanIsaProgram) (s : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (stop : Stop) (bl : List Region) (tb : Option Hints.GPowHdr) (st : MachineState) : Prop where
  pre : WalkMemPre K rt S σ plan prog s es stop bl tb st.data
  bounds : WalkIn stop s
  model : ∃ r, ProverAsm.Model.Execute.walk plan stop s.2.2 s.1 s.2.1 = .ok r
  returns : Eventually (step1 Host.exe) (WalkDone K rt S σ plan prog s es stop bl st.data) st

/-- **The first call of `walk::<Mem>`** in the call of `execute_once` with the flag `seg`: `ke`, `ks`, `k` are the places of `walk::<Mem>`, `segments::run` and `execute_once`. With
segments it is `segments::run`'s call, with `Stop::First` and the stack `S`; without, `execute_once`'s, with no stop. -/
def AtFirstWalk [Host] (rt : Runtime) (S k ks ke : Nat) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (seg : Bool) (st : MachineState) : Prop :=
  st.pc = Host.addrOf ke ∧ retOf st.data = Host.addrOf (if seg then ks + 56 else k + 1250) ∧ ∃ (K : MemWalkKit) (σ : RtState) (bl : List Region) (t : Option Hints.GPowHdr),
    K.Held = rowsHeld.Held ∧ WalkCall K rt (if seg then S else S + 2448) σ (onePlan program) x.prog (firstState x program) [] (if seg then .first else .never) bl t st

/-- **The ends of the run** from Prove's entry `b` up to the first call of `walk::<Mem>`:

- `walk`: that call, in the call of `execute_once` at `m` that this run reached (`AtFirstWalk`);
- `final`, `startup`, `inside`: those of `SeedOwnEnd`, each before the interpreter's call. From there to the walk there is no stop. -/
inductive FirstWalkEndOf [CallShape] [Host] (Et Ep : MachineState → Prop) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop
  | walk {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {seg : Bool} {m : MachineData}
      (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl seg m) (runs : Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ st)
      (at_ : AtFirstWalk b.rt S k ks ke x program seg st)
  | final (end_ : ReturnK C₀ b tb x st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | startup (stop : AllocAbort st)
      (early : RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | inside {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {bl : List HeapBlock} {seg : Bool} {m : MachineData} {P : PoolSt}
      (call : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl seg m)
      (pool : P.At σ0 tb (tb + addrOf workerIdDtpoffLabel) off m.dmem)
      (early : RunsBy Host.exe (fun s ↦ ∃ P' : PoolSt, P'.At σ0 tb (tb + addrOf workerIdDtpoffLabel) off m.dmem ∧ SeedOf b tb off S k ks ke Hm x program σ0 m0 seg m P' s) ⟨m, Kraken.label! executeOnceLabel⟩ st)
      (stop : AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **`FirstWalkEndOf` where the setups' stops are any stop entry**, as the trusted contracts allow. -/
abbrev FirstWalkEnd [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop :=
  FirstWalkEndOf AtStop AtStop C₀ b tb off S k ks ke Hm x st

end

public section

/-! ## The model's state -/

section
variable {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y z : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {stop : Stop} {plan : Plan}

/-- A stop of the executor as the segments' model writes it. -/
private theorem toExecStop_surj : ∀ stop : Stop, ∃ s, toExecStop s = stop
  | .never => ⟨.never, rfl⟩
  | .first => ⟨.first, rfl⟩
  | .at pc q n => ⟨.at pc q n, rfl⟩

/-- **The bounds hold at each state that the serial run reaches from the first one.** `hwf`, `hs`: the plan's marks name streams of the run. -/
theorem walkIn_reached (hr : Reaches (execInterp plan) (firstState x program) z) (hwf : PlanWF plan) (hs : plan.streams.size ≤ z.2.1.streams.size) (h : MarkStop plan stop) :
    WalkIn stop z := by
  have hz := seed_sizes.reaches hr
  cases h with
  | never => exact ⟨nofun, hz⟩
  | first => exact .first hz
  | at_ hm => exact .at_mark hwf hs hm hz

/-- **The model's walk from such a state gives no error**, to any stop, where the serial run ends well. -/
theorem walk_ok_reached (hser : SerialRun x program m1 y es) (hr : Reaches (execInterp (onePlan program)) (firstState x program) z) (stop : Stop) :
    ∃ r, ProverAsm.Model.Execute.walk (onePlan program) stop z.2.2 z.1 z.2.1 = .ok r := by
  rcases hw : ProverAsm.Model.Execute.walk (onePlan program) stop z.2.2 z.1 z.2.1 with e | r
  · obtain ⟨s, rfl⟩ := toExecStop_surj stop
    have h := walk_walk (onePlan program) s _ z.2.2 z.1 z.2.1 le_rfl
    rw [hw] at h
    have h : Walk (execInterp (onePlan program)) s z (.error e) := h
    have h1 := hr.walk h.never_of_error
    rw [firstState, seedState_start hser.start] at h1
    exact nomatch h1.det hser.walk
  · exact ⟨r, rfl⟩

end

variable [Host]

/-! ## A call of the walk -/

/-- **`walk::<Mem>` at the actual run**: at its entry with the precondition, from a state `z` that the serial run reaches and to a stop of the executor, the bounds hold, the model's walk
gives no error, and the call returns with its postcondition, or an allocation fails. `W`: the walk's contract, which `walkMem_placed` gives. -/
theorem serial_walk {K : MemWalkKit} {rt : Runtime} {S : Nat} (W : WalkMemSpecIn K rt S) {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    {m1 : ProverAsm.Model.Execute.Mem GPow} {y z : WalkState GPow} {es es' : List ProverAsm.Model.Trace.Emit} (hser : SerialRun x program m1 y es)
    (hr : Reaches (execInterp (onePlan program)) (firstState x program) z) {stop : Stop} (hst : MarkStop (onePlan program) stop) {σ : RtState} {bl : List Region}
    {tb : Option Hints.GPowHdr} {m : MachineData} (hm : WalkMemPre K rt S σ (onePlan program) x.prog z es' stop bl tb m) :
    WalkCall K rt S σ (onePlan program) x.prog z es' stop bl tb ⟨m, Kraken.label! ExecuteMem.entryLabel⟩ := by
  have hin := walkIn_reached hr hm.planWF hm.streamsLen hst
  have hok := walk_ok_reached hser hr stop
  exact ⟨hm, hin, hok, (W σ _ _ z es' stop bl tb hin m hm).mono fun _ h ↦ h.symm.imp_left (·.abort fun ⟨_, he⟩ ↦
    let ⟨_, h⟩ := hok
    nomatch h.symm.trans he)⟩

variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **`prove_to_walk_ends`, with one more end `E'`**: a state in `E'`, which the premise allows as a stop of `start`. Before it the run did not come to
`AtOwnOnce`. -/
theorem prove_to_walk_ends_or {E' : MachineState → Prop} {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
<<<<<<< HEAD
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
=======
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
>>>>>>> bb17f27d8a4946f7ad58e3182ee1549d7420f982
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ FirstWalkEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x st ∨ E' st ∧ RunsBy Host.exe (AtOwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨-, c2, -⟩ := execCode_of_listPlaced hl
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : drainFrame = 128 := rfl
  obtain rfl := I.cellEq
  have le : Kraken.label! ExecuteMem.entryLabel = Host.addrOf ke := hke.label (j := 0) ExecuteMem.entry_at
  refine (prove_to_seed_own_ends_or hN (C₀ := C₀) hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex).bind fun st h ↦ ?_
  rcases h with h | h
  swap
  · exact .done _ (.inr h)
  suffices h : Eventually (step1 Host.exe) (FirstWalkEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x) st from h.mono fun _ ↦ .inl
  cases h with
  | final a1 a2 => exact .done _ (.final a1 a2)
  | startup a1 a2 => exact .done _ (.startup a1 a2)
  | inside a1 a2 a3 a4 => exact .done _ (.inside a1 a2 a3 a4)
  | seed h =>
    obtain ⟨program, bl0, σ0, m0, bl, seg, m, P, A, -, hrun, T, r, t', -, he⟩ := h
    obtain ⟨-, hpw, pb, bl', -, he⟩ := he
    obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
    have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := A.loaded.align (by decide +kernel)
    have W : ∀ {K : MemWalkKit} {Sx : Nat}, b.rt.budget + 3344 ≤ Sx → WalkMemSpecIn K b.rt Sx := fun hx ↦
      walkMem_placed (fns := walkMemCode.map fun b ↦ ("", b)) B.contracts hal' (by
        rw [List.map_map]
        exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
        exact c2.walk b hb) hx
    obtain ⟨d, pc⟩ := st
    cases seg with
    | false =>
      obtain ⟨hpc, hret, -, hw⟩ := he
      obtain rfl : pc = Host.addrOf ke := hpc
      have hc := serial_walk (W (by omega)) hser (.refl _) .never hw
      rw [le] at hc
      refine .done _ (.walk A hrun ⟨rfl, hret, _, r, bl', t', ?_, hc⟩)
      rfl
    | true =>
      obtain ⟨hpc, -, hw, hsh⟩ := he
      obtain rfl : pc = Host.addrOf ks := hpc
      have pools : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
        intro q hq
        simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> exact A.loaded.align (by decide +kernel)
      refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (SegRun.Top.Serial.segRun_walk hks pools B.contracts.1 (by omega) (by omega)
        (hw (fun _ ↦ False) fun _ h ↦ h.elim) hsh hpw)).mono fun st' ⟨⟨hpc, hret, σ, hw⟩, hr⟩ ↦ .walk A (hrun.trans hr) ?_
      obtain ⟨d', pc⟩ := st'
      obtain rfl : pc = Kraken.label! ExecuteMem.entryLabel := hpc
      have hc := serial_walk (W (by omega)) hser (.refl _) .first hw
      refine ⟨le, hret, _, σ, bl', t', ?_, hc⟩
      rfl

/-- **`prove_to_walk`, where the two setups end in `Et` and `Ep` only** (`hN`). -/
theorem prove_to_walk_ends {Et Ep : MachineState → Prop} (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (FirstWalkEndOf Et Ep C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_walk_ends_or (E' := fun _ ↦ False) (C₀ := C₀) hN hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m h hm ↦ (hstart m h hm).mono fun _ ↦ Or.imp_right .inl) hex).mono
    fun _ h ↦ h.resolve_right (·.1)

/-- **`leanvm_prover_prove` from its entry to the first call of `walk::<Mem>` in `execute_once`**, and from there to that call's return; or to one of the ends before it. The premises are
those of `prove_to_seed_own`. -/
theorem prove_to_walk
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (FirstWalkEnd C₀ b tb off S k ks ke (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_to_walk_ends .wide hl hm hp hcd hpl hks hke L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.walkIn_reached
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.walk_ok_reached
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.serial_walk
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_walk_ends_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_walk_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_walk
