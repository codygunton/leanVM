module

public import ProverX64V3Clmul.Execute.Frozen.P06.ExecutionSeed
public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwnProve
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Execute.ExecOnce.SeedAtRunElems
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `executionSeed` with the facts that its frozen words lack (x86-64)

**`P06SeedFixed`** has the two clauses of the frozen `executionSeed`, with the facts that the machine code needs. **`p06_seedFixed`** proves it, with no premise.

The facts are in four groups. Beside each: where it is shown at the prover's own call.

- `SeedLinked`, **the linked file**. `code`: the placed code, with 24 bodies that the frozen lists do not name (`seedExtraCode_sub`). `tables`: `TABLES` are not at the address 0. `fixedFacts_hold`: they hold on one model host.
- `SeedStacks`, `OnceRoom`, **the stacks** (`seedStacks_of_library`, from the bounds that the theorems on the prover's run take).
- `StartPreK`, **the call of `start`**: the data and the statics of `start` in the form of its proof (`startPre_fixed`: the call of Prove has it by `to_start`).
- `SeedCallFacts`, **the call of `execute_once`**: the input is valid, a run of `cpu::prove` makes the call, and the witness's elements own their blocks (`seedCall_facts`: each call of a run of Prove has them, `OwnOnce`).

**The contracts of the process**, by name in the text: `EntropyReturns` and `GetenvDbgProfSpec`; and `SetupsEnd`, of the two setups of the pool, for a call from a run with no pool.

**Weaker than the frozen conclusion**: the list of the stops. The frozen text allows only a failed allocation. A call from a run with no pool may set the pool up, and this can stop too. The text says so for that run only: the stop is inside a setup that the
call makes, which did not return (`SetupStopOf`), and is in the lists `Et` (`TOPOLOGY`) and `Ep` (`POOL`). They are any lists that the two setups have. For the list `AtStop` this is no premise (`SetupsEnd.wide`). The named list for `TOPOLOGY` is
`TopoEnd`. `coldTopology_ends_named` gives it for a run with few CPUs and a small memory, so `SetupsEnd TopoEnd _`, which speaks of each call of the setup, is not shown.

**What the text asks less than the frozen one**: the separate facts of the call of `execute_once` (`Entry` to `LoopRo`, the data at its arguments, `EnvLookupP`), which `OnceRun` gives as the code needs them.
So neither of the two texts gives the other.

**Open**: whether the text may ask that the entropy function returns (`EntropyReturns`); and which list of stops it has for a run with no pool.

**Not shown**: a state that meets all premises of one clause; `EntropyReturns` on a host. The theorems on the prover's run have ends for a request of entropy that is refused. This text has none.
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (maxCells)
open ProverX64V3Clmul
open ProverX64V3Clmul.DispKit (SetupStopOf SetupsEnd Runs setupStops_ends eventually_tied)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Shim.StartK (StartPreK startWrites)

@[expose] public section

/-! ## The facts -/

/-- **The entropy function returns**, and it gives nothing to the runtime, keeps the live blocks and the hole, and leaves its statics valid. A contract of the process. -/
def EntropyReturns [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! Isa.LinuxHashmapRandomKeys.entryLabel) (ProverAsm.Runtime.Hrk.LeafPre rt S σ) (ProverAsm.Runtime.Hrk.LeafPost rt S σ)

/-- **The facts of the linked file**: the placed code, and `TABLES` of `isa::g_pow` not at the address 0. -/
structure SeedLinked [Host] (fns : List (Kraken.Label × List Directive)) : Prop where
  code : PinnedCalleePlacement fns ((startCode ++ seedCode) ++ seedExtraCode)
  tables : addrOf gPowTablesLabel ≠ 0

/-- **The stacks of `start` and of a worker**, above the library's. -/
structure SeedStacks (startStack libcStack workerStack : Nat) : Prop where
  start : libcStack + 10608 + Shim.Start.fsz ≤ startStack
  worker : libcStack + 8224 ≤ workerStack

/-- **The facts of a call `c` of `execute_once`**, for the run `w` of `cpu::prove` that makes it. -/
structure SeedCallFacts [Host] (tls : BitVec 64) (off : Nat) (x : Input) (p : ProverAsm.Model.Shim.Program) (c : ExecOnce.Call) (seg : Bool) (w : RunStart) : Prop where
  valid : ValidInput x
  /-- The run of `cpu::prove`, from its entry to this call. -/
  run : OnceRun tls off x p c seg w
  /-- The blocks that the witness's elements name are live, and are none of the shared memory or of the lanes' buffer. -/
  own : ExecOnce.OwnElems c.σ w.H c.m0 p

/-! ## The text -/

/-- **The start and the seed of the execution, with the facts that the frozen words lack**, for the lists `Et` and `Ep` of the ends of the pool's two setups. -/
def P06SeedFixed [Host] (Et Ep : MachineState → Prop) (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (startStack libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off → EntropyReturns rt libcStack →
  -- `DBG_PROF` is not set: an approved limit of the statement.
  ProverAsm.Runtime.GetenvDbgProfSpec rt libcStack →
  SeedLinked fns → DfKept → SeedStacks startStack libcStack workerStack →
  -- `start` returns with the program and with `TABLES` built.
  (∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k →
    ∀ σ x R buf cap, Shim.SpecOrAlloc (Host.addrOf k)
      (fun m ↦ σ.tls 0 = tls ∧ StartPreK rt startStack (StartWrites tls) tls σ x R buf cap m)
      (StartPostTables rt startStack σ x)) ∧
  -- `execute_once` comes from its entry to the interpreter's call.
  ∃ H : WalkMem.HeldLaws, H.Held = EventsAt ∧
  ∀ (x : Input) (p : ProverAsm.Model.Shim.Program) (c : ExecOnce.Call) (seg : Bool) (k ke ks : Nat) (pool : ProverAsm.Contract.Prove.EntryImage.PoolSt) (w : RunStart),
    c.rt = rt → c.σ.tls 0 = tls → OnceRoom libcStack c →
    Placed ExecuteExecuteOnce.code k → Placed ExecuteMem.code ke → Placed SegmentsRun.code ks →
    Shim.StartProgram x p → WordAt c.m0.dmem (addrOf gPowTablesLabel + 48#64) 4 0 →
    c.mf = p.decoded.mainFrame → c.mf < maxCells → c.names = p.decoded.witness.map Prod.fst →
    pool.At c.σ (c.σ.tls 0) cell off c.m0.dmem → SeedCallFacts tls off x p c seg w →
    -- A contract of the process, only for a run with no pool.
    (PoolUninit w.m0.dmem → SetupsEnd Et Ep rt tls off) →
    let plan := planOf p
    let seed := seedOf p
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      -- Only for a run with no pool: a stop inside a setup of the pool.
      (PoolUninit w.m0.dmem ∧ SetupStopOf Et Ep rt tls off ⟨c.m0, Host.addrOf k⟩ st) ∨
      SeedCall c st.data ∧ NoWrap (reg st.data .rsi) 48 ∧ WalkMem.InsMatch plan x.prog ∧
      ∃ planBuffers,
        let K := WalkMem.fixedKit (ExecOnce.eoReads c planBuffers) H
        if seg then
          st.pc = Host.addrOf ks ∧ retOf st.data = Host.addrOf (k + 1230) ∧
          ∃ σ S T bl tb, S + ExecOnce.segRunFrame = c.S ∧
            IsaTablesKept σ c.m0.dmem st.data.dmem ∧
            (∀ b ∈ planBuffers, b ∈ σ.live ∧ b ∉ bl) ∧
            ExecOnce.SegRunPre K (ExecOnce.topoEnv (DispatchWrites c pool T))
              rt S σ plan x.prog T seed [] bl tb st.data
        else
          st.pc = Host.addrOf ke ∧ retOf st.data = Host.addrOf (k + 1250) ∧
          reg st.data .r9 = c.fr.base + 88#64 ∧ ∃ σ S bl tb,
            S + WalkMem.walkFrame = c.S ∧ IsaTablesKept σ c.m0.dmem st.data.dmem ∧
            (∀ b ∈ planBuffers, b ∈ σ.live ∧ b ∉ bl) ∧
            WalkMem.WalkMemPre K rt S σ plan x.prog seed [] .never bl tb st.data)
      ⟨c.m0, Host.addrOf k⟩

end

public section

variable [Host] {Et Ep : MachineState → Prop} {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {startStack libcStack workerStack off : Nat} {tls cell : BitVec 64}

/-- The bodies are placed. -/
private theorem SeedLinked.placed (h : SeedLinked fns) : ∀ b ∈ (startCode ++ seedCode) ++ seedExtraCode, ∃ k, Placed b k := fun b hb ↦ by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (h.code.1 hb)
  exact h.code.2 f hf

/-- The setups' ends with a larger stack for the library. -/
private theorem setupsEnd_up (h : SetupsEnd Et Ep rt tls off) (hS : rt.budget ≤ libcStack) : SetupsEnd Et Ep (rt.withBudget libcStack) tls off where
  topo h1 := h.topo (Nat.le_trans hS h1)
  pool h1 := h.pool (Nat.le_trans hS h1)

private theorem setupStop_down {s0 st : MachineState} (h : SetupStopOf Et Ep (rt.withBudget libcStack) tls off s0 st) (hS : rt.budget ≤ libcStack) : SetupStopOf Et Ep rt tls off s0 st :=
  h.imp (fun ⟨S, h1, h2⟩ ↦ ⟨S, Nat.le_trans hS h1, h2⟩) fun ⟨S, h1, h2⟩ ↦ ⟨S, Nat.le_trans hS h1, h2⟩

/-! ## The text holds -/

open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce in
/-- **`P06SeedFixed` holds**, with no premise. -/
theorem p06_seedFixed : P06SeedFixed Et Ep fns rt startStack libcStack workerStack tls cell off := by
  intro hRC hE hG hF hdk hSt
  have P := hF.placed
  refine ⟨fun k hk σ x R buf cap m ⟨ht, hpre, h1, h2, h3⟩ ↦
    start_of hRC P hE hF.tables hSt.start k hk (hk.label (j := 0) rfl) σ x R buf cap m ⟨ht, h3.2.1.2.1, hpre, ⟨h1, h2⟩, h3⟩, WalkMem.rowsHeld, rowsHeld_events, ?_⟩
  intro x p c seg k ke ks pool w hrt htls hroom hk hke hks hsp hT hmf hmax hnames hP ⟨hv, hw, hel⟩ hN
  obtain ⟨rt', S', σ, names, mf, m⟩ := c
  obtain rfl : rt' = rt := hrt
  obtain rfl : mf = _ := hmf
  obtain rfl : names = _ := hnames
  obtain rfl : σ.tls 0 = tls := htls
  obtain rfl : cell = _ := hRC.1.2.1
  have hbud : rt'.budget ≤ libcStack := hRC.1.1.1
  unfold OnceRoom at hroom
  obtain ⟨S, rfl⟩ : ∃ S, S' = S + segRunFrame := ⟨S' - segRunFrame, by simp only at hroom; omega⟩
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have hw0 := hSt.worker
  simp only at hroom hmax hT hP hel
  have h2 : libcStack + 6128 + SegRun.workerFrame ≤ workerStack := by omega
  have h3 : libcStack + 6128 + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame := by omega
  -- the state's facts do not speak of the runtime's budget
  have hstart : PublishStart (rt'.withBudget libcStack) (σ.tls 0) off w.S0 x p w.bl0 w.rho w.σ0 w.H0 w.m0 := { hw.start with }
  have henv : EnvLookupSite (rt'.withBudget libcStack) (S + segRunFrame) off :=
    envLookup_once (P _ (by simp only [seedCode, dispatchCode, List.mem_append, List.mem_cons, true_or, or_true])) (P _ (by simp only [seedCode, dispatchCode, List.mem_append, List.mem_cons, true_or, or_true])) hG hstart
      hRC (Nat.le_refl _) h3
  let G (st : MachineState) : Prop := AllocationAbort st ∨ PoolUninit w.m0.dmem ∧ SetupStopOf Et Ep rt' (σ.tls 0) off ⟨m, Host.addrOf k⟩ st
  have seed := seed_blocks (rt := rt') (Stp := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨m, Host.addrOf k⟩ st) (Cs := AllocationAbort) hk hks hke (onceCode_of P) hstart hw.loaded hsp hv hmax hRC hdk henv
    (Nat.le_refl _) h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) SegRun.Top.Prep.allocAbort_ok
    ⟨fun _ h ↦ .inl (.inl h), fun hu ↦ setupStops_ends (setupsEnd_up (hN hu) hbud) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨hu, setupStop_down h hbud⟩⟩ { hw.pre with } hel
    (fun V d keep ↦ elems_src (rt := rt'.withBudget libcStack) { hw.pre with } hel keep) hT hP
  refine (eventually_tied (seed.mono fun _ h ↦ h.symm)).mono fun st a ↦ ?_
  rcases a with ⟨T, r, t, ht, a1, a2, pbs, bl, a3, a4⟩ | a | a
  rotate_left
  · exact .inl a
  · exact .inr (.inl a)
  refine .inr (.inr ?_)
  have hr : eoReadsOf (callOf (rt'.withBudget libcStack) (S + segRunFrame) σ p m) (ProverAsm.Model.End.elemsBlocks m.dmem (reg m .rdx) 0 p.decoded.witness.length) pbs =
      eoReads ⟨rt', S + segRunFrame, σ, p.decoded.witness.map Prod.fst, p.decoded.mainFrame, m⟩ pbs := by
    rw [eoReads_eq]
    show _ = eoReadsOf _ (ProverAsm.Model.End.elemsBlocks _ _ 0 (List.length (p.decoded.witness.map Prod.fst))) _
    rw [List.length_map]
    rfl
  have hs : seedState (p.decoded.compiled p.decoded.hints) p.decoded.witness p.decoded.mainFrame x.input.word0 x.input.word1 = seedOf p := by
    unfold seedOf
    rw [Shim.StartProgram.publicInput hv hsp]
    rfl
  have hk' : IsaTablesKept r m.dmem st.data.dmem := ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩
  erw [hr, hs] at a4
  cases seg with
  | true =>
    have q := a4.2.2.1 (DispatchWrites ⟨rt', S + segRunFrame, σ, p.decoded.witness.map Prod.fst, p.decoded.mainFrame, m⟩ pool T) fun _ h ↦ h
    exact ⟨a1, a2, q.ins, pbs, a4.1, a4.2.1, r, S, T, bl, t, rfl, hk', a3, { q with }⟩
  | false => exact ⟨a1, a2, a4.2.2.2.ins, pbs, a4.1, a4.2.1, a4.2.2.1, r, S + 2448, bl, t, by show S + 2448 + WalkMem.walkFrame = S + segRunFrame; omega, hk', a3, { a4.2.2.2 with }⟩

/-! ## The facts at the prover's own call -/

omit [Host] in
/-- **The statics that `start` writes**: the frozen set is the one of `start`'s proof. -/
theorem startWrites_eq [Kraken.Labels] : InRegions (startWrites tls) = StartWrites tls := by
  funext q
  apply propext
  simp only [InRegions, startWrites, ProverX64V3Clmul.Shim.StartK.keysRegions, ProverX64V3Clmul.Shim.StartK.keysCell, hrkWrites, getrandomStatics, StartWrites, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, addrOf]
  tauto

/-- **The premise of the first clause at Prove's call of `start`**, which `to_start` gives in this form. -/
theorem startPre_fixed {b : Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {m : MachineData} (h : StartPreK b.rt b.S (InRegions (startWrites tls)) tls b.σ₀ x R b.buf b.cap m) :
    StartPreK b.rt b.S (StartWrites tls) tls b.σ₀ x R b.buf b.cap m := startWrites_eq (tls := tls) ▸ h

/-- **The stacks from the bounds of the theorems on the prover's run** (`ProveLibrary`, and their `h1` to `h3`), and the room of each call of `execute_once`. -/
theorem seedStacks_of_library {S Sc Sw So Sb : Nat} (B : ProverAsm.Contract.Prove.EntryImage.ProveLibrary rt Sb Sw So tls cell off) (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw)
    (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) :
    SeedStacks Sb rt.budget Sw ∧ ∀ c : ExecOnce.Call, c.S = S + ExecOnce.segRunFrame → OnceRoom rt.budget c := by
  have e0 : Shim.Start.fsz = 976 := rfl
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e4 : drainFrame = 128 := rfl
  have := B.build
  refine ⟨⟨by omega, by omega⟩, fun c hc ↦ ?_⟩
  unfold OnceRoom
  omega

open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce in
/-- **The facts of the second clause at each call of `execute_once` in a run of Prove** (`OwnOnce`, which `prove_to_own` gives), where the input is valid and the program's run halts (`SerialRun`). -/
theorem seedCall_facts {b : Shim.Ctx} {S : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : Input} {p : ProverAsm.Model.Shim.Program} {bl0 bl : List ProverAsm.Model.End.HeapBlock} {σ0 : RtState}
    {m0 m : MachineData} {seg : Bool} {m1 : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow} {y : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow} {es : List ProverAsm.Model.Trace.Emit}
    (A : OwnOnce b tls off (S + segRunFrame + frameSize) Hm x p bl0 σ0 m0 bl seg m) (hv : ValidInput x) (hser : ProverAsm.Contract.Prove.SerialRun x p m1 y es) :
    let c : ExecOnce.Call := ⟨b.rt, S + segRunFrame, σ0, p.decoded.witness.map Prod.fst, p.decoded.mainFrame, m⟩
    let w : RunStart := ⟨b.S, bl0, x.rho, σ0, Hm m0.dmem, m0, Hm m0.dmem, bl⟩
    Shim.StartProgram x p ∧ WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ c.mf < maxCells ∧ SeedCallFacts tls off x p c seg w ∧
      (∃ pool : PoolSt, pool.At σ0 tls (tls + addrOf workerIdDtpoffLabel) off m.dmem) ∧ (PoolUninit m0.dmem → PoolUninit b.m0.dmem) :=
  ⟨A.made, A.pre.tabled A.built, hser.frame, ⟨hv, ⟨A.start, A.loaded, A.pre⟩, A.own⟩, A.pre.pool, fun hu ↦ Classical.byContradiction fun hn ↦ A.warm hn hu⟩

end

end Frozen.P06

#guard_axioms Frozen.P06.p06_seedFixed
#guard_axioms Frozen.P06.startPre_fixed
#guard_axioms Frozen.P06.seedStacks_of_library
#guard_axioms Frozen.P06.seedCall_facts
