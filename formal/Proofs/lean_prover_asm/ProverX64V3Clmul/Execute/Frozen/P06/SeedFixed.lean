module

public import ProverX64V3Clmul.Execute.Frozen.P06.ExecutionSeed
public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwnProve
public import ProverX64V3Clmul.Shim.StartK.StartAt
public import ProverAsm.Witness.SetupConditions
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Execute.ExecOnce.SeedAtRunElems
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `executionSeed` with the facts that its frozen words lack (x86-64)

**`P06SeedFixed`** has the two clauses of the frozen `executionSeed`, with the facts that the machine code needs. **`p06_seedFixed`** proves it, with no premise.

The facts are in four groups. Beside each: where it is shown at the prover's own call.

- `SeedLinked`, **the linked file**. `code`: the placed code, with 28 bodies that the frozen lists do not name (`seedExtraCode_sub`, `randomCode_sub`). `tables`: `TABLES` are not at the address 0. `fixedFacts_hold`: they hold on one model host.
- `SeedStacks`, `OnceRoom`, **the stacks** (`seedStacks_of_library`, from the bounds that the theorems on the prover's run take).
- `StartPreK`, `PathMaskAt`, **the call of `start`**: the data and the statics of `start` in the form of its proof, and 16 bytes of one constant (`start_at_prove`).
- `SeedCallFacts`, **the call of `execute_once`**: the input is valid, a run of `cpu::prove` makes the call, and the witness's elements own their blocks (`seedCall_facts`: each call of a run of Prove has them, `OwnOnce`). `seed_at_prove` shows all premises of both clauses there.

**The contracts of the process**, by name in the text: `GetenvDbgProfSpec`, and `HrkCallsOn`, of the five functions of the C library that `start` asks for random bytes.

**Weaker than the frozen conclusion**: the ends. The frozen text has the return and a failed allocation only, and it asks that the entropy function returns (`StartEntropy`).

- `start` has three ends more (`RandomBytesEnd`): the system refuses the random bytes, a request is asked again for ever, or a request has no answer. So the text does not ask that a request returns or succeeds. It asks what each function does if it returns (`HrkCallsOn`). The clause is about one execution `r` of the machine, as two of these ends are
  no states.
- A call of `execute_once` from a run with no pool may set the pool up, and this can stop too. The text says so for that run only: the stop is inside a setup that the call makes and that did not return, at an end with a name (`NamedSetupStop`). This takes
  `SetupConditions`: at each setup that the call can make, few processors, thread ids left and a small memory; and the code and the library of the two setups. A new thread's own start ends in `StartRefused`.

**What the text asks less than the frozen one**: the separate facts of the call of `execute_once` (`Entry` to `LoopRo`, the data at its arguments, `EnvLookupP`), which `OnceRun` gives as the code needs them; and that the entropy function returns.
So neither of the two texts gives the other.

**States with all premises of a clause**, on model hosts, in `Runtime/Witness/Joint`: of the first, `TwoCalls.lean`; of the second, `FixedCalls.lean` with a pool and `NoPoolOnce.lean` with none, where `SetupConditions` holds as the run stops at its first allocation.
**Not shown**: `SetupConditions` of a process, or for a run that comes to a setup.
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (maxCells)
open ProverX64V3Clmul
open ProverAsm.Runtime.Hrk (EntropyAt EntropyBlocked EntropyEndless HrkCallsOn PathMaskAt Seen)
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverX64V3Clmul.DispKit (Later NamedSetupStop OrUnmet PoolSetupEnd Runs SetupConditions SetupStopOf SetupsEnd Trace eventually_tied later_of_eventually namedSetupStop_of setupStops_ends)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Shim.StartK (StartPreK startWrites)

@[expose] public section

/-! ## The facts -/

/-- **The bodies of `hashmap_random_keys`' callees**, which the frozen lists do not name. -/
def randomCode : List (List Directive) := [Isa.ErrorError.code, Runtime.DeviceInit.code, Runtime.FileOpenC.code, Runtime.IsInterrupted.code]

/-- **An end of the execution `r` in a request for random bytes**, at the place `k`, in an invocation of `hashmap_random_keys` from the place `p` on. `V`: the calls that count as requests. `e`: the address of `errno`. -/
inductive RandomBytesEnd [Host] (r : Nat → MachineState) (V : Seen) (e : BitVec 64) (p k : Nat) : Prop
  /-- The system refused the random bytes, and std stops. -/
  | refused {h : Nat} {m : MachineData} (order : p ≤ h ∧ h ≤ k) (stop : EntropyAt r h V e m k)
  /-- The requests are asked again for ever. -/
  | endless {m : MachineData} (order : p ≤ k) (again : EntropyEndless r k e m)
  /-- A request has no answer. -/
  | unanswered {h : Nat} {m : MachineData} (order : p ≤ h ∧ h ≤ k) (stop : EntropyBlocked r h m k)

/-- **The facts of the linked file**: the placed code, and `TABLES` of `isa::g_pow` not at the address 0. -/
structure SeedLinked [Host] (fns : List (Kraken.Label × List Directive)) : Prop where
  code : PinnedCalleePlacement fns (((startCode ++ seedCode) ++ seedExtraCode) ++ randomCode)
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

/-- **The start and the seed of the execution, with the facts that the frozen words lack**. -/
def P06SeedFixed [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (startStack libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off →
  -- `DBG_PROF` is not set: an approved limit of the statement.
  ProverAsm.Runtime.GetenvDbgProfSpec rt libcStack →
  SeedLinked fns → ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off → SeedStacks startStack libcStack workerStack →
  -- In each execution `r`, `start` returns with the program and with `TABLES` built, or an allocation fails, or a request for random bytes does not give them.
  (∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k →
    ∀ (r : Nat → MachineState) (i : Nat) (V : Seen) (e : BitVec 64), Trace r → (r 0).data.fsBase = Host.tp → HrkCallsOn r rt libcStack e V →
    ∀ σ x R buf cap m, r i = ⟨m, Host.addrOf k⟩ → σ.tls 0 = tls → StartPreK rt startStack (StartWrites tls) tls σ x R buf cap m → PathMaskAt m.dmem →
      ∃ j, i ≤ j ∧ ((r j).pc = retOf m ∧ rspOf (r j).data = rspOf m + 8#64 ∧ StartPostTables rt startStack σ x m (r j).data ∨
        AllocationAbort (r j) ∨ RandomBytesEnd r V e i j)) ∧
  -- `execute_once` comes from its entry to the interpreter's call.
  ∃ H : WalkMem.HeldLaws, H.Held = EventsAt ∧
  ∀ (x : Input) (p : ProverAsm.Model.Shim.Program) (c : ExecOnce.Call) (seg : Bool) (k ke ks : Nat) (pool : ProverAsm.Contract.Prove.EntryImage.PoolSt) (w : RunStart) (kl : Nat),
    c.rt = rt → c.σ.tls 0 = tls → OnceRoom libcStack c →
    Placed ExecuteExecuteOnce.code k → Placed ExecuteMem.code ke → Placed SegmentsRun.code ks →
    Shim.StartProgram x p → WordAt c.m0.dmem (addrOf gPowTablesLabel + 48#64) 4 0 →
    c.mf = p.decoded.mainFrame → c.mf < maxCells → c.names = p.decoded.witness.map Prod.fst →
    pool.At c.σ (c.σ.tls 0) cell off c.m0.dmem → SeedCallFacts tls off x p c seg w →
    -- Only for a run with no pool: the conditions of the two setups.
    (PoolUninit w.m0.dmem → SetupConditions rt tls off kl StartRefused ⟨c.m0, Host.addrOf k⟩) →
    let plan := planOf p
    let seed := seedOf p
    Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨
      -- Only for a run with no pool: a stop inside a setup of the pool, at an end with a name.
      (PoolUninit w.m0.dmem ∧ NamedSetupStop rt tls off kl StartRefused ⟨c.m0, Host.addrOf k⟩ st) ∨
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

variable [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {startStack libcStack workerStack off : Nat} {tls cell : BitVec 64}

/-- The bodies are placed. -/
theorem SeedLinked.placed (h : SeedLinked fns) : ∀ b ∈ (startCode ++ seedCode) ++ seedExtraCode, ∃ k, Placed b k := fun b hb ↦ by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (h.code.1 (List.mem_append_left _ hb))
  exact h.code.2 f hf

/-- The code of the random keys. -/
theorem SeedLinked.random (h : SeedLinked fns) : ProverX64V3Clmul.Shim.StartK.RandomPlaced := by
  have P : ∀ b ∈ ((startCode ++ seedCode) ++ seedExtraCode) ++ randomCode, ∃ k, Placed b k := fun b hb ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (h.code.1 hb)
    exact h.code.2 f hf
  constructor <;> exact P _ (by simp only [startCode, randomCode, List.mem_append, List.mem_cons, true_or, or_true])

/-- The setups' ends with a larger stack for the library. -/
private theorem setupsEnd_up {Et Ep : MachineState → Prop} (h : SetupsEnd Et Ep rt tls off) (hS : rt.budget ≤ libcStack) : SetupsEnd Et Ep (rt.withBudget libcStack) tls off where
  topo h1 := h.topo (Nat.le_trans hS h1)
  pool h1 := h.pool (Nat.le_trans hS h1)

private theorem setupStop_down {Et Ep : MachineState → Prop} {s0 st : MachineState} (h : SetupStopOf Et Ep (rt.withBudget libcStack) tls off s0 st) (hS : rt.budget ≤ libcStack) : SetupStopOf Et Ep rt tls off s0 st :=
  h.imp (fun ⟨S, h1, h2⟩ ↦ ⟨S, Nat.le_trans hS h1, h2⟩) fun ⟨S, h1, h2⟩ ↦ ⟨S, Nat.le_trans hS h1, h2⟩

/-! ## The text holds -/

open ProverX64V3Clmul.Shim.StartK in
/-- **`start` in one execution**, from the place `i`: it returns, an allocation fails, or the run of the request for random bytes is at an end `G` (`hleaf`). `S0`: the stack of the library's functions. -/
theorem start_from {S0 k i : Nat} (hP : StartPlaced) (hR : RandomPlaced) (hM : MemLibc rt S0) (htls : TlsGetAddrSpec rt S0 tls) (hplt : PltJmp "__tls_get_addr") (hT0 : addrOf gPowTablesLabel ≠ 0) (hS : S0 + 10608 + Shim.Start.fsz ≤ startStack)
    {r : Nat → MachineState} {buf : BitVec 64} {cap : Nat} {σ : RtState} {x : Input} {R SM : BitVec 64 → Prop} {m : MachineData} (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp)
    (hi : r i = ⟨m, Host.addrOf k⟩) (hpre : StartPreK rt startStack SM tls σ x R buf cap m) (hmask : PathMaskAt m.dmem) {G : Nat → Prop}
    (hleaf : LeafLater r i (fun j ↦ ((r j).pc = retOf m ∧ rspOf (r j).data = rspOf m + 8#64 ∧ StartPostK shimRepr rt startStack SM tls σ x m (r j).data) ∨ ProverX64V3Clmul.Runtime.AllocAbort (r j) ∨ G j) rt S0) :
    ∃ j, i ≤ j ∧ ((r j).pc = retOf m ∧ rspOf (r j).data = rspOf m + 8#64 ∧ StartPostK shimRepr rt startStack SM tls σ x m (r j).data ∨ ProverX64V3Clmul.Runtime.AllocAbort (r j) ∨ G j) := by
  obtain ⟨S, rfl⟩ : ∃ S, startStack = S + Shim.Start.fsz := ⟨startStack - Shim.Start.fsz, by omega⟩
  have hl : Kraken.label! Shim.startLabel = Host.addrOf k := hk.label (j := 0) rfl
  let P (st : MachineState) : Prop := st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ StartPostK shimRepr rt (S + Shim.Start.fsz) SM tls σ x m st.data
  let E (j : Nat) : Prop := P (r j) ∨ ProverX64V3Clmul.Runtime.AllocAbort (r j) ∨ G j
  have hend : ∀ st, (P st ∨ ProverX64V3Clmul.Runtime.AllocAbort st ∨ Later r i E st) → Later r i E st := fun st h ↦ by
    rcases h with h | h | h
    · exact fun a _ hs ↦ ⟨a, Nat.le_refl _, .inl (hs ▸ h)⟩
    · exact fun a _ hs ↦ ⟨a, Nat.le_refl _, .inr (.inl (hs ▸ h))⟩
    · exact h
  have h := start_callOr_cont_of_contracts (E := Later r i E) (SM := SM) (S := S) (x := x) (R := R) hk hl hP hM hT0 (by omega)
    (fun σ m1 h1 h2 kR ↦ (randomState_later (p := i) (G := E) hR hleaf htls hplt (by omega) (by omega) hmask σ m1 h1 h2 fun r h3 h4 h5 ↦ (kR r h3 h4 h5).mono fun st h ↦ hend st h).mono
      fun _ h ↦ .inr (.inr h)) hpre
  rw [← hl] at hi
  exact later_of_eventually hr hbase (h.mono hend) i (Nat.le_refl _) hi

open ProverX64V3Clmul.Shim.StartK in
/-- **The ends of the request for random bytes** in an execution of which each of the library's calls that returns has its contract. -/
theorem random_ends {S0 i : Nat} {r : Nat → MachineState} {V : Seen} {e : BitVec 64} {P : Nat → Prop} (hR : RandomPlaced) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hL : HrkCallsOn r rt S0 e V) :
    LeafLater r i (fun j ↦ P j ∨ ProverX64V3Clmul.Runtime.AllocAbort (r j) ∨ RandomBytesEnd r V e i j) rt S0 :=
  leafLater_on hR hL hr hbase (fun h j _ h1 h2 h3 ↦ .inr (.inr (.refused ⟨h1, h2⟩ h3))) (fun h _ h1 h2 ↦ .inr (.inr (.endless h1 h2)))
    fun h j _ h1 h2 ↦ .inr (.inr (.unanswered ⟨h1, let ⟨_, _, _, _, _, h, _⟩ := h2; h⟩ h2))

/-- **The first clause.** -/
private theorem start_fixed (hRC : RuntimeContracts rt libcStack workerStack tls cell off) (hF : SeedLinked fns) (hS : libcStack + 10608 + Shim.Start.fsz ≤ startStack) {k i : Nat} {r : Nat → MachineState} {V : Seen}
    {e buf : BitVec 64} {cap : Nat} {σ : RtState} {x : Input} {R : BitVec 64 → Prop} {m : MachineData} (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hL : HrkCallsOn r rt libcStack e V)
    (hi : r i = ⟨m, Host.addrOf k⟩) (ht : σ.tls 0 = tls) (hpre : StartPreK rt startStack (StartWrites tls) tls σ x R buf cap m) (hmask : PathMaskAt m.dmem) :
    ∃ j, i ≤ j ∧ ((r j).pc = retOf m ∧ rspOf (r j).data = rspOf m + 8#64 ∧ StartPostTables rt startStack σ x m (r j).data ∨ AllocationAbort (r j) ∨ RandomBytesEnd r V e i j) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, htls, hplt, _⟩, _⟩ := id hRC
  subst ht
  obtain ⟨j, h1, h2⟩ := start_from (startPlaced_of hF.placed) hF.random (.of_contracts hRC) htls hplt hF.tables hS hk hr hbase hi hpre hmask (random_ends hF.random hr hbase hL)
  exact ⟨j, h1, h2.imp (fun ⟨a, b, c⟩ ↦ ⟨a, b, startPostTables_of c⟩) (.imp_left fun h ↦ ⟨h.1, h.2.1⟩)⟩

open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce in
/-- **`P06SeedFixed` holds**, with no premise. -/
theorem p06_seedFixed : P06SeedFixed fns rt startStack libcStack workerStack tls cell off := by
  intro hRC hG hF hdk hSt
  have P := hF.placed
  refine ⟨fun k hk r i V e hr hbase hL σ x R buf cap m hi ht hpre hmask ↦ start_fixed hRC hF hSt.start hk hr hbase hL hi ht hpre hmask, WalkMem.rowsHeld, rowsHeld_events, ?_⟩
  intro x p c seg k ke ks pool w kl hrt htls hroom hk hke hks hsp hT hmf hmax hnames hP ⟨hv, hw, hel⟩ hC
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
  let Et := OrUnmet (TopologyInitEnd TopoEnd) ⟨m, Host.addrOf k⟩
  let Ep := OrUnmet (PoolSetupEnd kl StartRefused ⟨m, Host.addrOf k⟩) ⟨m, Host.addrOf k⟩
  have hN : PoolUninit w.m0.dmem → SetupsEnd Et Ep rt' (σ.tls 0) off := fun hu ↦ (hC hu).ends
  let G (st : MachineState) : Prop := AllocationAbort st ∨ PoolUninit w.m0.dmem ∧ SetupStopOf Et Ep rt' (σ.tls 0) off ⟨m, Host.addrOf k⟩ st
  have seed := seed_blocks (rt := rt') (Stp := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨m, Host.addrOf k⟩ st) (Cs := ProverX64V3Clmul.Runtime.AllocAbort) hk hks hke (onceCode_of P) hstart hw.loaded hsp hv hmax hRC hdk henv
    (Nat.le_refl _) h2 h3 (fun _ h ↦ .inl (.inl ⟨h.1, h.2.1⟩)) (fun _ h ↦ h) SegRun.Top.Prep.allocAbort_ok
    ⟨fun _ h ↦ .inl (.inl ⟨h.1, h.2.1⟩), fun hu ↦ setupStops_ends (setupsEnd_up (hN hu) hbud) (fun _ h _ ↦ .inl ⟨h.1, h.2.1⟩) fun _ h ↦ .inr ⟨hu, setupStop_down h hbud⟩⟩ { hw.pre with } hel
    (fun V d keep ↦ elems_src (rt := rt'.withBudget libcStack) { hw.pre with } hel keep) hT hP
  refine (eventually_tied (seed.mono fun _ h ↦ h.symm)).mono fun st a ↦ ?_
  rcases a with ⟨T, r, t, ht, a1, a2, pbs, bl, a3, a4⟩ | a | a
  rotate_left
  · exact .inl a
  · exact .inr (.inl ⟨a.1, namedSetupStop_of a.2⟩)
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
theorem startWrites_eq [Host] : InRegions (startWrites tls) = StartWrites tls := by
  funext q
  apply propext
  simp only [InRegions, startWrites, ProverX64V3Clmul.Shim.StartK.keysRegions, ProverX64V3Clmul.Shim.StartK.keysCell, hrkWrites, getrandomStatics, StartWrites, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, addrOf]
  tauto

/-- **The premise of the first clause at Prove's call of `start`**, which `to_start` gives in this form. -/
theorem startPre_fixed {b : Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {m : MachineData} (h : StartPreK b.rt b.S (InRegions (startWrites tls)) tls b.σ₀ x R b.buf b.cap m) :
    StartPreK b.rt b.S (StartWrites tls) tls b.σ₀ x R b.buf b.cap m := startWrites_eq (tls := tls) ▸ h

/-- **The stacks from the bounds of the theorems on the prover's run** (`ProveLibraryDf`, and their `h1` to `h3`), and the room of each call of `execute_once`. -/
theorem seedStacks_of_library {S Sc Sw So Sb : Nat} (B : ProverAsm.Contract.Prove.EntryImage.ProveLibraryDf rt Sb Sw So tls cell off) (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw)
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
