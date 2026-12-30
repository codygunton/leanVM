module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceStages
public import ProverX64V3Clmul.Execute.ExecOnce.OnceFirstProve
public import ProverX64V3Clmul.Execute.ExecOnce.OnceVec
public import ProverX64V3Clmul.Execute.ExecOnce.RunJoins
public import ProverX64V3Clmul.Execute.ExecOnce.SetupsKnown
public import ProverAsm.Model.Segments.EventsFit
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Heavy

/-!
# The executor in one given execution of Prove (x86-64)

`r` is one execution from Prove's entry (`Trace`): it goes on as long as the machine can step. The call is legal, the input is valid with a rate of 1 to 4, the statement's executor halts, and no instruction's hints look at more than `2 ^ 30 - 8` cells (`eventsFit`). **`executor_at_call_each`** says of `r` (`ExecutorOnEach`):

- `start`: `r` is at the entry of `start` with its precondition, and later at its return with the postcondition, at a failed allocation, or at an end of its request for random bytes (`RandomEnd`);
- `arrival`: from `start`'s return `r` comes to Prove's return with an error of the input, or to `cpu::prove`'s call and from there to the first call of `execute_once`, with its precondition (`OwnOnce`) and a new `Vec` for the lanes: capacity 0, pointer 8, length 0. It is the first arrival there after `cpu::prove`'s call (`FirstOnce`). From this call on `r` comes to the call of `segments::run` with the model's plan and first state, to the first walk, to the first dispatch and its join, and to **each pass** of the model's run in that call, with each of its walks to its return and its launch to the join (`OnceStages`);
- `named`: the same from each call of `cpu::prove` that `run` names;
- `run`: `r` has a place `n` such that `ExecutorOn` holds of its own states up to `n` (`Met`), or it has an end of its request for random bytes. `ExecutorOn` has, on one list of states: all parts of the call in order, with each return of Prove (`run`); each dispatch with its launch and its join, where output `i` holds the model's segment `i` (`joins`); which stops there are.

**The stops.** Outside the setups of `TOPOLOGY` and `POOL` only a failed allocation: no capacity overflow, no panic of `layout_of`, no `resume_unwind`. Inside a call of a setup, before it returns, only if the pool is not set up at Prove's entry: `POOL`'s are the named ends of `SetupEndOn`; `TOPOLOGY`'s any stop entry, also an overflow, in a call that `r` makes (`TopoOwn`).

- `executor_at_call_ends`: for any sets of ends of the two setups (`SetupsEnd`);
- **`executor_at_later_call_each`**: if the pool is set up at Prove's entry, a failed allocation is the only stop, and no premise is on `POOL`'s setup.

The stops are those of the states on the list of `run`. In `start` and `arrival` a failed allocation may be later than the states that the part names.

**Not said.** That another state than the first call of `execute_once` is the first one at its address. In `run`, after a dispatch that set up the pool, the join is in the call that goes on from the setup's end (`GoesOn`, `coldCtx`); in `arrival` it is in the same call (`ColdJoinEntry`), and the passes after it are in the call from the setup's end on (`Later`). In the case `other` of `OwnEnd` the call of `r` returned, and `r` is at a stop that another way through the same call reaches before it returns.
Anything of an input on which the statement's executor fails, or outside `eventsFit`. Anything of the lanes' `Vec` at a second call of `execute_once`.

**Open.** The exact list of `TOPOLOGY`'s ends. The premises on `POOL`'s setup, above all the bound on the threads (`hfew`) and the contract of a new thread's start (`SpawnExternal`); `HrkCallsOn`; that the real caller has a valid input and a legal call.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Met OrOff Runs SetupEndOn SetupsEnd TopoOwn Trace)
open ProverX64V3Clmul.Execute.SegRun.Top (JoinsOn)
open ProverX64V3Clmul.Shim (cpuProveLabel startLabel)
open ProverX64V3Clmul.Shim.StartK (StartPostK StartPreK startWrites)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open scoped List

@[expose] public section

/-- **Each dispatch of a call of `segments::run` in this run is on the path `L`, and at its join output `i` holds the model's segment `i`** (`JoinsOn`), for the call that the run makes with the program of the input; or a state of `L` is at Prove's return
address, or at a stop. -/
def JoinsOrEnd [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (Et Ep : MachineState → Prop) (Lc : LayoutEnds) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S ks : Nat) (x : ProverAsm.Statement.Input)
    (L : List MachineState) : Prop :=
    (∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx), ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧
      (⟨c.m0, Host.addrOf c.k⟩ : MachineState) ∈ L ∧ JoinsOn off L c) ∨
    ∃ q ∈ L, q.pc = retOf b.m0 ∨ RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q

/-- **The executor's parts on the list `L`** of states of a call of Prove. `Et`, `Ep`: the ends inside the setups of `TOPOLOGY` and `POOL`. -/
structure ExecutorOn [CallShape] [Host] (Et Ep : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (M : BitVec 64 → Prop)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L : List MachineState) : Prop where
  run : RunOut .alloc (fun q ↦ AtStop q ∨ Et q ∨ Ep q) Et Ep AllocCause (noRun (Block := Block)) b tb off cd S k ks ke M t x Rp L
  joins : JoinsOrEnd .alloc Et Ep AllocCause b tb off cd S ks x L

/-- **An end in `Ep` inside `POOL`'s setup in the build**, from its start at 118 in a state that a run from Prove's entry comes to: on the way from there the setup has not returned. -/
def BuildSetupStop [Host] (Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (q : MachineState) : Prop :=
  ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf Ep (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q

/-- **The executor in the execution `r` from Prove's entry `b`.** `Et`, `Ep`: the ends inside the setups of `TOPOLOGY` and `POOL`. In `run` they are taken with a state that `r` does not have (`OrOff`); `stops` says that this does not occur on the list. -/
structure ExecutorOnEach [CallShape] [Host] (Et Ep : MachineState → Prop) (V : Hrk.Seen) (eno : BitVec 64) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S kp kw k ks ke : Nat) (M R : BitVec 64 → Prop)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (r : Nat → MachineState) : Prop where
  start : ∃ a m i, a ≤ i ∧ r a = ⟨m, Kraken.label! startLabel⟩ ∧ AtStart b m ∧ StartPreK b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m ∧
    (((r i).pc = retOf m ∧ rspOf (r i).data = rspOf m + 8#64 ∧ StartPostK callRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb b.σ₀ x m (r i).data) ∨ AllocAbort (r i) ∨ RandomEnd b V eno r i)
  arrival : ∀ i, StartReturned callRepr b tb x (r i) → ∃ c, i ≤ c ∧ (ReturnK (noRun (Block := Block)) b tb x (r c) ∨ ∃ w n program bl σ0 m0, r c = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ FirstOnce r kp kw c w n ∧ (r n).pc = Kraken.label! executeOnceLabel ∧
    OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl σ0 m0 bl true (r n).data ∧ OnceStages Et Ep b tb off S k ks ke (callMem tb M t) x program σ0 m0 (r n).data r n ∧ ProverAsm.Statement.TranscriptTier.VecHdrAt (r n).data.dmem (reg (r n).data .r9) ⟨0, 8⟩ 0)
  named : ∀ (c : Nat) (m0 m : MachineData) (program : ProverAsm.Model.Shim.Program) (bl0 bl : List HeapBlock) (σ0 : RtState) (seg : Bool), r c = ⟨m0, Kraken.label! cpuProveLabel⟩ → OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl seg m →
    ∃ w n, FirstOnce r kp kw c w n ∧ (r n).pc = Kraken.label! executeOnceLabel ∧
      ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine b.S m0 q ∨ HeldMem σ0 (callMem tb M t m0.dmem) q) σ0 m0 callRepr b.rt (S + segRunFrame + frameSize) σ0 (callMem tb M t m0.dmem) x program bl0 true (r n).data ∧ ProverAsm.Statement.TranscriptTier.VecHdrAt (r n).data.dmem (reg (r n).data .r9) ⟨0, 8⟩ 0
  run : (∃ n, Met r (fun L ↦ ExecutorOn (OrOff (ColdEnd b Et) r) (OrOff (ColdEnd b Ep) r) Block b tb off cd S k ks ke M t x Rp L ∧
      -- `stops`
      (∀ q ∈ L, RunStop .alloc (OrOff (ColdEnd b Et) r) (OrOff (ColdEnd b Ep) r) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → ColdOrAbort Et Ep b tb off q ∨ PoolUninit b.m0.dmem ∧ BuildSetupStop Ep b tb off cd q) ∧
      -- the status of a return before `cpu::prove`'s call: `ALLOC_FAILED`
      ∀ q, EarlyBack (noRun (Block := Block)) b tb off M x q → ProverAsm.Statement.status q.data = 4) n) ∨ ∃ i, RandomEnd b V eno r i

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd kp kw k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {V : Hrk.Seen} {eno : BitVec 64}

/-- **The executor in one given execution of Prove**, for any ends `Et`, `Ep` of the two setups. -/
theorem executor_at_call_ends {Et Ep : MachineState → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hkw : Placed ExecuteExecuteWith.code kw) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from Prove's entry.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The ends of the two setups that are allowed, if the pool is not set up at the entry: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`.
    (hN : PoolUninit b.m0.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    -- The random bytes: what the single calls of the five functions that ask for them may do on `r`: they refuse, they ask for the same call again for ever, or they have no return.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ExecutorOnEach Et Ep V eno Block b tb off cd S kp kw k ks ke M R t x Rp r := by
  have b2 := B.once
  obtain rfl := I.cellEq
  have hN' : PoolUninit b.m0.dmem → SetupsEnd (OrOff (ColdEnd b Et) r) (OrOff (ColdEnd b Ep) r) b.rt tb off := fun hu ↦ by
    have e : ∀ E : MachineState → Prop, ColdEnd b E = E := fun E ↦ funext fun _ ↦ propext (and_iff_right hu)
    rw [e, e]
    exact hN hu
  -- the lanes' `Vec` at a first arrival
  have vec : ∀ {c w n : Nat} {m0 m : MachineData} {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 : RtState} {seg : Bool}, r c = ⟨m0, Kraken.label! cpuProveLabel⟩ →
      OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl seg m → FirstOnce r kp kw c w n → (r n).pc = Kraken.label! executeOnceLabel →
      ProverAsm.Statement.TranscriptTier.VecHdrAt (r n).data.dmem (reg (r n).data .r9) ⟨0, 8⟩ 0 := fun {_ _ _ m0 _ _ _ _ σ0 _} hc A hF hn ↦
    first_once_vec (V := publishVocab tb off σ0 m0 m0.dmem) (Z := callMine b.S m0) (Sc := b.S - 1024) (So := S + segRunFrame + frameSize) hkp hkw hpl hρ A.start.pre ⟨tabled_start A.start.shared.1, A.start.shared.2⟩ A.start.inputs
      A.shared.hole (fun q hq ↦ A.shared.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (by omega) (by omega) hr hc hF hn
  refine ⟨start_on_each hl hp L B I hL hmask hT0 hr h0, fun i hi ↦ (prove_first_once hl hp hkp hkw hpl L hlk hxo B I hMx hρ hr h0 hi).imp fun c h ↦ h.imp_right (Or.imp_right fun ⟨w, n, program, bl, σ0, m0, a1, a2, a3, a4⟩ ↦
    ⟨w, n, program, bl, σ0, m0, a1, a2, a3, a4, stages_of_own hfit hN' hl hm hpl hks hke L B hge h1 h2 h3 hv hex a4 hr h0 (by rw [← a3]), vec a1 a4 a2 a3⟩), fun c m0 m program bl0 bl σ0 seg hc A ↦ ?_, ?_⟩
  · obtain ⟨w, n, hF, -, hO, h⟩ := first_once_of (V := publishVocab tb off σ0 m0 m0.dmem) (Z := callMine b.S m0) (Sc := b.S - 1024) (So := S + segRunFrame + frameSize) hkp hkw hpl hρ A.start.pre ⟨tabled_start A.start.shared.1, A.start.shared.2⟩ A.start.inputs
      A.shared.hole (fun q hq ↦ A.shared.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (by omega) (by omega) hr hc
    exact ⟨w, n, hF, hO.pc, h, vec hc A hF hO.pc⟩
  refine (met_or_random hl hp L B I hL hmask hT0 hr h0 (fun _ q h hL ↦ ⟨q, hL, .inl h⟩) fun s hs ↦
    run_passes_of_started_in (μ := .each) (Block := Block) (C₀ := noRun) (md := .alloc) (Sp := AllocAbort) (W := fun q ↦ AtStop q ∨ OrOff (ColdEnd b Et) r q ∨ OrOff (ColdEnd b Ep) r q) hasAlloc_alloc hfit (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) hN'
      hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hs).imp_left fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩
  obtain ⟨h1, L', h2, h⟩ := hn
  obtain ⟨l, rfl, hl'⟩ := h2.steps h1
  rw [h0] at h hl' h2
  have hrun := runOut_of_passes hl' hv hex h B
  refine ⟨h1, _, h0 ▸ h2, ⟨hrun, hrun.joins⟩, fun q hq hs ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, r i = q := by
      rcases List.mem_cons.1 (mem_of_names h2 hq) with rfl | h
      · exact ⟨0, h0⟩
      · obtain ⟨i, -, h⟩ := List.mem_map.1 h
        exact ⟨i, h⟩
    rcases hs.allocOnly with h | h | ⟨m, Si, h1, σ, T, h, h2⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (setupStop_on h))
    · exact .inr ⟨h.on.1, m, Si, h1, σ, T, h.on.2, h2⟩
  · exact (noRun_status hv (by omega) (fun ⟨h1, h2⟩ ↦ (I.hyp.output.2.2.2.2 h1).1 (BitVec.eq_of_toNat_eq h2)) hq.ret.2.2.2.2.1).resolve_right fun h ↦ h.1 hρ

/-- **The executor in one given execution of Prove.** `TOPOLOGY`'s setup may stop at any stop entry, in the call that `r` makes (`TopoOwn`); `POOL`'s only at the named ends of `SetupEndOn`; both only if the pool is not set up at the entry. -/
theorem executor_at_call_each {Sp S0 k0 k1 kl St lib : Nat} {At : Attrs} {K : PthreadKeys} {W : MachineState → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hkw : Placed ExecuteExecuteWith.code kw) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from Prove's entry.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- `POOL`'s setup: few threads at each entry of it on `r`, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : ∀ p T, (r p).pc = Kraken.label! poolInitLabel → TopologyAt T (r p).data.dmem → T < threadCap) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off At K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
    -- The random bytes: what the single calls of the five functions that ask for them may do on `r`: they refuse, they ask for the same call again for ever, or they have no return.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ExecutorOnEach (TopoOwn r b.rt tb) (SetupEndOn kl W b.rt tb off r) V eno Block b tb off cd S kp kw k ks ke M R t x Rp r :=
  executor_at_call_ends hfit hl hm hp hcd hkp hkw hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hr h0 (fun _ ↦ setupsEnd_known hr B hfew hb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt) hL hmask hT0 hex Rp hparts

/-- **The executor in a later call of Prove, whose pool is set up at the entry**: a failed allocation is the only stop, and no premise is on `POOL`'s setup. -/
theorem executor_at_later_call_each
    -- The pool is set up at the entry.
    (hpool : ¬ PoolUninit b.m0.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hkw : Placed ExecuteExecuteWith.code kw) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from Prove's entry.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The random bytes: what the single calls of the five functions that ask for them may do on `r`: they refuse, they ask for the same call again for ever, or they have no return.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ExecutorOnEach (fun _ ↦ False) (fun _ ↦ False) V eno Block b tb off cd S kp kw k ks ke M R t x Rp r :=
  executor_at_call_ends hfit hl hm hp hcd hkp hkw hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hr h0 (fun hu ↦ absurd hu hpool) hL hmask hT0 hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.executor_at_call_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.executor_at_call_each
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.executor_at_later_call_each
