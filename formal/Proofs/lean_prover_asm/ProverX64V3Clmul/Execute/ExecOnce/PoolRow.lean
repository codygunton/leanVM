module

public import ProverX64V3Clmul.Execute.ExecOnce.RunInPool
public import ProverX64V3Clmul.Execute.ExecOnce.PoolBuildEnds
public import ProverAsm.Contract.Prove.Handoff.Start118Pool
public import ProverX64V3Clmul.Runtime.PoolSetTied
public import ProverX64V3Clmul.Execute.ExecOnce.RunsProgOf
public import ProverX64V3Clmul.Execute.ExecOnce.PoolSetupAtBuild
public import ProverX64V3Clmul.Runtime.OwnEnd
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# Which setup made the pool at the end of the build, in one given execution (x86-64)

`r` is an execution (`Trace`) with `cpu::prove`'s call at its place `c`, on an input whose run halts in the statement. The pool that the build's drains use comes from one of four places: it was there at the call; `Plan::new`'s setup in `execute_once`; the launch's setup in `segments::run`; the setup in the build.

- `PoolSet r … d`, for the memory `d` at the call: the address of the pool at the call, or of a setup of `POOL` with its call and its return on `r`. It is a defined set, no parameter;
- `PoolMadeInBuild … z n`: the setup's call and its return at places of `r` from the build's start at `z` up to `n`;
- **`pool_at_2656`**: where `r` has gone through the whole build to 2656 at `n`, each ready pool of two threads or more there is that of the setup in the build, or it is in the set that has the pool at 118;
- **`PoolAfter23`**, **`pool_after_23`**: from 23 at the place `p`, `prove_execution`'s entry, and then an end before the build, or the build's start at 118. At the entry and at 118 the pool, if there is one, is in the set. From 118 `r` has the whole build to 2656, or its first stop (`PoolBuildEnds`), and at 2656
  `pool_at_2656`. It asks for the state at 23 only, so another theorem can use it at its own 23 (`CallRow`);
- **`PoolRow`**, **`pool_row`**: `r` comes to a stop of the way to 23, or to 23 with the published run and the pool in `PoolSet`, and then `PoolAfter23`;
- **`pool_row_program`**: the same for a Rust caller's call of `cpu::prove`, from its entry. **`pool_row_program_own`**: with no free set of ends: a stop in a setup is one of `TopoOwn` or `PoolOwn`.

**With one thread** there is no pool, and the clause at 2656 says nothing (it asks for two threads).

**One thread.** The states of `r` are those of the calling thread, in the view of its memory that the trusted contracts give (LibraryView, `TCB-runtime.md`). What the pool's workers do is in it only where a call of the pool's setup or of `drain` ends (`PoolInitSpec`; `DrainSpec`, with `Late`). Nothing is said of a worker's program counter, or of what a worker writes between two such calls.

**Not said.**
- **The order of a setup of `PoolSet` and the place where the pool is seen.** The set has the setups of all of `r`, with the call and the return as places of `r` in no order. Only `PoolMadeInBuild` has the order. For a setup at a launch the chain in `CallRow` has 2006 with no pool and 2028 with the new one, in this order and before 23; for `Plan::new`'s setup no theorem has it;
- Which call before `cpu::prove`'s made a pool that is there at the call.
- That `r` runs from a setup's call to its return with no other state between: both are places of `r`, and a possible run goes from one to the other.
- Which of the setups made a given pool of the set, by its name (`Plan::new` or the launch).
- For a stop on the way to 23: that it is the first. `CallRow` has that.
- What an input does whose run fails in the statement: it comes to no build.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.X64.DispSite (SetupBack)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Layout.X64.Build.S4 (FillsTo)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Names Visits OrOff PoolSet Runs RunsBy SetupsEnd SetupsFrom Trace namedLeg TopoOwn PoolOwn)
open ProverX64V3Clmul.Runtime (holeRt)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open scoped List

@[expose] public section

/-- **The setup of `POOL` in the build gave the pool at `p`** with `T` threads: its call and its return are at places of `r` from `z` to `n`. `rt`: the build's library, which keeps the unmapped bytes at the build's start unmapped. -/
def PoolMadeInBuild [Host] (r : Nat → MachineState) (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off z n T : Nat) (p : BitVec 64) : Prop :=
  ∃ i j g, z ≤ i ∧ i ≤ j ∧ j ≤ n ∧ SetupBack rt Si tb off T (ProverAsm.Layout.X64.Build.Disp.PlAt tb off) (r i) (r j) g ∧ g.p = p

/-- **Each pool of two threads or more that is ready at the place `n`**: it was ready at the build's start at `z`, and is in `W`; or no pool was there at `z`, and the setup in the build made it. -/
def PoolFrom [Host] (r : Nat → MachineState) (W : BitVec 64 → Prop) (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off z n : Nat) : Prop :=
  ∀ (σ : RtState) (T : Nat) (p wp cell : BitVec 64) (sc : Scratches), 2 ≤ T → PoolReady σ T p wp cell sc (r n).data.dmem →
    ((∃ σz wz cz sz, PoolReady σz T p wz cz sz (r z).data.dmem) ∧ W p) ∨ (PoolUninit (r z).data.dmem ∧ PoolMadeInBuild r (holeRt rt (r z).data.dmem) Si tb off z n T p)

/-- **What `r` comes to from directive 23 of `cpu::prove` at its place `p`**, with the pool named. `W`: the set of the pools' addresses; `Ep`: the ends of the setup in the build. -/
inductive PoolAfter23 [Host] (r : Nat → MachineState) (Block : Type) (Ep : MachineState → Prop) (W : BitVec 64 → Prop) (ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (p : Nat) : Prop
  /-- `prove_execution`'s entry at `q`, and an end before the build at `n`. -/
  | ended {q n : Nat} (order : p ≤ q ∧ q ≤ n) (entry : (r q).pc = Kraken.label! proveExecutionLabel) (pool : PoolOf W (r q).data.dmem) (end_ : ∃ C, EndsBefore118 (Block := Block) AllocCause C b tb ke x program (r q).data (r n))
  /-- `prove_execution`'s entry at `q`, the build's start at `z`; from there the build to 2656 or its first stop, and each pool at 2656. -/
  | build {q z : Nat} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {σB : RtState} {a : BuildArgs} {M : BitVec 64 → Prop} (order : p ≤ q ∧ q ≤ z)
      (entry : (r q).pc = Kraken.label! proveExecutionLabel) (pool : PoolOf W (r q).data.dmem) (start : StartPoolAt W b tb off ke x pi ex.memory Rp.steps hold σB a M (r z))
      (ends : PoolBuildEnds Ep r b.rt (execStack b + 8) (b.rt.budget + 8) ke σB tb off a (r z).data z)
      (at2656 : ∀ n, PoolWholeBy r b.rt (execStack b + 8) (b.rt.budget + 8) ke σB tb off a (r z).data z n → PoolFrom r W b.rt (b.rt.budget + 8) tb off z n)

/-- **What the execution `r` comes to from `cpu::prove`'s call at its place `c`**, with the pool named, for a run `y`, `es` of the program that the statement's executor `ex` agrees with. `W`: the set of the pools' addresses; `Ep`: the ends of the setup in the build. -/
inductive PoolRow [Host] (r : Nat → MachineState) (Block : Type) (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (Et Ep : MachineState → Prop) (W : BitVec 64 → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (H0 : BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (y : WalkState GPow) (es : List Emit) (c : Nat) : Prop
  /-- A stop of the way from the call to 23. -/
  | stopped {n : Nat} (order : c ≤ n) (stop : WayStopOf md Et Ep b tb off (r n))
  /-- 23 at `p` with the pool in `W`, and what follows it. With `PoolSet` for `W` the setup is one that `r` calls; it is not said that it is before `p`. -/
  | published {p : Nat} (order : c ≤ p) (mid : MidPoolOf W PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m H0 x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ (r p)) (after : PoolAfter23 r Block Ep W ke b tb off x Rp program p)

/-- **At a given 118 of `r`, the place `z`**: what `PoolSetupStartAt` has, and each pool of two threads or more that is ready at 2656: it was ready at `z`, or no pool was there and the setup in the build made it. No set of addresses is named. It has the form of what `CallPath` says of the build's start. -/
def PoolStartRow [Host] (Ep : MachineState → Prop) (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (ke : Nat) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (z : Nat) (σ : RtState) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (M : BitVec 64 → Prop) : Prop :=
  PoolSetupStartAt Ep r b ke tb off x z σ pi hold a M ∧
    ∀ n, PoolWholeBy r b.rt (execStack b + 8) (b.rt.budget + 8) ke σ tb off a (r z).data z n → PoolFrom r (fun _ ↦ True) b.rt (b.rt.budget + 8) tb off z n

end

public section

section
variable [Host] {L : List MachineState} {E : List MachineState → Prop} {Call : Nat → MachineState → Prop} {Done : Nat → MachineState → MachineState → Prop} {K : MachineState → MachineState → List MachineState → List MachineState → Prop} {k : Nat}

omit [Host] in
/-- With no stop the fills' chain has its end. -/
private theorem fillsTo_last : ∀ {n t : Nat} {C : List MachineState}, FillsTo L Call Done (fun _ ↦ False) E n t C → ∃ C', E C'
  | 0, _, C, h => ⟨C, h⟩
  | _ + 1, _, _, h => by
    obtain ⟨_, -, h⟩ := h
    obtain ⟨-, _, -, h⟩ := h.resolve_left id
    obtain ⟨-, h⟩ := h.resolve_left id
    exact fillsTo_last h

/-- With no stop the build's chain has its end. -/
private theorem cutsFills_last {Win : MachineData → Prop} {Ks : MachineData → MachineData → Prop} {D : List MachineState} (h : CutsFills (fun _ ↦ False) k Win Ks Call Done (fun _ ↦ False) K L D) : ∃ w e C, K w e L C := by
  obtain ⟨w, -, h⟩ := h
  obtain ⟨-, _, -, h⟩ := h.resolve_left id
  obtain ⟨-, h⟩ := h.resolve_left id
  obtain ⟨C, e, -, h⟩ := fillsTo_last h
  exact ⟨w, e, _, (h.resolve_left id).2⟩

end

variable [Host] {r : Nat → MachineState}

/-- **`POOL` is not set up at `cpu::prove`'s entry, if it is not at the call**: the shared memory of the call has the history since the entry (`ThreadsStep`). -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.AtProve.uninit {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (A : AtProve b tb cell off Hm x σ program bl m) (hu : PoolUninit m.dmem) : PoolUninit b.m0.dmem :=
  Classical.byContradiction fun hn ↦ by
    obtain ⟨_, _, hv, -⟩ := vocab_iff.1 A.shared.shared.1
    exact (hv.thr.2 hn).2 hu

/-- **The pool at 2656**: that of the setup in the build, or the one that was there at 118. -/
theorem pool_at_2656 {W : BitVec 64 → Prop} {rt : Runtime} {S Si k z n : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {a : BuildArgs} (h : PoolWholeBy r rt S Si k σ tb off a (r z).data z n) (hW : PoolOf W (r z).data.dmem) :
    PoolFrom r W rt Si tb off z n := by
  obtain ⟨d, rfl, -, L, hN, h⟩ := h
  intro σ1 T1 p wp cell sc h2 hp
  rcases h with ⟨T, pool, w, s, -, -, h0, -, h⟩ | ⟨hcold, T, -, -, h⟩
  · obtain ⟨_, e, _, he, σ', lines, hD, -⟩ := cutsFills_last h
    subst he
    have hD := hD.2.2.1
    obtain rfl := topologyAt_unique hp.1.1 hD.1.1
    obtain ⟨rfl, -⟩ := (PoolWords.of_ready hD h2).eq hp h2
    exact .inl ⟨⟨_, _, _, _, h0⟩, hW.ready h0 h2⟩
  · obtain ⟨_, e, _, he, -, s, q, g, h9, h10, -, hall⟩ := cutsFills_last h
    subst he
    obtain ⟨rfl, rfl, -⟩ := hall _ _ _ _ _ _ hp
    have hv : Visits (fun i ↦ r (z + i)) 0 [⟨(r z).data, Host.addrOf (k + 118)⟩, s, q, r (z + d)] (0 + d) := Names.visits (t := fun i ↦ r (z + i)) (p := 0) (d := d) hN h10
    obtain ⟨j0, -, -, i, -, rfl, j, h3, rfl, l, h4, -, h5⟩ := hv
    have h5 : l ≤ 0 + d := h5
    exact .inr ⟨hcold, z + i, z + j, g, by omega, by omega, by omega, h9, rfl⟩

theorem PoolSetupStartAt.row {Ep : MachineState → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {ke : Nat} {tb : BitVec 64} {off : Nat} {x : ProverAsm.Statement.Input} {z : Nat} {σ : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}
    (h : PoolSetupStartAt Ep r b ke tb off x z σ pi hold a M) : PoolStartRow Ep r b ke tb off x z σ pi hold a M :=
  ⟨h, fun _ hn ↦ pool_at_2656 hn fun _ _ _ ↦ trivial⟩

section
variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke k ks kw c : Nat} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {Et Ep : MachineState → Prop} {ex : Execution x.prog} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}

/-- **From 23 at the place `p` of `r`** (`hent`: each run comes from there to `prove_execution`'s entry with the published run and the pool in `W`), for a run `y`, `es` that agrees with the statement's executor. -/
theorem pool_after_23 {So P p : Nat} {Hm : DataMem → BitVec 64 → Prop} {W : BitVec 64 → Prop}
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    -- The input, and the statement's executor halts, with the facts on its replay.
    (hv : ProverAsm.Statement.ValidInput x) (hex : x.execution = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The state at `cpu::prove`'s call, the program's run, and its pages.
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hser : SerialRun x program m1 y es) (hP : (serialExec (Block := Block) program y es).mem.pages ≤ P)
    (hent : Eventually (step1 Host.exe) (fun st ↦ AtExecutionWith (OwnBlocks σ (Hm m.dmem)) (lateCallees (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩) (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st ∧
      TablesBuilt st.data.dmem ∧ PoolOf W st.data.dmem) (r p))
    -- `r` is one execution, and the ends of the setups on it.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hN : PoolUninit b.m0.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) :
    PoolAfter23 r Block Ep W ke b tb off x Rp program p := by
  have K := runCode hl hm hke
  have b1 := B.build
  have hS : execStack b = b.S - 3968 := rfl
  -- `prove_execution`'s entry
  obtain ⟨q, hpq, hE, htab, hpool⟩ := hent.along_trace hr hbase rfl
  let C := lateCallees (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩
  -- the build's start, or an end before it
  obtain ⟨z, hqz, h⟩ := (start118_pool (C := C) hasAlloc_alloc K L E B hv (runsProg_of_serial (C := C) hv A.made hser hex Rp hparts hP rfl) A hE htab hpool).along_trace hr hbase rfl
  rcases h with ⟨pi, hold, σB, a, M, h, hback⟩ | h
  swap
  · exact .ended ⟨hpq, hqz⟩ hE.1 hpool ⟨C, h⟩
  obtain ⟨hz, F, R, hpow, hR, hS', h118⟩ := id h
  have hB := ColdLibsDf.of_contracts (S := execStack b + 8) B.contracts B.df (by omega) B.worker
  exact .build ⟨hpq, hqz⟩ hE.1 hpool h (pool_build_ends hr hbase (show r z = ⟨(r z).data, Host.addrOf (ke + 118)⟩ by rw [← hz]) (fun hu d ↦ poolInitIn_hole ((hN (hback hu)).pool (Nat.le_add_right _ 8) hB.pool hB.df) d) (fun _ h ↦ h.on) K F hB hpow R hR hS')
    fun _ h ↦ pool_at_2656 h h118

/-- **The pools of one execution from `cpu::prove`'s call to the end of the build**, with their addresses in the set of this execution. **Limit**: a setup of `PoolSet` is one that `r` calls; the text does not say that it is before the place where the pool is seen. `hrun`: the call at `c` is on a run from `b`'s entry. -/
theorem pool_row {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Hm : DataMem → BitVec 64 → Prop}
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The input, and the statement's executor halts, with the facts on its replay.
    (hv : ProverAsm.Statement.ValidInput x) (hex : x.execution = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The state at `cpu::prove`'s call, and the program's run.
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hs : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) (hb : TablesBuilt m.dmem) (hser : SerialRun x program m1 y es)
    -- `r` is one execution, with the call at the place `c`.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hrun : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r c)) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`.
    (hN : PoolUninit b.m0.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) :
    PoolRow r Block md Et Ep (PoolSet r b.rt tb off m.dmem) kp ke b tb off (Hm m.dmem) x Rp σ program bl m y es c := by
  -- the calls of `execute_once`, on the states of `r`
  have hrun : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! cpuProveLabel⟩ := by rwa [← hc]
  obtain ⟨n, -, Ls, hM, h⟩ := ((runCalls_pool (Block := Block) (W := PoolSet r b.rt tb off m.dmem) (tp := false) (μ := .each) (C := []) (a0 := ⟨m, Kraken.label! cpuProveLabel⟩) hrun hmd (.of_setups fun hu ↦ hN (A.uninit hu)) nofun
    (fun hu ↦ (hN (A.uninit hu)).poolEnds.on_tied (Et := OrOff Et r) fun _ h ↦ .inr h) DispKit.poolOf_start hl hm hke hkp hpl hks hkw B hge h1 h2 h3 A hs hld hb hv hser).each).met_from hr hc ((congrArg (·.data.fsBase) hc).symm.trans ((hr.base c).trans hbase))
  by_cases hstop : ∃ q ∈ Ls, WayStopOf md (OrOff Et r) (OrOff Ep r) b tb off q
  · obtain ⟨q, hq, h⟩ := hstop
    obtain ⟨j, -, rfl, -⟩ : Visits (fun i ↦ r (c + i)) 0 [q] (0 + n) := Names.visits (t := fun i ↦ r (c + i)) (p := 0) (d := n) hM (List.singleton_sublist.2 hq)
    exact .stopped (Nat.le_add_right c j) (h.imp_right fun h ↦ h.imp (fun ⟨S, h1, h2, σ, h⟩ ↦ ⟨S, h1, h2, σ, h.1.on, h.2⟩) fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, h.1.on, h.2⟩)
  -- with no stop the chain has 23
  obtain ⟨_, -, -, _, -, h⟩ := h.stops (Stop' := fun _ ↦ False) fun q hq h ↦ hstop ⟨q, hq, h⟩
  obtain ⟨_, -, -, _, -, -, _, h⟩ := h.resolve_left id
  obtain ⟨_, _, -, h⟩ := h.last
  obtain ⟨_, p, hp, hA⟩ : ∃ D p, D ++ [p] <+ Ls ∧ MidPoolOf (PoolSet r b.rt tb off m.dmem) PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ p := by
    rcases (h.resolve_left id).2 with ⟨-, p, hp, hA⟩ | ⟨-, _, _, _, -, -, -, _, -, h⟩
    · exact ⟨_, p, hp, hA⟩
    · obtain ⟨-, _, _, _, _, -, -, _, -, h⟩ := h.resolve_left id
      obtain ⟨-, _, -, -, p, hp, hA⟩ := h.resolve_left id
      exact ⟨_, p, hp, hA⟩
  obtain ⟨j, -, rfl, -⟩ : Visits (fun i ↦ r (c + i)) 0 [p] (0 + n) := Names.visits (t := fun i ↦ r (c + i)) (p := 0) (d := n) hM ((List.sublist_append_right _ _).trans hp)
  have hA : MidPoolOf (PoolSet r b.rt tb off m.dmem) PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ (r (c + j)) := hA
  obtain ⟨-, P, ebl, kbl, σO, HO, hNP, -, hent⟩ := id hA
  exact .published (Nat.le_add_right c j) hA (pool_after_23 (Block := Block) hl hm hke L E B hv hex Rp hparts A hser hNP.1 (hent.mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.execution (C := lateCallees (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩) rfl, h2, h3⟩) hr hbase hN)

end

section
variable {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke k ks kw T : Nat} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {Et Ep : MachineState → Prop} {rt : Runtime} {ex : Execution x.prog} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {H : BitVec 64 → Prop} {m : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}

/-- **The same for one execution of a Rust caller's call of `cpu::prove`**, from its entry. `T`: the stack below the call. **Limit**: a setup of `PoolSet` is one that `r` calls; the text does not say that it is before the place where the pool is seen. -/
theorem pool_row_program {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} (hmd : md.Ok x.adv)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The input, and the statement's executor halts, with the facts on its replay.
    (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : x.execution = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The state at the call, the program is the input's, and its run.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed, as in `pool_row`.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off) :
    PoolRow r Block md Et Ep (PoolSet r rt tb off m.dmem) kp ke (progCtx kp rt T σ m) tb off H x Rp σ program bl m y es 0 :=
  pool_row (b := progCtx kp rt T σ m) (Hm := fun _ ↦ H) hmd hl hm hke hkp hpl hks hkw L E B hge h1 h2 h3 hv hex Rp hparts (I.atProve hM kp) (publish_start I.pre I.shared I.apart hρ L.path) I.loaded I.tables hser hr hbase
    (by rw [h0]; exact .refl _) (h0.trans (by rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hkp.label (j := 0) rfl])) hN

/-- **The same with no free set of ends**: a stop in a setup has its call on `r` (`TopoOwn`, `PoolOwn`). **Limit**: a setup of `PoolSet` is one that `r` calls; the text does not say that it is before the place where the pool is seen. -/
theorem pool_row_program_own
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The input, and the statement's executor halts, with the facts on its replay.
    (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : x.execution = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The state at the call, the program is the input's, and its run.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩) :
    PoolRow r Block .alloc (TopoOwn r rt tb) (PoolOwn r rt tb off) (PoolSet r rt tb off m.dmem) kp ke (progCtx kp rt T σ m) tb off H x Rp σ program bl m y es 0 :=
  pool_row_program (md := .alloc) hf hl hm hke hkp hpl hks hkw L E B hge h1 h2 h3 hv hρ hex Rp hparts I hM hser hr hbase h0 fun _ ↦ setupsEnd_run (b := progCtx kp rt T σ m) hr hbase B

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_2656
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_after_23
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_row
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_row_program
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_row_program_own
