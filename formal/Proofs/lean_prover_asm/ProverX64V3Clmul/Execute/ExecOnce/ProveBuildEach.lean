module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
public import ProverX64V3Clmul.Execute.ExecOnce.StartTrace
import ProverX64V3Clmul.Execute.ExecOnce.CommitReadyOn
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverX64V3Clmul.Runtime.MetPlaces
import ProverAsm.Heavy

/-!
# The build in one execution of Prove, with one pool and one witness and each stop before the next cut (x86-64)

**`prove_build_each`**: `r` is one execution from Prove's entry, which goes on as long as the machine can step. One of these holds (`BuildOrEnd`).

- **`r` comes to the build's start** (118, `BuildStart`), after `prove_execution`'s entry, and from there `BuildPlaces` holds. It has the clauses in the order of the run, each at a place that is not before the last one: the window (1856), or a stop of the build; from the window the
  join of the lanes' fill (2009), or a stop; from the join the build's end (2656), or a stop; from there the end of the trace's drop (2658). A stop of the build stands after the cuts named before it, and no place from the last cut up to the stop is at the next cut with
  its claim (`CutOrStop`): a run that comes to a cut with its claim stops, if at all, before it. At the stop `r` is at a stop of the build (`StopAt`); there or later at a stop entry of the build's own run (`StopEntry`). The trace's drop has no stop (`dropTrace_nostop`).
  **At 2656 and at 2658 there is one state of the pool, one set of scratches and one witness**: for them the packet at both, the regions that the drop needs at 2656 (`LendOff`, `Regions`), and at 2658 all that the next stage gets (`AtCommit`). With one thread there is no pool, and
  `pool` and `wp` stand for nothing.
- **`r` is at no state at 118 with the facts of `BuildStart`.** Then Prove returned at a place of `r` before `cpu::prove`'s call (`EarlyBack`; status 4 where the callees have no run, by `noRun_status`), or with status 18 (`LateBack`); or `r` is at a state that `RunStop` lists, at the least place with such
  a state.

**A stop in a setup** (`TopoOwn`, `PoolOwn`) is one of two. `own`: it is the entry of a call of the setup that `r` makes; `r` never returns from this call, and comes to a stop at a later place. `other`: `r` made a call of the setup that returned, and another way through this call comes to
the named state before it returns. That `r` is at this state inside the call is not said.

`BuildStart.retained` has the same places with no tie of a stop to the cuts before it (each a cut or a stop at some place from the last), and also `EndCut` at 2656: the state at 2658, or a failed allocation, for each way on from there.

**The premises** are those of `prove_run`. `hmd`: with `md = .alloc` no instruction's hints may look at more than `2 ^ 30 - 8` cells (`eventsFit`); with `md = .any` this is not asked. `md` concerns only the second case.

`start`'s contract is asked at the one call that Prove makes (`StartEnds`); `startEnds_of_keys` gives it from the random keys for memory with the path's constant
(`StartK/RandomStateMasked.lean`).

**Not said.**
- That a place before a stop is not at a cut's address: only that it is not there with the cut's claim (the window's `WindowAt`, the words at 2009, `PacketPlaces` at 2656). The run lemmas can not say more: the build calls library code (allocation, `POOL`'s setup,
  the fills' drains) whose contracts say how a call ends, not through which addresses it runs, so a call may pass a cut's address before it returns. So a run that is at a cut's address without its claim and stops later meets the stop's case. The open way to
  close it names the stop by its call site: the return word that `prove_execution` pushed, below its frame, is that of a call before the cut. It needs the stop side of `SpecOrStop` to keep the caller's frame up to the stop; today it says only `AtStop`.
- That a failed allocation is one of the build. It is a label and a register (`AllocationStop`); the stop entry that `StopAt` asks at its place or later can be any such state.
- That a stop is the first one, or that `r` comes to no later cut after it. In the second case, that `r` is at no state at 118 at all.
- That the call of `cpu::prove` in `BuildStart` is a place of `r`.
- That `r` itself makes the call of `layout_of`, or of the build's setup of `POOL`, that a stop names: it is a call of a run that is possible from the entry, or from 118.
- What Prove does where a request for random bytes is refused: the contract of `start` (`hstart`) has no such end. Why an allocation fails: a failed allocation is said by the addresses of labels. Anything after 2658.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Commit.X64.Ood.Entry (LendOff)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.Commit (off)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (RunTo SetupStop OwnEnd OwnEnd.from PoolInitIn Trace EachTrace Runs TopoOwn PoolOwn OrOff Visits CanIn namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf HeadsOnOf.map)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open scoped List

@[expose] public section

/-- **The build's start `s` (118) after `prove_execution`'s entry `q`**, with the arguments `a` of the run of the statement's executor (`img`, `steps`) and the memory `M` that the process keeps: `Entry`, what the build asks more (`BuildRest`), the program's tables of powers, and what the
run has kept since a call of `cpu::prove` (at `m0`, with the runtime at `σ0`). -/
def BuildStart [Host] (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff cd : Nat) (x : ProverAsm.Statement.Input) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (q s : MachineState)
    (σ : RtState) (M : BitVec 64 → Prop) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) : Prop :=
  let S := execStack b + 8
  q.pc = Host.addrOf cd ∧ s.pc = Host.addrOf (cd + 118) ∧ ProverAsm.Contract.Prove.Handoff.Entry b.rt S σ tb tlsOff x (reg q.data .r8) img steps hold a s.data ∧ BuildRest S σ tb tlsOff a s.data ∧
    ProgramPowersAt σ s.data.dmem ∧
    ∃ (Z R H' : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (n unit cap : Nat) (buf : BitVec 64) (t : Option Hints.GPowHdr), ExecLoaded Z σ0 m0 tb tlsOff ∧ CallImage proveImageAll σ0 tb tlsOff n unit R buf cap m0 ∧
      EntryBlocks b H H' σ0 m0 ∧ ReadyFrom Z σ0 m0 σ tb tlsOff M s.data ∧ BuildFrom Z σ0 m0 S σ tb M t a s.data ∧ BlocksFrom (OwnBlocks σ0 H') m0 σ M a s.data

/-- **The packet at the build's end, at the place `i` of `r` (2656), and at the end of the trace's drop, at a later place `j` (2658)**, for one state of the pool (with one thread there is none), one set of scratches and one witness `w` that the model builds
from the arguments `a`. At `i` also the regions that the drop needs; at `j` also all that the next stage gets (`AtCommit`). `m`: the build's start; `cut`: the window. -/
def PacketPlaces [Host] (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff cd : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m cut : MachineData) (i : Nat) : Prop :=
  let S := execStack b + 8
  ∃ σb T pool wp sc chunk w, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
    TraceAt (r i).data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
    let freed := traceBlocks (r i).data.dmem (proveBuildLoc.trace m)
    freed = traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ∧
    PacketAt b.rt S σb tb tlsOff x pi a hold freed m cut T pool wp sc w (r i).data ∧ (ProgramPowersAt σb (r i).data.dmem ∧ TablesBuilt (r i).data.dmem) ∧
    LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed (r i).data ∧ Regions σb (r i).data S ((proveBuildLoc.trace m, 224) :: freed) ∧
    ∃ j, i ≤ j ∧ (r j).pc = Host.addrOf (cd + 2658) ∧ ∃ σd, σd.live = freed.foldl List.erase σb.live ∧
      PacketAt b.rt S σd tb tlsOff x pi a hold [] m cut T pool wp sc w (r j).data ∧ (ProgramPowersAt σd (r j).data.dmem ∧ TablesBuilt (r j).data.dmem) ∧
      witnessBlocks (r j).data.dmem (proveBuildLoc.witness m) = witnessBlocks (r i).data.dmem (proveBuildLoc.witness m) ∧
      layoutBlocks a.layout (r j).data.dmem (frameAt m 1896) = layoutBlocks a.layout (r i).data.dmem (frameAt m 1896) ∧
      gPowBlocks (r j).data.dmem = gPowBlocks (r i).data.dmem ∧
      AtCommit b H S cd tb tlsOff x pi hold a m cut σd T pool wp sc w (r j)

/-- **A stop of the build from its start `m`** (118), at a stop entry: a failed allocation; or, with no pool at 118 and two threads or more, a stop entry that a run from the entry of `POOL`'s setup reaches, which a run from 118 reaches. A failed allocation is a label and a register: `st` can be such a
state at any place, also after the build. -/
def StopEntry [Host] (cd : Nat) (m : MachineData) (st : MachineState) : Prop :=
  AllocationStop st ∨ PoolUninit m.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T m.dmem) ∧ SetupStop st ∧
    ∃ setup : MachineData, RunTo Host.exe ⟨m, Host.addrOf (cd + 118)⟩ ⟨setup, Kraken.label! poolInitLabel⟩ ∧ RunTo Host.exe ⟨setup, Kraken.label! poolInitLabel⟩ st

/-- **The execution `r` is at a stop of the build from `m` at the place `i`.** In the setup of `POOL` (`PoolOwn`, case `own`) this can be the setup's entry, in a call that `r` makes and never returns from. In each case `r` is at a stop entry (`StopEntry`) at `i` or later. -/
def StopAt [Host] (r : Nat → MachineState) (rt : Runtime) (cd : Nat) (tb : BitVec 64) (tlsOff : Nat) (m : MachineData) (i : Nat) : Prop :=
  BuildStopOf (PoolOwn r rt tb tlsOff) rt cd tb tlsOff m (r i) ∧ ∃ n, i ≤ n ∧ StopEntry cd m (r n)

/-- **At a place `j` from `i`: the cut (`Cut j`, and from there `Then j`), or a stop (`Stop j`) with no place from `i` up to `j` at the cut.** So a run that comes to the cut stops, if at all, before it. -/
def CutOrStop (Stop Cut Then : Nat → Prop) (i : Nat) : Prop :=
  ∃ j, i ≤ j ∧ (Stop j ∧ (∀ k, i ≤ k → k ≤ j → ¬ Cut k) ∨ Cut j ∧ Then j)

/-- **The build in the execution `r` from its start at the place `i1`** (118), with the arguments `a`: the window (1856), from there the join (2009), from there the build's end (2656) with `PacketPlaces`; each cut
or a stop of this build (`Stop`, `StopAt`) with no place before it, from the last cut on, at this cut (`CutOrStop`). `pi`: the public input. -/
def BuildPlaces [Host] (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff cd : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (σ : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (i1 : Nat) : Prop :=
  let S := execStack b + 8
  let m := (r i1).data
  let Stop := StopAt r b.rt cd tb tlsOff m
  CutOrStop Stop (fun i2 ↦ (r i2).pc = Host.addrOf (cd + 1856) ∧ ∃ σw, WindowAt b.rt S σ σw tb tlsOff a m (r i2).data)
    (fun i2 ↦ CutOrStop Stop (fun i3 ↦ (r i3).pc = Host.addrOf (cd + 2009) ∧ ProverAsm.Statement.Commit.KsAt (r i3).data.dmem (stateBase (r i2).data) (keccakInputsOf a.blocks (shape a).n).toList)
      (CutOrStop Stop (fun i4 ↦ (r i4).pc = Host.addrOf (cd + 2656) ∧ PacketPlaces r b H tb tlsOff cd x pi hold a m (r i2).data i4) fun _ ↦ True) i2) i1

/-- **What one execution `r` of Prove from `b` came to**: the build's start and from there `BuildPlaces`; or `r` is at no state at 118 with `BuildStart`, and Prove returned before `cpu::prove`'s call, or with status 18, or `r` is at a state that `RunStop` lists, at the least place with such a state.
`M`, `t`: the memory of an earlier call and `TABLES` at the call. `Rp`: the replay of the statement's execution `ex`. -/
def BuildOrEnd [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (tlsOff cd : Nat) (M : BitVec 64 → Prop) (t : Option Hints.GPowHdr) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (r : Nat → MachineState) : Prop :=
  let Start := fun i0 i1 ↦ BuildStart b (sharedMem tb M t) tb tlsOff cd x ex.memory Rp.steps (r i0) (r i1)
  let Ends := fun i ↦ RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb tlsOff) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb tlsOff cd (r i)
  (∃ i0 i1 σ M' hold a, i0 ≤ i1 ∧ Start i0 i1 σ M' hold a ∧ BuildPlaces r b (sharedMem tb M t) tb tlsOff cd x (reg (r i0).data .r8) σ hold a i1) ∨
    (∀ i0 i1 σ M' hold a, i0 ≤ i1 → ¬ Start i0 i1 σ M' hold a) ∧
      ((∃ i, EarlyBack C₀ b tb tlsOff M x (r i)) ∨
        (∃ i program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb tlsOff M t x program y es (r i)) ∨
        ∃ i, Ends i ∧ ∀ j < i, ¬ Ends j)

/-- **`BuildOrEnd`, or `start` got no random bytes and `r` is at no state at 118 with `BuildStart`**: at a place `i` of `r` the system refused them (`StartRefusedAt`), or they are asked again for
ever (`StartEndlessAt`), or a request has no answer (`StartBlockedAt`). `V`: the calls that count as requests; `e`: the address of `errno`. -/
def BuildOrStartEnd [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (tlsOff cd : Nat) (M : BitVec 64 → Prop) (t : Option Hints.GPowHdr)
    (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64) (r : Nat → MachineState) : Prop :=
  BuildOrEnd md C₀ b tb tlsOff cd M t x Rp r ∨
    (∀ i0 i1 σ M' hold a, i0 ≤ i1 → ¬ BuildStart b (sharedMem tb M t) tb tlsOff cd x ex.memory Rp.steps (r i0) (r i1) σ M' hold a) ∧
      ∃ i, ProverX64V3Clmul.Shim.StartK.StartRefusedAt b V e r i ∨ ProverX64V3Clmul.Shim.StartK.StartEndlessAt b e r i ∨ ProverX64V3Clmul.Shim.StartK.StartBlockedAt b r i

end

public section

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {H H' M : BitVec 64 → Prop} {σ σ0 σd σb : RtState} {m0 m cut : MachineData} {tb : BitVec 64} {tlsOff cd S : Nat} {t : Option Hints.GPowHdr}
  {a : BuildArgs} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {Z R : BitVec 64 → Prop} {buf : BitVec 64} {n unit cap : Nat} {f : MachineState}

/-- A stop of the build that is a state of `r` has its setup's end in the set itself. -/
private theorem buildStop_on {Ep : MachineState → Prop} {rt : Runtime} {r : Nat → MachineState} {i : Nat} (h : BuildStopOf (OrOff Ep r) rt cd tb tlsOff m (r i)) : BuildStopOf Ep rt cd tb tlsOff m (r i) :=
  h.imp_right fun ⟨h1, h2, Si, h3, σ, T, h⟩ ↦ ⟨h1, h2, Si, h3, σ, T, h.1.on, h.2⟩

/-- **A stop of the build at the place `i` of `r` has a stop entry at `i` or later**, in the build's own run. -/
private theorem stopAt_of {rt : Runtime} {r : Nat → MachineState} {i1 i : Nat} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb tlsOff) (hs : r i1 = ⟨m, Host.addrOf (cd + 118)⟩) (hle : i1 ≤ i)
    (h : BuildStopOf (OrOff (PoolOwn r rt tb tlsOff) r) rt cd tb tlsOff m (r i)) : StopAt r rt cd tb tlsOff m i := by
  replace h := buildStop_on h
  refine ⟨h, ?_⟩
  rcases h with h | ⟨h1, h2, _, -, _, _, h3, ms, -, h4, h5⟩
  · exact ⟨i, Nat.le_refl _, .inl h⟩
  rcases OwnEnd.from hr hbase (fun g : { S : Nat // rt.budget ≤ S } × RtState × Nat ↦ (hdk.pool.up g.1.2) g.2.1 g.2.2) h3 with ⟨p, _, n, a1, -, a3, a4, a5⟩ | ⟨p, _, n, hE, a3, -, -, a5⟩
  · have hp : r p = ⟨(r p).data, Kraken.label! poolInitLabel⟩ := by rw [← a3.1]
    have hn := (hr.runs a4).runTo
    rw [hp] at hn
    have hb := (hr.runs (Nat.le_trans hle a1)).runTo
    rw [hs, hp] at hb
    exact ⟨n, Nat.le_trans a1 a4, .inr ⟨h1, h2, .inr ⟨_, hn, hp ▸ a5.1⟩, _, hb, hn⟩⟩
  · have hp : r p = ⟨(r p).data, Kraken.label! poolInitLabel⟩ := by rw [← a3.1]
    exact ⟨i, Nat.le_refl _, .inr ⟨h1, h2, .inr ⟨_, hp ▸ a5.runTo, hp ▸ hE⟩, ms, h4.runTo, h5.runTo⟩⟩

/-- **From the build's start on, each cut at its place, with `EndCut` at 2656.** -/
theorem BuildStart.retained {r : Nat → MachineState} {i0 i1 κ Sw So : Nat} {cell : BitVec 64} {img : MemoryImage κ} {steps : Array Step} (h : BuildStart b H tb tlsOff cd x img steps (r i0) (r i1) σ M hold a) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp)
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (B : ProveLibraryDf b.rt b.S Sw So tb cell tlsOff) :
    let S := execStack b + 8
    let pi := reg (r i0).data .r8
    let m := (r i1).data
    let Stop := StopAt r b.rt cd tb tlsOff m
    ∃ i2, i1 ≤ i2 ∧ (Stop i2 ∨ (r i2).pc = Host.addrOf (cd + 1856) ∧ (∃ σw, WindowAt b.rt S σ σw tb tlsOff a m (r i2).data) ∧
      ∃ i3, i2 ≤ i3 ∧ (Stop i3 ∨ (r i3).pc = Host.addrOf (cd + 2009) ∧ ProverAsm.Statement.Commit.KsAt (r i3).data.dmem (stateBase (r i2).data) (keccakInputsOf a.blocks (shape a).n).toList ∧
        ∃ i4, i3 ≤ i4 ∧ (Stop i4 ∨ (r i4).pc = Host.addrOf (cd + 2656) ∧ EndCut b.rt S cd tb tlsOff x pi hold a m (r i2).data (r i4) ∧ PacketPlaces r b H tb tlsOff cd x pi hold a m (r i2).data i4))) := by
  obtain ⟨-, h118, F, hR, hpow, Z, R, H', σ0, m0, n, unit, cap, buf, t, hLd, hI, E, hfrom, hbuild, hblocks⟩ := h
  have b1 := B.build
  have hB : ColdLibsDf b.rt (execStack b + 8) b.rt.budget (b.rt.budget + 51888) (max b.rt.budget 39656) b.rt.budget (b.rt.budget + 8) tb tlsOff :=
    ColdLibsDf.of_contracts B.contracts B.df (by show b.rt.budget + 124488 ≤ b.S - 3968 + 8; omega) B.worker
  have hE := (setupsEnd_run hr hbase B).hole B.df (Nat.le_add_right _ 8) (pool_at_build B)
  have hs : r i1 = ⟨(r i1).data, Host.addrOf (cd + 118)⟩ := by rw [← h118]
  have stop : ∀ {i : Nat}, i1 ≤ i → BuildStopOf (OrOff (PoolOwn r b.rt tb tlsOff) r) b.rt cd tb tlsOff (r i1).data (r i) → StopAt r b.rt cd tb tlsOff (r i1).data i :=
    stopAt_of hr hbase B.df hs
  obtain ⟨i2, a2, h⟩ := (packets_retained_all_ends (fun _ ↦ hE) (runCode hl hm hcd) F hB hpow hR hfrom.ready hfrom.safe).along_trace hr hbase hs
  refine ⟨i2, a2, h.imp (stop a2) fun ⟨p2, σw, hw, h⟩ ↦ ⟨p2, ⟨σw, hw⟩, ?_⟩⟩
  obtain ⟨i3, a3, h⟩ := h.along_trace hr hbase rfl
  refine ⟨i3, a3, h.imp (stop (Nat.le_trans a2 a3)) fun ⟨p3, hk, h⟩ ↦ ⟨p3, hk, ?_⟩⟩
  obtain ⟨i4, a4, h⟩ := h.along_trace hr hbase rfl
  refine ⟨i4, a4, h.imp (stop (Nat.le_trans a2 (Nat.le_trans a3 a4))) fun ⟨p4, h⟩ ↦ ⟨p4, h.endCut, ?_⟩⟩
  obtain ⟨σb, T, pool, wp, sc, chunk, w, c1, c2, c3, c4, c5, -, c6, c7, c8, -, -, -, -, h⟩ := h
  obtain ⟨i5, a5, p5, σd, d1, d2, d3, d4, d5, d6, d7, _, d8, d9, d10⟩ := h.along_trace hr hbase rfl
  exact ⟨σb, T, pool, wp, sc, chunk, w, c1, c2, c3, c4, c5, c6, c7, c8, i5, a5, p5, σd, d1, d2, d4, d5, d6, d7,
    AtCommit.of_packet c1 c2 p5 d2 d3 d4 d8 d9 d10 hLd hI E hfrom hbuild hblocks hR.image⟩

omit [Host] in
/-- **`CutOrStop` from a place with the cut or a stop**, by the first such place. `hT`: a stop at a place `n` gives `Then` at each place up to `n`, so no place before a stop is at the
cut. -/
theorem CutOrStop.of_exists {Stop Cut Then : Nat → Prop} {i : Nat} (h : ∃ j, i ≤ j ∧ (Stop j ∨ Cut j ∧ Then j)) (hT : ∀ k n, k ≤ n → Stop n → Then k) :
    CutOrStop Stop Cut Then i := by
  classical
  have he : ∃ d, Stop (i + d) ∨ Cut (i + d) ∧ Then (i + d) := let ⟨j, hj, h⟩ := h; ⟨j - i, by rwa [Nat.add_sub_of_le hj]⟩
  refine ⟨i + Nat.find he, Nat.le_add_right _ _, ?_⟩
  by_cases hc : Cut (i + Nat.find he) ∧ Then (i + Nat.find he)
  · exact .inr hc
  have hs := (Nat.find_spec he).resolve_right hc
  refine .inl ⟨hs, fun k hk hkj hck ↦ ?_⟩
  have hTk := hT k _ hkj hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_add_le_add_left hkj) with hd | rfl
  · exact Nat.find_min he hd (.inr ⟨hck, hTk⟩)
  · exact hc ⟨hck, hTk⟩

omit [Host] in
/-- `CutOrStop` from a stop at the place `n`. -/
theorem CutOrStop.of_stop {Stop Cut Then : Nat → Prop} {i n : Nat} (hn : i ≤ n) (hs : Stop n) (hT : ∀ k n, k ≤ n → Stop n → Then k) : CutOrStop Stop Cut Then i :=
  CutOrStop.of_exists ⟨n, hn, .inl hs⟩ hT

/-- `BuildPlaces` from the build's start. -/
theorem BuildStart.places {r : Nat → MachineState} {i0 i1 κ Sw So : Nat} {cell : BitVec 64} {img : MemoryImage κ} {steps : Array Step} (h : BuildStart b H tb tlsOff cd x img steps (r i0) (r i1) σ M hold a) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp)
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (B : ProveLibraryDf b.rt b.S Sw So tb cell tlsOff) :
    BuildPlaces r b H tb tlsOff cd x (reg (r i0).data .r8) σ hold a i1 := by
  obtain ⟨i2, a2, h⟩ := h.retained hr hbase hl hm hcd B
  dsimp only [BuildPlaces]
  -- a stop at a place `n` gives what follows each cut up to `n`
  have then3 : ∀ {C : Nat → Prop} k n, k ≤ n → StopAt r b.rt cd tb tlsOff (r i1).data n → CutOrStop (StopAt r b.rt cd tb tlsOff (r i1).data) C (fun _ ↦ True) k :=
    fun _ _ hn hs ↦ CutOrStop.of_stop hn hs fun _ _ _ _ ↦ trivial
  have then2 : ∀ {C C' : Nat → Prop} k n, k ≤ n → StopAt r b.rt cd tb tlsOff (r i1).data n →
      CutOrStop (StopAt r b.rt cd tb tlsOff (r i1).data) C (CutOrStop (StopAt r b.rt cd tb tlsOff (r i1).data) C' fun _ ↦ True) k :=
    fun _ _ hn hs ↦ CutOrStop.of_stop hn hs fun k n hn hs ↦ then3 k n hn hs
  refine CutOrStop.of_exists ⟨i2, a2, h.imp_right fun ⟨p2, hw, i3, a3, h⟩ ↦ ⟨⟨p2, hw⟩, ?_⟩⟩ fun k n hn hs ↦ then2 k n hn hs
  refine CutOrStop.of_exists ⟨i3, a3, h.imp_right fun ⟨p3, hk, i4, a4, h⟩ ↦ ⟨⟨p3, hk⟩, ?_⟩⟩ fun k n hn hs ↦ then3 k n hn hs
  exact CutOrStop.of_exists ⟨i4, a4, h.imp_right fun ⟨p4, _, h⟩ ↦ ⟨⟨p4, h⟩, trivial⟩⟩ fun _ _ _ _ ↦ trivial

end

section
variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {tlsOff cd S k ks ke : Nat} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {M : BitVec 64 → Prop}
  {t : Option Hints.GPowHdr} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState}
  {m0 m : MachineData} {D L : List MachineState} {W Et Ep At : MachineState → Prop} {Lc : LayoutEnds} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {C₀ : Callees (EntryTypes RunTrace Block)}

omit [Host] in
private theorem last_mem {α : Type} {L D : List α} {a : α} (h : D ++ [a] <+ L) : a ∈ L := h.subset (List.mem_append_right _ (List.mem_singleton_self a))

/-- The chain names a state at the build's start, after `prove_execution`'s entry. -/
private def Started (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff cd : Nat) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L : List MachineState) : Prop :=
  ∃ q s σ M hold a, [q, s] <+ L ∧ BuildStart b H tb tlsOff cd x ex.memory Rp.steps q s σ M hold a

/-- **From `prove_execution`'s entry**, where no state of the chain is at a listed stop and the run's stack is not too large. -/
private theorem started_of_entry (h : EntryOnOf namedLeg Ep Lc Block PagesOf b tb tlsOff cd Hm x Rp program y es bl0 σ0 m0 L D) (ha : ∀ q ∈ L, At q) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc At b tb tlsOff cd q)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) tlsOff Hm x σ0 program bl0 m0) (hl : ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb tlsOff) (hE : EntryBlocks b H (Hm m0.dmem) σ0 m0)
    (hS : 3968 ≤ b.S) (hEr : ¬ LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩) :
    Started b H tb tlsOff cd x Rp L := by
  obtain ⟨q, hq, mx, P, C, rfl, hP, hC, e1, -, σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩ := h
  obtain ⟨_, _, _, e', ks', _, _, hran, he, -⟩ := id e1
  obtain ⟨he', rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
  obtain rfl := Except.ok.inj he'
  have late : ∀ s, ¬ FrontErr (warmHold σ1 tb T pool wp sc mx.dmem) C b.rt (execStack b) cd σ1 x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho mx s :=
    fun s hs ↦ hEr (frontErr_result hs (by have hp := he.1; rwa [execStack_eq hS] at hp))
  obtain ⟨s, hs, h | ⟨d, rfl, -, s', hs', h⟩⟩ := h
  · exact (late s h).elim
  rcases h with h | h | ⟨m1, σ2, a, rfl, -, hEn, hrest, hpow, M, t, hr, hb, hc, -, -⟩
  · exact (late s' h).elim
  · exact absurd (.layout (ha _ (last_mem hs)) h) (hn s' (last_mem hs'))
  -- the build's start as a state
  obtain ⟨s, rfl, hs1⟩ : ∃ s : MachineState, s.data = m1 ∧ s.pc = Host.addrOf (cd + 118) := ⟨⟨m1, _⟩, rfl, rfl⟩
  rw [show (⟨s.data, Host.addrOf (cd + 118)⟩ : MachineState) = s by rw [← hs1]] at hs'
  obtain ⟨n, unit, R, buf, cap, hI⟩ : ∃ n unit R buf cap, CallImage proveImageAll σ0 tb tlsOff n unit R buf cap m0 := ⟨_, _, _, _, _, A.shared.image⟩
  have hfacts : ∃ (Z R H' : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (n unit cap : Nat) (buf : BitVec 64) (t : Option Hints.GPowHdr), ExecLoaded Z σ0 m0 tb tlsOff ∧ CallImage proveImageAll σ0 tb tlsOff n unit R buf cap m0 ∧
      EntryBlocks b H H' σ0 m0 ∧ ReadyFrom Z σ0 m0 σ2 tb tlsOff M s.data ∧ BuildFrom Z σ0 m0 (execStack b + 8) σ2 tb M t a s.data ∧ BlocksFrom (OwnBlocks σ0 H') m0 σ2 M a s.data :=
    ⟨_, R, _, σ0, m0, n, unit, cap, buf, t, hl, hI, hE, hr, hb, hc⟩
  have hq : [⟨mx, Host.addrOf cd⟩, s] <+ L := by
    refine .trans ?_ hs'
    simp only [List.append_assoc]
    exact .trans (.cons_cons _ (.cons _ (.refl _))) (List.sublist_append_right D _)
  exact ⟨_, s, σ2, M, _, a, hq, rfl, hs1, hEn, hrest, hpow, hfacts⟩

/-- The same from a state in the first call of `execute_once`. -/
private theorem started_of_returned (h : ReturnedOnOf namedLeg md Et Ep Lc Block PagesOf b tb tlsOff cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D) (ha : ∀ q ∈ L, At q) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc At b tb tlsOff cd q)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) tlsOff Hm x σ0 program bl0 m0) (hl : ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb tlsOff) (hE : EntryBlocks b H (Hm m0.dmem) σ0 m0)
    (hS : 3968 ≤ b.S) (hEr : ¬ LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩) :
    Started b H tb tlsOff cd x Rp L := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨-, ⟨-, h⟩ | ⟨-, _, _, _, -, -, -, w, hw, h⟩⟩ := h.resolve_left fun h ↦ hn r (last_mem hr) (.way h)
  · exact started_of_entry h ha hn A hl hE hS hEr
  obtain ⟨-, _, _, _, _, -, -, e, he, h⟩ := h.resolve_left fun h ↦ hn w (last_mem hw) (.way h)
  obtain ⟨-, _, -, -, h⟩ := h.resolve_left fun h ↦ hn e (last_mem he) (.alloc (.inl h))
  exact started_of_entry h ha hn A hl hE hS hEr

/-- **The chain of one call of Prove comes to the build's start, if no state of it is a return of Prove or at a listed stop.** -/
private theorem started_of_passes (h : ProvePassesWith namedLeg true md W Et Ep Lc PagesOf (EarlyBack C₀ b tb tlsOff M x) (LateOn md Et Ep Lc Block b tb tlsOff cd M t x) AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) tlsOff cd S k ks ke
      (sharedMem tb M t) (callMem tb M t) x Rp L D) (hv : ProverAsm.Statement.ValidInput x) (hex : Exec.execute x.prog x.input x.adv = .ok ex) (hS : 3968 ≤ b.S)
    (ha : ∀ q ∈ L, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ q) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb tlsOff cd q) (he : ∀ q ∈ L, ¬ EarlyBack C₀ b tb tlsOff M x q)
    (hb : ∀ q ∈ L, ∀ program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program → SerialRun x program m1 y es → ¬ LateBack Block b tb tlsOff M t x program y es q) :
    Started b (sharedMem tb M t) tb tlsOff cd x Rp L := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨-, q, hq, ⟨-, h⟩ | ⟨m0, σ0, program, bl0, m1, y, es, rfl, hA, -, hl, -, hE, hser, ⟨m, _, -, -, -, -, q, hq, h⟩, ⟨f, hf, hX⟩⟩⟩ := h.resolve_left fun h ↦ hn r (last_mem hr) (.alloc (.inl h))
  · exact (he q (last_mem hq) h).elim
  obtain ⟨c, -, rfl, h⟩ := h.resolve_left fun h ↦ hn q (last_mem hq) (.way h)
  have hu : (serialExec (Block := Block) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 (hser.noted_nil hv hA.made hex)
  have hEr : ¬ LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩ := fun h ↦ (hX.resolve_right fun h ↦ h.elim (hb f (last_mem hf) _ _ _ _ hA.made hser) (hn f (last_mem hf))) ((lateResult_iff (Block := Block) hu).1 h)
  obtain ⟨_, -, -, _, h⟩ := HeadsOnOf.map (End' := fun _ ↦ Started b (sharedMem tb M t) tb tlsOff cd x Rp L) (Stop' := fun _ ↦ False) (fun q hq h ↦ hn q hq (.way h))
    (fun _ h ↦ started_of_returned h ha hn hA hl hE hS hEr) h
  exact (passesOn_after h).elim fun _ h ↦ h.2

/-- **The chain of one call of Prove on `r`, up to its place `n`, where `r` is at no state at 118 with `BuildStart`**: Prove returned before `cpu::prove`'s call, or with status 18, or `r` is at a
state that `RunStop` lists, at the least place with such a state. -/
private theorem ends_of_met {S k ks ke n : Nat} {Rp : ReplayFacts x.prog x.input ex} {r : Nat → MachineState} (hv : ProverAsm.Statement.ValidInput x) (hex : Exec.execute x.prog x.input x.adv = .ok ex) (hS : 3968 ≤ b.S)
    (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    (h : ProverX64V3Clmul.DispKit.Met r (fun L ↦ ProvePassesWith namedLeg true md (fun st ↦ AtStop st ∨ OrOff (TopoOwn r b.rt tb) r st ∨ OrOff (PoolOwn r b.rt tb tlsOff) r st) (OrOff (TopoOwn r b.rt tb) r)
      (OrOff (PoolOwn r b.rt tb tlsOff) r) AllocCause PagesOf (EarlyBack C₀ b tb tlsOff M x) (LateOn md (OrOff (TopoOwn r b.rt tb) r) (OrOff (PoolOwn r b.rt tb tlsOff) r) AllocCause Block b tb tlsOff cd M t x) AllocAbort C₀ b tb
      (tb + addrOf workerIdDtpoffLabel) tlsOff cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [r 0]) n)
    (hs : ∀ i0 i1 σ M' hold a, i0 ≤ i1 → ¬ BuildStart b (sharedMem tb M t) tb tlsOff cd x ex.memory Rp.steps (r i0) (r i1) σ M' hold a) :
    (∃ i, EarlyBack C₀ b tb tlsOff M x (r i)) ∨
      (∃ i program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb tlsOff M t x program y es (r i)) ∨
      ∃ i, RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb tlsOff) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb tlsOff cd (r i) ∧
        ∀ j < i, ¬ RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb tlsOff) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb tlsOff cd (r j) := by
  rw [h0] at h
  obtain ⟨T, h, hpl⟩ := h.places
  have at_ : ∀ {q : MachineState}, q ∈ T → ∃ i, r i = q := fun hq ↦ by
    obtain ⟨i, -, h, -⟩ := hpl [_] (List.singleton_sublist.2 hq)
    exact ⟨i, h⟩
  classical
  by_cases he : ∃ i, EarlyBack C₀ b tb tlsOff M x (r i)
  · exact .inl he
  by_cases hb : ∃ i program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb tlsOff M t x program y es (r i)
  · exact .inr (.inl hb)
  by_cases hi : ∃ i, RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb tlsOff) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb tlsOff cd (r i)
  · exact .inr (.inr ⟨Nat.find hi, Nat.find_spec hi, fun j hj ↦ Nat.find_min hi hj⟩)
  obtain ⟨q, s, σ, M', hold, a, hqs, h⟩ := started_of_passes h hv hex hS (fun q hq ↦ by obtain ⟨i, rfl⟩ := at_ hq; exact h0 ▸ hr.runs (Nat.zero_le i)) (fun q hq h ↦ by obtain ⟨i, rfl⟩ := at_ hq; exact hi ⟨i, h.on⟩)
    (fun q hq h ↦ by obtain ⟨i, rfl⟩ := at_ hq; exact he ⟨i, h⟩) (fun q hq program m1 y es a1 a2 h ↦ by obtain ⟨i, rfl⟩ := at_ hq; exact hb ⟨i, program, m1, y, es, a1, a2, h⟩)
  obtain ⟨i0, -, rfl, i1, hle, rfl, -⟩ := hpl _ hqs
  exact (hs i0 i1 σ M' hold a hle h).elim

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **One execution of Prove comes to the build's start, and from there to the window and to the packet for one pool and one witness, with each stop before the next cut; or it is at no state at 118 with `BuildStart`, and Prove returned or it is at a listed state** (`BuildOrEnd`). -/
theorem prove_build_each {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `start`'s contract at Prove's call. It has no end for a refused request for random bytes.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    BuildOrEnd md C₀ b tb off cd M t x Rp r := by
  obtain rfl := I.cellEq
  have b1 := B.build
  have hN := setupsEnd_run hr hbase B
  by_cases hs : ∃ i0 i1 σ M' hold a, i0 ≤ i1 ∧ BuildStart b (sharedMem tb M t) tb off cd x ex.memory Rp.steps (r i0) (r i1) σ M' hold a
  · obtain ⟨i0, i1, σ, M', hold, a, hle, h⟩ := hs
    exact .inl ⟨i0, i1, σ, M', hold, a, hle, h, h.places hr hbase hl hm hcd B⟩
  refine .inr ⟨fun i0 i1 σ M' hold a hle h ↦ hs ⟨i0, i1, σ, M', hold, a, hle, h⟩, ?_⟩
  -- the chain of the call, on `r`
  have hc : CanIn .each ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩ (fun L ↦ ProvePassesWith namedLeg true md (fun st ↦ AtStop st ∨ OrOff (TopoOwn r b.rt tb) r st ∨ OrOff (PoolOwn r b.rt tb off) r st) (OrOff (TopoOwn r b.rt tb) r)
        (OrOff (PoolOwn r b.rt tb off) r) AllocCause PagesOf (EarlyBack C₀ b tb off M x) (LateOn md (OrOff (TopoOwn r b.rt tb) r) (OrOff (PoolOwn r b.rt tb off) r) AllocCause Block b tb off cd M t x) AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off
        cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) := by
    refine .next (entry_started I.hyp I.image hp hstart
      L.path I.hole I.ready.random I.live fun q hq hx ↦ I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))) fun s hs _ _ ↦ ?_
    rcases hs with hs | hs
    · exact run_passes_of_started_in (μ := .each) hasAlloc_alloc hmd (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) (fun _ ↦ hN) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hs
    · exact .pure fun _ hL ↦ ⟨s, hL, .inl hs⟩
  obtain ⟨n, h⟩ := EachTrace.met (h0 ▸ hc.each) hr hbase
  exact ends_of_met hv hex (by omega) hr h0 h fun i0 i1 σ M' hold a hle h ↦ hs ⟨i0, i1, σ, M', hold, a, hle, h⟩

/-- **`prove_build_each` where `start`'s random bytes come from the contracts of the single calls that ask for them** (`HrkCallsOn`, for this execution): they may refuse, ask again for ever, or have no
return. Then `r` comes to an end of `BuildOrEnd`, or `start` got no random bytes and `r` is at no state at 118 with `BuildStart` (`BuildOrStartEnd`). `hmask`: the 16 bytes of the path's constant at
Prove's entry; `hT0`: `TABLES` is not at the address 0. -/
theorem prove_build_on {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The five functions for random bytes: what holds if a call returns. Not that it returns, nor that it succeeds.
    {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64} (hL : ProverAsm.Runtime.Hrk.HrkCallsOn r b.rt b.rt.budget e V) (hmask : ProverAsm.Runtime.Hrk.PathMaskAt b.m0.dmem) :
    BuildOrStartEnd md C₀ b tb off cd M t x Rp V e r := by
  obtain rfl := I.cellEq
  have b1 := B.build
  have hN := setupsEnd_run hr hbase B
  classical
  by_cases hs : ∃ i0 i1 σ M' hold a, i0 ≤ i1 ∧ BuildStart b (sharedMem tb M t) tb off cd x ex.memory Rp.steps (r i0) (r i1) σ M' hold a
  · obtain ⟨i0, i1, σ, M', hold, a, hle, h⟩ := hs
    exact .inl (.inl ⟨i0, i1, σ, M', hold, a, hle, h, h.places hr hbase hl hm hcd B⟩)
  have hs' : ∀ i0 i1 σ M' hold a, i0 ≤ i1 → ¬ BuildStart b (sharedMem tb M t) tb off cd x ex.memory Rp.steps (r i0) (r i1) σ M' hold a :=
    fun i0 i1 σ M' hold a hle h ↦ hs ⟨i0, i1, σ, M', hold, a, hle, h⟩
  -- the ends of `BuildOrEnd` where `r` is at no state at 118 with `BuildStart`
  let X : Prop := (∃ i, EarlyBack C₀ b tb off M x (r i)) ∨
    (∃ i program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb off M t x program y es (r i)) ∨
    ∃ i, RunStop md (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd (r i)
  by_cases hX : X
  · exact .inl (.inr ⟨hs', hX.imp id (Or.imp id fun hi ↦ ⟨Nat.find hi, Nat.find_spec hi, fun j hj ↦ Nat.find_min hi hj⟩)⟩)
  -- from each place of `r` at `start`'s return the chain of the call comes to `X`
  have key : ∀ i, StartReturned shimRepr b tb x (r i) → X := fun i hst ↦ by
    have hc := run_passes_of_started_in (μ := .each) (C₀ := C₀) (W := fun st ↦ AtStop st ∨ OrOff (TopoOwn r b.rt tb) r st ∨ OrOff (PoolOwn r b.rt tb off) r st)
      (Et := OrOff (TopoOwn r b.rt tb) r) (Ep := OrOff (PoolOwn r b.rt tb off) r) (S := S) (k := k) (ks := ks) (ke := ke) hasAlloc_alloc hmd (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) (fun _ ↦ hN) hl hm hp hcd hpl hks hke L E hlk hxo B hge
      h1 h2 h3 I hMx hv hρ hex Rp hparts hst
    rw [← h0] at hc
    obtain ⟨n, h⟩ := ProverX64V3Clmul.DispKit.CanEach.met hc hr hbase
    exact (ends_of_met hv hex (by omega) hr h0 h hs').imp id (Or.imp id fun ⟨i, h, _⟩ ↦ ⟨i, h⟩)
  obtain ⟨k, hk⟩ := entry_on_start (G := fun k ↦ (ProverX64V3Clmul.Shim.StartK.StartRefusedAt b V e r k ∨ ProverX64V3Clmul.Shim.StartK.StartEndlessAt b e r k ∨
      ProverX64V3Clmul.Shim.StartK.StartBlockedAt b r k) ∨ X) hp L I hr hbase h0 (startOnTrace_calls hl B hT0 hr hbase hL I.image hmask) (fun _ h ↦ .inl h)
    (fun k h ↦ .inr (.inr (.inr ⟨k, .alloc (.inl h)⟩))) fun s hst _ ↦ .done _ fun i _ hi ↦ ⟨i, Nat.le_refl _, .inr (key i (hi ▸ hst))⟩
  exact .inr ⟨hs', k, hk.resolve_right hX⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.BuildStart.retained
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_build_each
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_build_on
