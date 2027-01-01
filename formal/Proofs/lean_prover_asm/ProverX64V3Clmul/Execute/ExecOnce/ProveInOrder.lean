module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.ProveOnPath
public import ProverX64V3Clmul.Execute.SegRun.Top.SegCuts
public import ProverX64V3Clmul.Shim.StartK.OrStop
import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughOnce
import ProverX64V3Clmul.Execute.ExecOnce.OnceThrough
import ProverX64V3Clmul.Execute.ExecOnce.SeedStops
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# One run of Prove on one path, with `execute_once` before `prove_execution` (x86-64)

`prove_onPath` puts the call of `execute_once` and `prove_execution`'s entry on one path, but leaves open which of them the run meets first, and whether `execute_once`'s return comes after its
seed, launch and join. **`prove_inOrder`** says it (`prove_inOrder_of`: for any set `Sp` of stops of `start`). From `cpu::prove`'s call the path goes on, *in this order*, through (`WayOn`):

1. `execute_with`'s first call of `execute_once`, at `m`;
2. the call `c` of `segments::run` at the program's seed;
3. the launch of its first dispatch, then the workers' join; or its epilogue, with no launch named on the path;
4. `execute_once`'s return to `m`'s caller, with its postcondition for the program's serial run;
5. `prove_execution`'s entry with the published run, and from there `ExecutionOn`.

The same call `m` has all that `prove_onPath` says of a call of `execute_once` (`OwnOnce`, `SeedOn`, `ReturnOn`). A stop ends the chain in the place of the next state.

**Not said.** The fills come after 118, with no order against 1856, 2009 and 2656. "First" is in names only: no clause says that no such state came before. The pool and the runtime's state are chosen again at each cut. After `None` the function calls `execute_once` again, without segments. That call is between 4 and 5, and is not named. `finish`'s entry is after the join, but not said to be
before 4.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.TranscriptTier (Region)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs OnPath Can SetupStops SetupStopIn SetupStopOf SetupsEnd setupStops_ends)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch JoinOn dispatch_onPath)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)
open scoped List

open ProverX64V3Clmul.Execute.SegRun.Top (JoinedCut GoesOn)
open ProverX64V3Clmul.Shim.StartK (startWrites)

@[expose] public section

/-- **The stops on the way**, as the path meets them: a failed allocation, a capacity overflow or `resume_unwind` of a claim (`JoinStop`), or a stop inside a setup of the run from Prove's entry. `ReturnOn` has the tight
form of a stop of the same call (`SegStopOf`). `md`: how much is said of a stop of a claim. -/
def WayStopOf [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (Et Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (st : MachineState) : Prop :=
  md.Stops JoinStop st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st

/-- **`WayStopOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev WayStop [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (st : MachineState) : Prop :=
  WayStopOf .any (TopologyInitEnd AtStop) (PoolStops b tb off) b tb off st

/-- **From a state in the call of `execute_once` at `m`, the last of `D`, on the path `L`**: this call's return `r`, with its postcondition; *after it* `prove_execution`'s entry (`PublishedOn`). -/
def BackOnOf [CallShape] [Host] (W Et Ep : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 m : MachineData) (L D : List MachineState) : Prop :=
  ∃ r, D ++ [r] <+ L ∧ (WayStopOf .any Et Ep b tb off r ∨ (r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧
      ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r.data) ∧
    PublishedOnOf W Et Ep Block b tb (tb + addrOf workerIdDtpoffLabel) off cd S Hm x Rp program y es bl0 σ0 m0 L (D ++ [r]))

/-- **`BackOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev BackOn [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 m : MachineData) (L D : List MachineState) : Prop :=
  BackOnOf (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) Block b tb off cd S Hm x Rp program y es bl0 σ0 m0 m L D

/-- **From `cpu::prove`'s call at `m0`, the last of `D`, on the path `L`**, in this order: the first call of `execute_once` at `m`, the call `c` of `segments::run` at the seed, the launch `u` of
its first dispatch and the workers' join `j`, and `BackOn`; or `segments::run`'s epilogue `u`, with no launch named on the path, and `BackOn`. -/
def WayOnOf [CallShape] [Host] (W Et Ep : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  ∃ (m : MachineData) (bl : List HeapBlock), D ++ [⟨m, Kraken.label! executeOnceLabel⟩] <+ L ∧ OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m ∧
    SeedOnOf Et Ep b tb off S k ks ke x program σ0 true m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) ∧ ReturnOnOf .any W Et Ep Block b tb off S Hm program y es σ0 m0 true m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) ∧
    ∃ q, D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] <+ L ∧ (WayStopOf .any Et Ep b tb off q ∨ ∃ c, RunCall b.rt tb off S ks x program m c ∧ q = ⟨c.m0, Host.addrOf c.k⟩ ∧
      ∃ u, D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] ++ [u] <+ L ∧ (WayStopOf .any Et Ep b tb off u ∨
        (AtRet c u ∧ BackOnOf W Et Ep Block b tb off cd S Hm x Rp program y es bl0 σ0 m0 m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] ++ [u])) ∨
        ∃ s t yp p n, LoopBy s ∧ AtLaunch c s t yp p n u ∧ ∃ j, D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] ++ [u] ++ [j] <+ L ∧ (WayStopOf .any Et Ep b tb off j ∨
          ∃ c', GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ BackOnOf W Et Ep Block b tb off cd S Hm x Rp program y es bl0 σ0 m0 m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] ++ [u] ++ [j]))))

/-- **`WayOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev WayOn [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  WayOnOf (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) Block b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L D

/-- **From Prove's entry `b`, the last of `D`, on the path `L`**, for the statement's execution `ex` on the input and its replay `Rp`: `start`'s return, or one of its stops `Sp`; then `cpu::prove`'s
call at `m0` on the `program` that `start` made, or Prove's return with an error of the input (`ReturnK`). There: what the call has (`AtProve`, `PublishStart`), the executor's
image (`ExecLoaded`), `TABLES` built, the caller's blocks (`EntryBlocks`), and the program's serial run `y`, `es`. From it, for this one program and this one run, `WayOn`. -/
def ProveInOrderOf [CallShape] [Host] (W Et Ep : MachineState → Prop) {Block : Type} (Sp : MachineState → Prop) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S k ks ke : Nat)
    (H : BitVec 64 → Prop) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L D : List MachineState) : Prop :=
  ∃ r, D ++ [r] <+ L ∧ (Sp r ∨ StartReturned callRepr b tb x r ∧
    ∃ q, D ++ [r] ++ [q] <+ L ∧ (ReturnK C₀ b tb x q ∨ ∃ (m0 : MachineData) (σ0 : RtState) (program : ProverAsm.Model.Shim.Program) (bl0 : List HeapBlock)
        (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit),
      q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0 ∧
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off ∧ TablesBuilt m0.dmem ∧
      EntryBlocks b H (Hm m0.dmem) σ0 m0 ∧ SerialRun x program m1 y es ∧
      WayOnOf W Et Ep Block b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L (D ++ [r] ++ [q])))

/-- **`ProveInOrderOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev ProveInOrder [CallShape] [Host] {Block : Type} (Sp : MachineState → Prop) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S k ks ke : Nat)
    (H : BitVec 64 → Prop) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L D : List MachineState) : Prop :=
  ProveInOrderOf (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_inOrder_of`, where the two setups end in `Et` and `Ep` only** (`hN`): each stop inside a setup on the way is itself such an end. `W`: any set with the stop entries and these
ends. -/
theorem prove_inOrder_ends {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off) {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that this run makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveInOrderOf W Et Ep Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := fun PR ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) PR hkd hkh hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  refine Can.path (P := fun L ↦ ProveInOrderOf W Et Ep Sp C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) (.next (entry_started I.hyp I.image hp hstart L.path I.hole I.ready.random I.live fun q hq hx ↦
    I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))) fun r hr _ _ ↦ ?_)
  rcases hr with hr | hr
  swap
  · exact .pure fun _ hL ↦ ⟨r, hL, .inl hr⟩
  replace hr : StartReturned shimRepr b tb x r := hr
  -- `start` returns the witness in blocks that `owned` names
  refine .next (started_to_cpu_prove (C := C₀) (G := fun PR l ↦ ∃ Lw : List HeapBlock, PR = owned Lw ∧ ∀ c ∈ Lw, c ∈ l) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl
    I.inputHole I.apart hp I.keys I.inputMapped (fun _ _ _ _ h ha ↦ by
      obtain ⟨Lw, h1, h2⟩ := startPost_owned h ha
      exact ⟨owned Lw, hdrop _, ⟨Lw, rfl, h1⟩, h2⟩) I.live hlib'.2.2.2.2.2.2.2.2.1 hr) fun q hq r0 r1 ↦ ?_
  rcases hq with ⟨hpc, _, σ0, program, bl0, ⟨Lw, rfl, hLw⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | hq
  swap
  · exact .pure fun _ hL ↦ ⟨r, (List.sublist_append_left _ _).trans hL, .inr ⟨hr, q, hL, .inl hq⟩⟩
  obtain ⟨m0, pc⟩ := q
  obtain rfl : pc = Kraken.label! cpuProveLabel := hpc
  have a2' := cpuPre_owned a2
  have a3' : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t m0.dmem) b.S σ0 program bl0 m0 := { a3 with inputs := inputsOff_owned a3.inputs }
  have hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 := publish_start a2' a3' a7 hρ L.path
  have hld := ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3
  have hA : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0 := ⟨a1, a2', a3', callerPlaces_of I.hyp.toEntryBase a6 a5⟩
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv a1 hex
  have hr0 := r0.trans r1
  have once := once_ends hW hEt hEp (Block := Block) hpl hks hkm c1 c2 c3 hs hld a1 hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ (fun _ ↦ hN)
  -- the stops of `execute_once`'s way, in the run from Prove's entry
  let G (st : MachineState) : Prop := WayStopOf .any Et Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st
  have gone : ∀ {st : MachineState}, G st → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st → WayStopOf .any Et Ep b tb off st := fun h hr ↦ h.resolve_right fun hn ↦ hn hr
  -- the return of the first call, and after it `prove_execution`'s entry
  have hso := publish_through_once hcp hcw hs a3' a4.2 (once_inside_of (G := RunOnceStopOf .any W Et Ep b tb off S σ0 m0) (fun st h ↦ h.elim
      (fun h ↦ hW st (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1)) fun h ↦ h.elim (·.ends.elim (hEt st) (hEp st)) fun h ↦ hW st (joinStop_ok.1 _ h.1)) once) hlib.1 (by omega) (by omega)
  refine Can.mono (P := fun L ↦ WayOnOf W Et Ep Block b tb off cd S k ks ke (callMem tb M t) x Rp program y es bl0 σ0 m0 L ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩])) ?_
    fun _ hL h ↦ ⟨r, (List.sublist_append_left _ _).trans hL, .inr ⟨hr, _, hL, .inr ⟨m0, σ0, program, bl0, m1, y, es, rfl, hA, hs, hld, a4.2, a9, hser, h⟩⟩⟩
  refine .next hso fun st' ⟨w, hw, hc, _, hgo⟩ _ r2 ↦ ?_
  obtain ⟨m, pc⟩ := st'
  obtain rfl : pc = Kraken.label! executeOnceLabel := hc.pc
  obtain ⟨p1, p2⟩ := (hc.own hw hρ a2 ⟨tabled_start hs.shared.1, hs.shared.2⟩ a3.inputs a3.hole (fun q hq ↦ a3.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr)
    (V := publishVocab tb off σ0 m0 m0.dmem) (Z := callMine b.S m0) (Sc := b.S - 1024) (So := S + segRunFrame + frameSize) (by omega) (by omega)).own hLw
  have A : OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl0 true m := ⟨a1, a3', hr0, hs, hld, a4.2, p1, p2, r2⟩
  refine ((seed_onPath_ends (fun _ ↦ hN) hl hm hpl hks hke L B hge h1 h2 h3 I hv hser A).and ((Can.next (once σ0 (callMem tb M t m0.dmem) program bl0 true m
    { p1 with prog := ProverAsm.Model.End.programAt_only.2 ⟨p1.prog, rfl⟩, inputs := p1.inputs })
    (P := fun L ↦ ReturnOnOf .any W Et Ep Block b tb off S (callMem tb M t) program y es σ0 m0 true m L
      ([] ++ [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩])) fun e he k0 k1 ↦ .pure fun _ hL ↦ ⟨e, hL, ?_⟩).and ?_)).mono
      fun _ hL ⟨j1, j2, j3⟩ ↦ ⟨m, bl0, hL, A, j1, j2, j3⟩
  · rcases he with he | he
    · exact .inr he
    · exact .inl (he.resolve_right fun hn ↦ hn (k0.trans k1))
  -- from a state after which each run comes to the return
  have back : ∀ {C : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) σ0 (callMem tb M t m0.dmem) program true
          m st'.data) ∨ G st') a →
      Can ⟨b.m0, Host.addrOf b.k⟩ C a (fun L ↦ BackOnOf W Et Ep Block b tb off cd S (callMem tb M t) x Rp program y es bl0 σ0 m0 m L (C ++ [a])) := fun h ↦ by
    refine .next h fun e he k0 k1 ↦ ?_
    rcases he with he | he
    swap
    · exact .pure fun _ hL ↦ ⟨e, hL, .inl (gone he (k0.trans k1))⟩
    refine Can.mono ?_ fun _ hL h ↦ ⟨e, hL, .inr ⟨he, h⟩⟩
    refine .next (hgo e he.1 he.2.1 he.2.2) fun e he k0 k1 ↦ ?_
    rcases he with ⟨C, P, hP, hC, e1, e2⟩ | he
    swap
    · exact .pure fun _ hL ↦ ⟨e, hL, .inl (he.resolve_right fun hn ↦ hn (k0.trans k1))⟩
    obtain ⟨mx, pc⟩ := e
    obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
    obtain ⟨σ1, _, _, ebl, kbl, cold, T, pool, wp, sc, hran, hrun⟩ := execution_onPath_ends (fun _ ↦ hN.hole B.df (Nat.le_add_right _ 8) (pool_at_build B)) (b0 := ⟨b.m0, Host.addrOf b.k⟩)
      K L E B hv (runsProg_of_serial hv a1 hser hex Rp hparts hP (hC _ _ _)) hA e1 e2
    obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
    obtain rfl := Except.ok.inj he
    exact hrun.mono fun _ hL h ↦ ⟨_, hL, .inr ⟨mx, P, C, rfl, hP, hC, e1, e2, σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩⟩
  have way := once_through (Block := Block) (Stp := G) (Cs := AllocAbort) (ks := ks) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) hpl hkm c1 c2 c3 hks hs hld a1 hv hser B.contracts B.df
    (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 (fun _ h ↦ .inl (.inl (.inl h.1))) (fun _ h ↦ h) allocAbort_ok
    (setupStops_ends hN (fun _ h _ ↦ .inl (.inl h.1)) fun _ h ↦ .inr h) (fun _ h ↦ .inl (.inl h)) p1
  refine .next way fun q hq k0 k1 ↦ ?_
  rcases hq with hq | ⟨c, hcall, hqe, hthr⟩
  · exact .pure fun _ hL ↦ ⟨q, hL, .inl (gone hq (k0.trans k1))⟩
  replace hcall : RunCall b.rt tb off S ks x program m c := hcall
  refine Can.mono ?_ fun _ hL h ↦ ⟨q, hL, .inr ⟨c, hcall, hqe, h⟩⟩
  refine .next hthr fun u hu k0 k1 ↦ ?_
  rcases hu with hu | ⟨hu, h⟩ | ⟨s, t1, yp, p, n, hb, hu, h⟩
  · exact .pure fun _ hL ↦ ⟨u, hL, .inl (gone hu (k0.trans k1))⟩
  · exact (back h).mono fun _ hL h ↦ ⟨u, hL, .inr (.inl ⟨hu, h⟩)⟩
  refine Can.mono ?_ fun _ hL h ↦ ⟨u, hL, .inr (.inr ⟨s, t1, yp, p, n, hb, hu, h⟩)⟩
  refine .next h fun j hj k0 k1 ↦ ?_
  rcases hj with hj | ⟨c', hc', hj, h⟩
  · exact .pure fun _ hL ↦ ⟨j, hL, .inl (gone hj (k0.trans k1))⟩
  · exact (back h).mono fun _ hL h ↦ ⟨j, hL, .inr ⟨c', hc', hj, h⟩⟩

/-- **`prove_onPath`, in order**: from `cpu::prove`'s call through the seed, launch, join and return of the first call of `execute_once` to `prove_execution`'s entry (`WayOn`). The premises are those of
`prove_onPath`. -/
theorem prove_inOrder_of {Sp : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that this run makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveInOrder Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_inOrder_ends StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool .wide hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **One run of Prove, in order.** `prove_inOrder_of` with `start`'s contract in the form that is proved, whose only stop is a failed allocation (`StartEnds AllocAbort`). -/
theorem prove_inOrder
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveInOrder AllocAbort C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_inOrder_of hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **The same at the first call of a process**, which has no pool. The premises are those of `prove_onPath_first`, with `StartEnds AllocAbort`. -/
theorem prove_inOrder_first
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    (L : BuildRunLink) (hg : NoWrap (addrOf ProverAsm.Statement.Build.X64.gPowInitVtableLabel) 40) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hI : LoadedImage entryImage b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    (I : ProveInput b x R) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x (InMem R b.m0.dmem))
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProveInOrder AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none)
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)
        [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_inOrder hl hm hp hcd hpl hks hke L E hlk (execOnlyAt_first hI) B hge h1 h2 h3
    (EntryImage.legalCall_first hp hg (hI.mono proveAll_sub_entry) hP I) ((execOnlyAt_first hI).first_off proveImage_statics hI.loader.scratch) hv hρ hstart hex Rp hparts

end

#guard_axioms prove_inOrder_ends
#guard_axioms prove_inOrder_of
#guard_axioms prove_inOrder
#guard_axioms prove_inOrder_first

end ProverX64V3Clmul.Execute.ExecOnce
