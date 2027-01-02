module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Runtime.OnEach
public import ProverX64V3Clmul.Execute.ExecOnce.ProveSteps
public import ProverX64V3Clmul.Execute.SegRun.Top.PassesOnPath
public import ProverAsm.Contract.Prove.StartedEnds
import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
import ProverX64V3Clmul.Execute.ExecOnce.SecondThrough
import ProverX64V3Clmul.Execute.ExecOnce.OncePasses
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.SeedStops
import ProverX64V3Clmul.Execute.ExecOnce.RestartOwned
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# One run of Prove on one path, with every pass of `segments::run` (x86-64)

`prove_steps` names the first dispatch of `segments::run` only. **`prove_passes`** has every pass of its loop, in the order of the model's passes, between the call of `segments::run` at the seed and
the return of the first call of `execute_once` (`CallsOn`, `HeadsOn`): each head of the loop; from it the launch, the join and `finish`'s entry of the pass's dispatch, or the next head with no
dispatch; and the epilogue after the last pass, or after a dispatch whose segments or merge fail. The number of passes is finite, by the steps of the run. All that comes before and after is as in
`prove_steps`.

**`prove_passes_can`** names the ends of the two setups (`Et`, `Ep`), and has it as a fact for `Can`, with one more fact `X` of the same path, from `cpu::prove`'s call on, with the entry restarted there (`CallRestart`). `Can.and` joins the two.

**`prove_passes_stops`** has in `l` every state of a run from the entry to `st`, and says that no leg of the chain passes one of its own stops: a stop that is named is the first of its leg (`firstLeg`).

**Not said.** That no earlier state was at the pc of a named one; the returns of a pass's walks; the fills' contracts are at the runtime that owns the hole's unmapped bytes (`BuildInCuts`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.TranscriptTier (Region)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (LegRead namedLeg firstLeg leg_first Runs OnPath Steps Can CanIn ChainKind SetupStops SetupStopIn SetupsEnd setupStops_ends)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf HeadsOnOf.first)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)
open scoped List

open ProverX64V3Clmul.Shim.StartK (startWrites)

@[expose] public section

/-- **From `cpu::prove`'s call at `m0`, the last of `D`, on the path `L`**, in this order: the first call of `execute_once` at `m`, the call `c` of `segments::run` at the seed,
all passes of its loop up to its epilogue (`HeadsOn`), and `ReturnedOn`. -/
def CallsOnOf [CallShape] [Host] (F : LegRead) (ws : Bool) (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (W Et Ep : MachineState → Prop) (Lc : LayoutEnds) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  ∃ (m : MachineData) (bl : List HeapBlock), D ++ [⟨m, Kraken.label! executeOnceLabel⟩] <+ L ∧ OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m ∧
    SeedOnOf Et Ep b tb off S k ks ke x program σ0 true m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) ∧ ReturnOnOf md W Et Ep Block b tb off S Hm program y es σ0 m0 true m L (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) ∧
    ∃ q, F L (WayStopOf md Et Ep b tb off) (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) q ∧ (WayStopOf md Et Ep b tb off q ∨ ∃ c, RunCall b.rt tb off S ks x program m c ∧ q = ⟨c.m0, Host.addrOf c.k⟩ ∧
      HeadsOnOf F ws (WayStopOf md Et Ep b tb off) off (fun D ↦ ReturnedOnOf F md Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D) L c (D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q]))

/-- **`CallsOnOf` where each state is only named on the path, of the walks of a pass only the first, and the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev CallsOn [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  CallsOnOf namedLeg false .any (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause Block PagesFrom b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L D

/-- **From Prove's entry `b`, the last of `D`, on the path `L`**, for the statement's execution `ex` on the input and its replay `Rp`: `start`'s return, or one of its stops `Sp`; then `cpu::prove`'s
call at `m0` on the `program` that `start` made, or Prove's return with an error of the input (`ReturnK`). There: what the call has (`AtProve`, `PublishStart`), the executor's
image (`ExecLoaded`), `TABLES` built, the caller's blocks (`EntryBlocks`), and the program's serial run `y`, `es`. From it, for this one program and this one run, `CallsOn` and `X`: what is to be said more of the same
path. `Xr`: more of an early return. -/
def ProvePassesWith [CallShape] [Host] (F : LegRead) (ws : Bool) (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) {Block : Type} (W Et Ep : MachineState → Prop) (Lc : LayoutEnds) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop)
    (Xr : MachineState → Prop) (X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop) (Sp : MachineState → Prop) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S k ks ke : Nat)
    (H : BitVec 64 → Prop) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L D : List MachineState) : Prop :=
  ∃ r, F L Sp D r ∧ (Sp r ∨ StartReturned callRepr b tb x r ∧
    ∃ q, D ++ [r] ++ [q] <+ L ∧ ((ReturnK C₀ b tb x q ∧ Xr q) ∨ ∃ (m0 : MachineData) (σ0 : RtState) (program : ProverAsm.Model.Shim.Program) (bl0 : List HeapBlock)
        (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit),
      q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0 ∧
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off ∧ TablesBuilt m0.dmem ∧
      EntryBlocks b H (Hm m0.dmem) σ0 m0 ∧ SerialRun x program m1 y es ∧
      CallsOnOf F ws md W Et Ep Lc Block N b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L (D ++ [r] ++ [q]) ∧ X m0 program y es L (D ++ [r] ++ [q])))

/-- **From Prove's entry `b`, the last of `D`, on the path `L`**, for the statement's execution `ex` on the input and its replay `Rp`: `start`'s return, or one of its stops `Sp`; then `cpu::prove`'s
call at `m0` on the `program` that `start` made, or Prove's return with an error of the input (`ReturnK`). There: what the call has (`AtProve`, `PublishStart`), the executor's
image (`ExecLoaded`), `TABLES` built, the caller's blocks (`EntryBlocks`), and the program's serial run `y`, `es`. From it, for this one program and this one run, `CallsOn`. -/
def ProvePassesOf [CallShape] [Host] (F : LegRead) (ws : Bool) (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (W Et Ep : MachineState → Prop) (Lc : LayoutEnds) {Block : Type} (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop) (Sp : MachineState → Prop) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S k ks ke : Nat)
    (H : BitVec 64 → Prop) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L D : List MachineState) : Prop :=
  ∃ r, F L Sp D r ∧ (Sp r ∨ StartReturned callRepr b tb x r ∧
    ∃ q, D ++ [r] ++ [q] <+ L ∧ (ReturnK C₀ b tb x q ∨ ∃ (m0 : MachineData) (σ0 : RtState) (program : ProverAsm.Model.Shim.Program) (bl0 : List HeapBlock)
        (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit),
      q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0 ∧
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off ∧ TablesBuilt m0.dmem ∧
      EntryBlocks b H (Hm m0.dmem) σ0 m0 ∧ SerialRun x program m1 y es ∧
      CallsOnOf F ws md W Et Ep Lc Block N b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L (D ++ [r] ++ [q])))

/-- **`ProvePassesOf` where each state is only named on the path, of the walks of a pass only the first, and the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev ProvePasses [CallShape] [Host] {Block : Type} (Sp : MachineState → Prop) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S k ks ke : Nat)
    (H : BitVec 64 → Prop) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L D : List MachineState) : Prop :=
  ProvePassesOf namedLeg false .any (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause PagesFrom Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D

end

public section

/-- What is said more is left out. -/
theorem ProvePassesWith.passes [CallShape] [Host] {F : LegRead} {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Block : Type} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {W Et Ep Xr : MachineState → Prop} {Lc : LayoutEnds} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop}
    {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off cd S k ks ke : Nat} {H : BitVec 64 → Prop}
    {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {L D : List MachineState}
    (h : ProvePassesWith F ws md W Et Ep Lc N Xr X Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) : ProvePassesOf F ws md W Et Ep Lc N Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, h.imp_right fun ⟨h1, q, hq, h⟩ ↦ ⟨h1, q, hq, h.imp And.left ?_⟩⟩
  rintro ⟨m0, σ0, program, bl0, m1, y, es, a1, a2, a3, a4, a5, a6, a7, a8, -⟩
  exact ⟨m0, σ0, program, bl0, m1, y, es, a1, a2, a3, a4, a5, a6, a7, a8⟩

theorem ProvePassesOf.extra [CallShape] [Host] {F : LegRead} {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Block : Type} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {W Et Ep Sp : MachineState → Prop} {Lc : LayoutEnds} {C₀ : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off cd S k ks ke : Nat}
    {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {L D : List MachineState}
    (h : ProvePassesOf F ws md W Et Ep Lc N Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) :
    ProvePassesWith F ws md W Et Ep Lc N (fun _ ↦ True) (fun _ _ _ _ _ _ ↦ True) Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, h.imp_right fun ⟨h1, q, hq, h⟩ ↦ ⟨h1, q, hq, h.imp (⟨·, trivial⟩) ?_⟩⟩
  rintro ⟨m0, σ0, program, bl0, m1, y, es, a1, a2, a3, a4, a5, a6, a7, a8⟩
  exact ⟨m0, σ0, program, bl0, m1, y, es, a1, a2, a3, a4, a5, a6, a7, a8, trivial⟩

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

theorem CallsOnOf.first [CallShape] {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop} {Lc : LayoutEnds} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Hm : DataMem → BitVec 64 → Prop} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock}
    {σ0 : RtState} {m0 : MachineData} {L D : List MachineState} (h : CallsOnOf namedLeg ws md W Et Ep Lc Block N b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L D) :
    CallsOnOf firstLeg ws md W Et Ep Lc Block N b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L D := by
  obtain ⟨m, bl, a1, a2, a3, a4, h⟩ := h
  exact ⟨m, bl, a1, a2, a3, a4, leg_first h fun _ ⟨c, h1, h2, h⟩ ↦ ⟨c, h1, h2, HeadsOnOf.first (fun _ ↦ ReturnedOnOf.first) h⟩⟩

/-- **The chain of `ProvePassesOf`, each leg up to its first stop** (`firstLeg`): where a stop may stand in the place of the next state, no state of the leg before the one that is named is in the set of
these stops. So a stop that is named is the first of its leg, and a leg that goes on met none. `SeedOn`, `ReturnOn` and `BuildOn`, which stand beside the chain, stay as they are. -/
theorem ProvePassesOf.first [CallShape] {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop} {Lc : LayoutEnds} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Sp : MachineState → Prop} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {Rp : ReplayFacts x.prog x.input ex} {L D : List MachineState}
    (h : ProvePassesOf namedLeg ws md W Et Ep Lc N Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) : ProvePassesOf firstLeg ws md W Et Ep Lc N Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D :=
  leg_first h fun _ ⟨h1, q, hq, h⟩ ↦ ⟨h1, q, hq, h.imp_right fun ⟨m0, σ0, program, bl0, m1, y, es, a1, a2, a3, a4, a5, a6, a7, h⟩ ↦
    ⟨m0, σ0, program, bl0, m1, y, es, a1, a2, a3, a4, a5, a6, a7, CallsOnOf.first h⟩⟩

/-- **The chain of `prove_passes_causes` from `start`'s return `r`**: each path that has Prove's entry and then `r` goes on to it. No premise is on `start`. The other premises are those of `prove_passes_causes`. -/
theorem passes_of_started_in {μ : ChainKind} {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Sp : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {W Et Ep Xr : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hPg : ∀ e P, PagesOf e P → N e P)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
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
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    (hXr : ∀ q, ReturnK C₀ b tb x q → (∃ σ t', ReturnKept b tb cell off R M (InRegions execOnly.readOnly) t' σ q.data) → Xr q)
    (hX : ∀ {D : List MachineState} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
      {es : List Emit}, AtProve b tb cell off (callMem tb M t) x σ0 program bl0 m0 → PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 →
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 tb off → EntryBlocks b (sharedMem tb M t) (callMem tb M t m0.dmem) σ0 m0 →
      CallRestart shimRepr b tb cell off x R M t σ0 program bl0 ⟨m0, Kraken.label! cpuProveLabel⟩ → SerialRun x program m1 y es →
      CanIn μ ⟨b.m0, Host.addrOf b.k⟩ D ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ X m0 program y es L (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩])))
    -- the state at `start`'s return
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ [⟨b.m0, Host.addrOf b.k⟩] r
      (fun L ↦ ProvePassesWith namedLeg ws md W Et Ep Lc N Xr X Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2', c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain rfl := I.cellEq
  -- `start` returns the witness in blocks that `owned` names
  refine .next (started_to_ends (C := C₀) (G := fun PR l ↦ ∃ Lw : List HeapBlock, PR = owned Lw ∧ ∀ c ∈ Lw, c ∈ l) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl
    I.inputHole I.apart hp I.keys I.inputMapped (fun _ _ _ _ h ha ↦ by
      obtain ⟨Lw, h1, h2⟩ := startPost_owned h ha
      exact ⟨owned Lw, fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) _ hkd hkh hf (by omega), ⟨Lw, rfl, h1⟩, h2⟩) I.live hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1 hr) fun q hq r0 r1 ↦ ?_
  rcases hq with ⟨hpc, _, σ0, program, bl0, ⟨Lw, rfl, hLw⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ | hq
  swap
  · exact .pure fun _ hL ↦ ⟨r, (List.sublist_append_left _ _).trans hL, .inr ⟨hr, q, hL, .inl ⟨hq.1, hXr q hq.1 hq.2⟩⟩⟩
  obtain ⟨m0, pc⟩ := q
  obtain rfl : pc = Kraken.label! cpuProveLabel := hpc
  have a2' := cpuPre_owned a2
  have a3' : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t m0.dmem) b.S σ0 program bl0 m0 := { a3 with inputs := inputsOff_owned a3.inputs }
  have hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 := publish_start a2' a3' a7 hρ L.path
  have hld := ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3
  have hA : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0 := ⟨a1, a2', a3', callerPlaces_of I.hyp.toEntryBase a6 a5⟩
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv a1 hex
  have hr0 := r0.trans r1
  -- the setups can be called only if the pool was not set up at Prove's entry
  have hN0 : PoolUninit m0.dmem → SetupsEnd Et Ep b.rt tb off := fun hu ↦ hN (Classical.byContradiction fun hn ↦ by
    obtain ⟨_, _, h, -⟩ := vocab_iff.1 a3'.shared.1
    exact (h.thr.2 hn).2 hu)
  have once := once_mode (md := md) hW hEt hEp (Block := Block) hpl hks hkm c1 c2' c3 hs hld a1 hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ hmd hN0
  -- the stops of `execute_once`'s way, in the run from Prove's entry
  let G (st : MachineState) : Prop := WayStopOf md Et Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st
  have gone : ∀ {st : MachineState}, G st → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st → WayStopOf md Et Ep b tb off st := fun h hr ↦ h.resolve_right fun hn ↦ hn hr
  -- the return of the first call, and after it `prove_execution`'s entry
  have hso := publish_through_second (N := PagesOf) hcp hcw hs a3' a4.2 (e := serialExec (Block := Block) program y es) (ks := ⟨y.2.2.toList⟩) (So := S + segRunFrame + frameSize) hlib.1 (by omega) (by omega)
  refine CanIn.mono (P := fun L ↦ CallsOnOf namedLeg ws md W Et Ep Lc Block N b tb off cd S k ks ke (callMem tb M t) x Rp program y es bl0 σ0 m0 L ([(⟨b.m0, Host.addrOf b.k⟩ : MachineState)] ++ [r] ++ [(⟨m0, Kraken.label! cpuProveLabel⟩ : MachineState)]) ∧
    X m0 program y es L ([(⟨b.m0, Host.addrOf b.k⟩ : MachineState)] ++ [r] ++ [(⟨m0, Kraken.label! cpuProveLabel⟩ : MachineState)])) (CanIn.and ?_ (hX hA hs hld a9 a10.of_owned hser))
    fun _ hL h ↦ ⟨r, (List.sublist_append_left _ _).trans hL, .inr ⟨hr, _, hL, .inr ⟨m0, σ0, program, bl0, m1, y, es, rfl, hA, hs, hld, a4.2, a9, hser, h⟩⟩⟩
  refine .next hso fun st' ⟨w, hw, hc, _, hgo⟩ _ r2 ↦ ?_
  obtain ⟨m, pc⟩ := st'
  obtain rfl : pc = Kraken.label! executeOnceLabel := hc.pc
  obtain ⟨p1, p2⟩ := (hc.own hw hρ a2 ⟨tabled_start hs.shared.1, hs.shared.2⟩ a3.inputs a3.hole (fun q hq ↦ a3.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr)
    (V := publishVocab tb off σ0 m0 m0.dmem) (Z := callMine b.S m0) (Sc := b.S - 1024) (So := S + segRunFrame + frameSize) (by omega) (by omega)).own hLw
  have A : OwnOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 bl0 true m := ⟨a1, a3', hr0, hs, hld, a4.2, p1, p2, r2⟩
  refine ((seed_onPath_ends_in hN hl hm hpl hks hke L B hge h1 h2 h3 I hv hser A).and ((CanIn.next (once σ0 (callMem tb M t m0.dmem) program bl0 true m
    { p1 with prog := ProverAsm.Model.End.programAt_only.2 ⟨p1.prog, rfl⟩, inputs := p1.inputs })
    (P := fun L ↦ ReturnOnOf md W Et Ep Block b tb off S (callMem tb M t) program y es σ0 m0 true m L
      ([] ++ [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩])) fun e he k0 k1 ↦ .pure fun _ hL ↦ ⟨e, hL, ?_⟩).and ?_)).mono
      fun _ hL ⟨j1, j2, j3⟩ ↦ ⟨m, bl0, hL, A, j1, j2, j3⟩
  · rcases he with he | he
    · exact .inr he
    · exact .inl (he.resolve_right fun hn ↦ hn (k0.trans k1))
  -- from `prove_execution`'s entry
  have enter : ∀ {C : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun st ↦ ∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), PagesOf (serialExec (Block := Block) program y es) P ∧
        (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧ AtExecutionWith (OwnBlocks σ0 (callMem tb M t m0.dmem)) C (runRepr Block) b.rt tb
          (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho st ∧ TablesBuilt st.data.dmem) a →
      CanIn μ ⟨b.m0, Host.addrOf b.k⟩ C a (fun L ↦ EntryOnOf namedLeg Ep Lc Block N b tb off cd (callMem tb M t) x Rp program y es bl0 σ0 m0 L (C ++ [a])) := fun h ↦ by
    refine .next h fun e ⟨C, P, hP, hC, e1, e2⟩ _ _ ↦ ?_
    obtain ⟨mx, pc⟩ := e
    obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
    obtain ⟨σ1, _, _, ebl, kbl, cold, T, pool, wp, sc, hran, hrun⟩ := execution_inCuts_causes_in hLc (fun hu ↦ (hN hu).hole B.df (Nat.le_add_right _ 8) (pool_at_build B)) (b0 := ⟨b.m0, Host.addrOf b.k⟩)
      K L E B hv (runsProg_of_serial hv a1 hser hex Rp hparts hP.1 (hC _ _ _)) hA e1 e2
    obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
    obtain rfl := Except.ok.inj he
    exact hrun.mono fun _ hL h ↦ ⟨_, hL, mx, P, C, rfl, hPg _ _ hP, hC, e1, e2, σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩
  -- the stops of a call of `execute_once`
  have hset : PoolUninit m0.dmem → SetupStops G (b.rt.withBudget b.rt.budget) tb off := fun hu ↦ setupStops_ends (hN0 hu) (fun _ h _ ↦ .inl (md.ofAbort (fun _ h ↦ .inl h.1) h)) fun _ h ↦ .inr h
  have key := envLookup_once hvar hget hge hs B.contracts h1 h3
  -- from a state after which each run comes to the return
  have back : ∀ {C : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) b.rt (S + segRunFrame + frameSize) σ0 (callMem tb M t m0.dmem) program true
          m st'.data) ∨ G st') a →
      CanIn μ ⟨b.m0, Host.addrOf b.k⟩ C a (fun L ↦ ReturnedOnOf namedLeg md Et Ep Lc Block N b tb off cd S k ke (callMem tb M t) x Rp program y es bl0 σ0 m0 m L (C ++ [a])) := fun h ↦ by
    refine .next h fun r he k0 k1 ↦ ?_
    rcases he with he | he
    swap
    · exact .pure fun _ hL ↦ ⟨r, hL, .inl (gone he (k0.trans k1))⟩
    obtain ⟨σ1, H1, hleft⟩ := id he.2.2
    by_cases hnone : fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1
    swap
    · refine (enter ((hgo r he.1 he.2.1 σ1 H1 hleft).mono fun st h ↦ ?_)).mono fun _ hL h ↦ ⟨r, hL, .inr ⟨⟨he.1, he.2.1, he.2.2.pagesTo hPg⟩, .inl ⟨hnone, h⟩⟩⟩
      exact h.elim (fun h ↦ h.2) fun h ↦ absurd h.1 hnone
    -- the second call
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨r, hL, .inr ⟨⟨he.1, he.2.1, he.2.2.pagesTo hPg⟩, .inr ⟨hnone, h⟩⟩⟩
    refine .next (hgo r he.1 he.2.1 σ1 H1 hleft) fun c2 hc2 _ _ ↦ ?_
    obtain ⟨-, g1, g2, g3⟩ := hc2.resolve_left fun h ↦ h.1 hnone
    obtain ⟨m2, pc⟩ := c2
    obtain rfl : pc = Kraken.label! executeOnceLabel := g1
    replace g2 : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 shimRepr b.rt (S + segRunFrame + frameSize) σ1 H1 x program bl0
      false m2 := { g2 with prog := (ProverAsm.Model.End.programAt_only.1 g2.prog).1, inputs := g2.inputs }
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨m2, σ1, H1, hL, ProverX64V3Clmul.Shim.ExecuteWith.OnceLeft.pagesTo hleft hPg, g2, h⟩
    refine .next (second_through (Block := Block) (Stp := G) (Cs := AllocAbort) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) hpl c1 c2' hs hld a1 hv hser B.contracts B.df
      key h1 h2 h3 (fun _ h ↦ .inl (.inl (md.ofAbort (fun _ h ↦ .inl h.1) h))) (fun _ h ↦ h) allocAbort_ok hset g2) fun w hw k0 k1 ↦ ?_
    rcases hw with hw | ⟨-, w1, w2, KW, σw, bl', tw, w3, w4, w5⟩
    · exact .pure fun _ hL ↦ ⟨w, hL, .inl (gone hw (k0.trans k1))⟩
    replace w1 : w.pc = Host.addrOf ke := w1.trans (hke.label (j := 0) ExecuteMem.entry_at)
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨w, hL, .inr ⟨⟨w1, w2⟩, KW, σw, bl', tw, w3, w4, h⟩⟩
    refine .next w4.returns fun e he _ _ ↦ ?_
    rcases he with he | he
    · exact .pure fun _ hL ↦ ⟨e, hL, .inl he⟩
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨e, hL, .inr ⟨he, h⟩⟩
    refine .next (w5 e he.1 he.2.1 he.2.2) fun r2 hr2 _ _ ↦ ?_
    exact (enter (g3 r2 hr2.1 hr2.2.1 hr2.2.2)).mono fun _ hL h ↦ ⟨r2, hL, ⟨hr2.1, hr2.2.1, hr2.2.2.pagesTo hPg⟩, h⟩
  have way := once_passes_in (μ := μ) (ws := ws) (md := md) (Block := Block) (Stp := G) (Sp := WayStopOf md Et Ep b tb off) (b0 := ⟨b.m0, Host.addrOf b.k⟩) (Cs := AllocAbort) (ks := ks) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) hpl hkm c1 c2' c3 hks hs hld a1 hv hser B.contracts B.df
    key h1 h2 h3 (fun _ h ↦ .inl (.inl (md.ofAbort (fun _ h ↦ .inl h.1) h))) (fun _ h ↦ h) allocAbort_ok hset (fun _ h hr ↦ gone h hr) hmd (fun _ h ↦ .inl (.inl h)) p1
  refine .next way fun q hq k0 k1 ↦ ?_
  rcases hq with hq | ⟨c, hcall, hqe, hthr⟩
  · exact .pure fun _ hL ↦ ⟨q, hL, .inl (gone hq (k0.trans k1))⟩
  replace hcall : RunCall b.rt tb off S ks x program m c := hcall
  refine CanIn.mono ?_ fun _ hL h ↦ ⟨q, hL, .inr ⟨c, hcall, hqe, h⟩⟩
  exact hthr (fun L D ↦ ReturnedOnOf namedLeg md Et Ep Lc Block N b tb off cd S k ke (callMem tb M t) x Rp program y es bl0 σ0 m0 m L D) _ fun _ _ h ↦ back h

/-- `passes_of_started_in` for some path (`Can`). -/
theorem passes_of_started {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Sp : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {W Et Ep Xr : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hPg : ∀ e P, PagesOf e P → N e P)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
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
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    (hXr : ∀ q, ReturnK C₀ b tb x q → (∃ σ t', ReturnKept b tb cell off R M (InRegions execOnly.readOnly) t' σ q.data) → Xr q)
    (hX : ∀ {D : List MachineState} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
      {es : List Emit}, AtProve b tb cell off (callMem tb M t) x σ0 program bl0 m0 → PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 →
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 tb off → EntryBlocks b (sharedMem tb M t) (callMem tb M t m0.dmem) σ0 m0 →
      CallRestart shimRepr b tb cell off x R M t σ0 program bl0 ⟨m0, Kraken.label! cpuProveLabel⟩ → SerialRun x program m1 y es →
      Can ⟨b.m0, Host.addrOf b.k⟩ D ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ X m0 program y es L (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩])))
    -- the state at `start`'s return
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    Can ⟨b.m0, Host.addrOf b.k⟩ [⟨b.m0, Host.addrOf b.k⟩] r
      (fun L ↦ ProvePassesWith namedLeg ws md W Et Ep Lc N Xr X Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) :=
  passes_of_started_in (μ := .path) hLc hPg hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hXr hX hr

/-- **`prove_passes_can` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_passes_causes_in {μ : ChainKind} {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Sp : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {W Et Ep Xr : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hPg : ∀ e P, PagesOf e P → N e P)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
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
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    (hXr : ∀ q, ReturnK C₀ b tb x q → (∃ σ t', ReturnKept b tb cell off R M (InRegions execOnly.readOnly) t' σ q.data) → Xr q)
    (hX : ∀ {D : List MachineState} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
      {es : List Emit}, AtProve b tb cell off (callMem tb M t) x σ0 program bl0 m0 → PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 →
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 tb off → EntryBlocks b (sharedMem tb M t) (callMem tb M t m0.dmem) σ0 m0 →
      CallRestart shimRepr b tb cell off x R M t σ0 program bl0 ⟨m0, Kraken.label! cpuProveLabel⟩ → SerialRun x program m1 y es →
      CanIn μ ⟨b.m0, Host.addrOf b.k⟩ D ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ X m0 program y es L (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩]))) :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩
      (fun L ↦ ProvePassesWith namedLeg ws md W Et Ep Lc N Xr X Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) := by
  refine .next (entry_started I.hyp I.image hp hstart L.path I.hole I.ready.random I.live fun q hq hx ↦
    I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))) fun r hr _ _ ↦ ?_
  rcases hr with hr | hr
  · exact passes_of_started_in hLc hPg hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hXr hX hr
  · exact .pure fun _ hL ↦ ⟨r, hL, .inl hr⟩

/-- `prove_passes_causes_in` for some path (`Can`). -/
theorem prove_passes_causes {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Sp : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {W Et Ep Xr : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hPg : ∀ e P, PagesOf e P → N e P)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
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
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    (hXr : ∀ q, ReturnK C₀ b tb x q → (∃ σ t', ReturnKept b tb cell off R M (InRegions execOnly.readOnly) t' σ q.data) → Xr q)
    (hX : ∀ {D : List MachineState} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
      {es : List Emit}, AtProve b tb cell off (callMem tb M t) x σ0 program bl0 m0 → PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 →
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 tb off → EntryBlocks b (sharedMem tb M t) (callMem tb M t m0.dmem) σ0 m0 →
      CallRestart shimRepr b tb cell off x R M t σ0 program bl0 ⟨m0, Kraken.label! cpuProveLabel⟩ → SerialRun x program m1 y es →
      Can ⟨b.m0, Host.addrOf b.k⟩ D ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ X m0 program y es L (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩]))) :
    Can ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩
      (fun L ↦ ProvePassesWith namedLeg ws md W Et Ep Lc N Xr X Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) :=
  prove_passes_causes_in (μ := .path) hLc hPg hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts hXr hX

/-- **`prove_steps_of`, with every pass of `segments::run`** (`CallsOn`), and with `X` on the same path. The premises are those of `prove_steps_of`, and `hX`: from
`cpu::prove`'s call, with what is known there (`CallRestart` too), each path goes on to one with `X`. `hXr`: what follows from an early return that keeps the process (`ReturnKept`). The two setups end in `Et` and `Ep` only (`hN`); `W`: any set with the stop entries and these ends. `N`: page counts
that have `PagesOf`. `md`: how much is said of a stop in `segments::run`. -/
theorem prove_passes_can_in {μ : ChainKind} {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Sp : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {W Et Ep Xr : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} (hPg : ∀ e P, PagesOf e P → N e P)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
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
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    (hXr : ∀ q, ReturnK C₀ b tb x q → (∃ σ t', ReturnKept b tb cell off R M (InRegions execOnly.readOnly) t' σ q.data) → Xr q)
    (hX : ∀ {D : List MachineState} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
      {es : List Emit}, AtProve b tb cell off (callMem tb M t) x σ0 program bl0 m0 → PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 →
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 tb off → EntryBlocks b (sharedMem tb M t) (callMem tb M t m0.dmem) σ0 m0 →
      CallRestart shimRepr b tb cell off x R M t σ0 program bl0 ⟨m0, Kraken.label! cpuProveLabel⟩ → SerialRun x program m1 y es →
      CanIn μ ⟨b.m0, Host.addrOf b.k⟩ D ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ X m0 program y es L (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩]))) :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩
      (fun L ↦ ProvePassesWith namedLeg ws md W Et Ep LayoutCause N Xr X Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) :=
  prove_passes_causes_in hasAlloc_cause hPg hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts hXr hX

/-- `prove_passes_can_in` for some path (`Can`). -/
theorem prove_passes_can {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {Sp : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {W Et Ep Xr : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} (hPg : ∀ e P, PagesOf e P → N e P)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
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
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    (hXr : ∀ q, ReturnK C₀ b tb x q → (∃ σ t', ReturnKept b tb cell off R M (InRegions execOnly.readOnly) t' σ q.data) → Xr q)
    (hX : ∀ {D : List MachineState} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
      {es : List Emit}, AtProve b tb cell off (callMem tb M t) x σ0 program bl0 m0 → PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 →
      ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (callMem tb M t m0.dmem) p) σ0 m0 tb off → EntryBlocks b (sharedMem tb M t) (callMem tb M t m0.dmem) σ0 m0 →
      CallRestart shimRepr b tb cell off x R M t σ0 program bl0 ⟨m0, Kraken.label! cpuProveLabel⟩ → SerialRun x program m1 y es →
      Can ⟨b.m0, Host.addrOf b.k⟩ D ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ X m0 program y es L (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩]))) :
    Can ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩
      (fun L ↦ ProvePassesWith namedLeg ws md W Et Ep LayoutCause N Xr X Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) :=
  prove_passes_can_in (μ := .path) hPg hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts hXr hX

/-- **`prove_steps_of`, with every pass of `segments::run`** (`CallsOn`). The premises are those of `prove_steps_of`. -/
theorem prove_passes_of {Sp : MachineState → Prop}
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
    -- The contract of `start` at the call that Prove makes, with its stops `Sp`. `startEnds_of_keys` gives it for a failed allocation (`AllocAbort`).
    (hstart : StartEnds Sp shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProvePasses Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_passes_can (md := .any) (N := PagesFrom) (Xr := fun _ ↦ True) (X := fun _ _ _ _ _ _ ↦ True) (fun _ _ h ↦ h.1) trivial StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (fun _ ↦ .wide) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts
    (fun _ _ _ ↦ trivial) fun _ _ _ _ _ _ ↦ .pure fun _ _ ↦ trivial).path.mono fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h.passes⟩

/-- **`prove_passes_of` with all states of the run, each leg up to its first stop.** `l` has every state of a run from the entry to `st` (`Steps`). Where a stop may stand in the place of the next
state, that run met none of these stops between the chain so far and the state that is named (`firstLeg`). Each pass has all its calls of `walk::<Mem>` in their order, before its launch. -/
theorem prove_passes_stops {Sp : MachineState → Prop}
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (hstart : StartEnds Sp shimRepr b tb x R)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ProvePassesOf firstLeg true .any (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause PagesFrom Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_passes_can (md := .any) (N := PagesFrom) (Xr := fun _ ↦ True) (X := fun _ _ _ _ _ _ ↦ True) (fun _ _ h ↦ h.1) trivial StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (fun _ ↦ .wide) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts
    (fun _ _ _ ↦ trivial) fun _ _ _ _ _ _ ↦ .pure fun _ _ ↦ trivial).steps.mono fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h.passes.first⟩

/-- **One run of Prove, pass by pass.** `prove_passes_of` with `start`'s contract in the form that is proved, whose only stop is a failed allocation (`StartEnds AllocAbort`). -/
theorem prove_passes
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
      ProvePasses AllocAbort C₀ b tb cell off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_passes_of hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **The same at the first call of a process**, which has no pool. The premises are those of `prove_inOrder_first`. -/
theorem prove_passes_first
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
      ProvePasses AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none)
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)
        [⟨b.m0, Host.addrOf b.k⟩]) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_passes hl hm hp hcd hpl hks hke L E hlk (execOnlyAt_first hI) B hge h1 h2 h3
    (EntryImage.legalCall_first hp hg (hI.mono proveAll_sub_entry) hP I) ((execOnlyAt_first hI).first_off proveImage_statics hI.loader.scratch) hv hρ hstart hex Rp hparts

end

#guard_axioms passes_of_started
#guard_axioms passes_of_started_in
#guard_axioms prove_passes_can
#guard_axioms prove_passes_can_in
#guard_axioms prove_passes_causes
#guard_axioms prove_passes_causes_in
#guard_axioms prove_passes_stops
#guard_axioms prove_passes_of
#guard_axioms prove_passes
#guard_axioms prove_passes_first

end ProverX64V3Clmul.Execute.ExecOnce
