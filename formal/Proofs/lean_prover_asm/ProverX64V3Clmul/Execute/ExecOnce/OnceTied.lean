module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `execute_once` in `cpu::prove`'s run: its stops, each at its place in the run (x86-64)

**`once_tied`**: in the run from a given state, `execute_once` returns with its postcondition or stops at one of these:

- a failed allocation (`AllocAbort`), anywhere;
- a stop that a run from the given state reaches inside a setup of the pool (`SetupStopIn`);
- a stop that a run from the given state reaches inside a call of `segments::run` (`SegStopIn`). It may be a capacity overflow: a segment's claim grows its vector of events with no bound below
  `2^57` entries. Here `resume_unwind` can be a stop. It can also be one inside a setup, as `SetupStopIn` allows each stop entry there.

So the plan, the walk with no segments, and the code after the interpreter stop only at a failed allocation, or inside a setup.

**`once_ends`**: the same where the two setups end in the sets `Et` and `Ep` only (`SetupsEnd`): an end inside a setup is itself in its set. An end need not be a stop entry.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit (Runs StopsIn Returned SetupStopIn SetupStopOf SetupsEnd setupStops_ends eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW)
open ProverX64V3Clmul.Runtime (AllocAbort)

/-- **A stop that a run from `s0` reaches inside a call of `segments::run`**: at the call's entry `m` its precondition holds, and on this way it has not returned with its postcondition. The shared
memory `H` of the postcondition is the one that memory shows at `m`, off the call's stack and off what the call writes, as in `SegRunIn`. The last clause is the contract at `m`: the call
returns with that postcondition, or the run ends in `W`. -/
@[expose] public def SegStopOf [Host] (W : MachineState → Prop) (V : ExecVocab) (rt : Runtime) (S : Nat) (s0 st : MachineState) : Prop :=
  JoinStop st ∧ ∃ (R : BitVec 64 → Prop) (r : RtState) (H : BitVec 64 → Prop) (plan : Plan) (prog : LeanVM.Semantics.LeanIsaProgram) (T : Nat) (s : WalkState GPow)
    (bl : List Region) (t : Option Hints.GPowHdr),
    StopsIn (Kraken.label! segRunLabel) (fun m ↦ SegRunPre (fixedKit R rowsHeld) (topoEnv fun _ ↦ False) rt S r plan prog T s [] bl t m ∧ V.Sh.At r m.dmem H ∧
        (∀ q, HeldMem r H q → ¬ scratchRet m (S + segRunFrame) q ∧ ¬ WalkW m bl q) ∧
        Eventually (step1 Host.exe) (fun st ↦ Returned (SegRunPostShared (fixedKit R rowsHeld) V rt S r H plan prog T s [] bl) m st ∨ W st ∨ ¬ Runs Host.exe s0 st)
          ⟨m, Kraken.label! segRunLabel⟩)
      (SegRunPostShared (fixedKit R rowsHeld) V rt S r H plan prog T s [] bl) s0 st

/-- **`SegStopOf` where the run ends at stop entries only.** -/
public abbrev SegStopIn [Host] (V : ExecVocab) (rt : Runtime) (S : Nat) (s0 st : MachineState) : Prop := SegStopOf AtStop V rt S s0 st

public section

variable [Host] {rt : Runtime} {S : Nat}

/-- **`segments::run`'s contract with its own stops inside its call**, in the run from `s0`: `JoinStop` becomes `SegStopOf W`. `W` is any set with
the stop entries (`hW`) and the other ends `J` (`hA`). -/
theorem segRunIn_ends {W : MachineState → Prop} (hW : ∀ st, AtStop st → W st) {V : ExecVocab} {s0 : MachineState} {G J : MachineState → Prop} {B : BitVec 64 → Prop}
    {D : Plan → Nat → WalkState GPow → RtState → Option Hints.GPowHdr → MachineData → (BitVec 64 → Prop) → List Region → Prop}
    (h : SegRunIn (fun st ↦ (JoinStop st ∨ J st) ∨ ¬ Runs Host.exe s0 st) V rt S B D) (hJ : ∀ st, J st → G st) (hA : ∀ st, J st → W st) (hG : ∀ st, SegStopOf W V rt S s0 st → G st) :
    SegRunIn (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) V rt S B D := fun R r H plan prog T s bl t m hm ↦ by
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! segRunLabel⟩
  · refine (eventually_runsBy (R := Returned (SegRunPostShared (fixedKit R rowsHeld) V rt S r H plan prog T s [] bl) m) (fun _ h' ↦ .inl h')
      (h R r H plan prog T s bl t m hm)).mono fun st h1 ↦ h1.1.imp_right fun hs ↦ ?_
    rcases hs with (hs | hs) | hs
    · exact .inl (hG st ⟨hs, R, r, H, plan, prog, T, s, bl, t, joinStop_ok.1 st hs, m, ⟨hm.1 _ fun _ hq ↦ hq.elim, hm.2.2.1, hm.2.2.2,
        (h R r H plan prog T s bl t m hm).mono fun st h' ↦ h'.imp_right (·.imp_left fun h' ↦ h'.elim (fun h ↦ hW st (joinStop_ok.1 st h)) (hA st))⟩, hr, h1.2⟩)
    · exact .inl (hJ st hs)
    · exact .inr hs
  · exact .done _ (.inr (.inr hr))

/-- **`segments::run`'s contract with its own stops inside its call**, in the run from `s0`: `JoinStop` becomes `SegStopIn`. `hA`: the other stops `J`
are stops too. -/
theorem segRunIn_tied {V : ExecVocab} {s0 : MachineState} {G J : MachineState → Prop} {B : BitVec 64 → Prop}
    {D : Plan → Nat → WalkState GPow → RtState → Option Hints.GPowHdr → MachineData → (BitVec 64 → Prop) → List Region → Prop}
    (h : SegRunIn (fun st ↦ (JoinStop st ∨ J st) ∨ ¬ Runs Host.exe s0 st) V rt S B D) (hJ : ∀ st, J st → G st) (hA : ∀ st, J st → AtStop st) (hG : ∀ st, SegStopIn V rt S s0 st → G st) :
    SegRunIn (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) V rt S B D :=
  segRunIn_ends (fun _ h ↦ h) h hJ hA hG

/-- **`once_ends_exact` for an entry that may have `TOPOLOGY` set.** For `tp = true` it is the contract for the calls with `TOPOLOGY` set: a premise on the state at the entry, which no caller is shown to meet. Then `hN` asks
nothing of the ends of `TOPOLOGY`'s setup, so `Et` can be empty. `once_ends_exact` follows from the case `tp = false`. -/
theorem once_ends_exact_from [CallShape] {tp : Bool} {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState)
    (hN : ProverX64V3Clmul.DispKit.SetupsFrom tp m0.dmem Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st ∨ SegStopOf W (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  let G (st : MachineState) : Prop := AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st ∨ SegStopOf W (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st
  have hset := hN.tied (s0 := s0) (G := G) fun _ _ h ↦ .inr (.inl h)
  have hjoin := (hN.tied (s0 := s0) (G := fun st ↦ JoinStop st ∨ G st) fun _ _ h ↦ .inr (.inr (.inl h))).pool
  exact once_closed_seg_from hpl hkm hcode h hs loaded hsp hv hser hRC hdk henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok hset
    (segRunIn_ends hW (segRun_closed_pool_on hps h hx loaded hsp hv hRC hdk h1 h2 h3 (fun _ h ↦ .inl (.inl h)) hjoin) (fun _ h ↦ h)
      (fun st h ↦ h.elim (fun h ↦ hW st (allocAbort_ok.1 st h)) fun h ↦ h.elim (·.ends.elim (hEt st) (hEp st)) fun h ↦ hW st (joinStop_ok.1 st h.1)) fun _ h ↦ .inr (.inr h))

/-- **`execute_once` in the published run's call of `cpu::prove`**, with both bounds on the pages (`pagedReprExact`), its stops in the run from `s0`: a failed allocation; an end inside a setup, in `Et` or `Ep` (`hN`); a stop inside `segments::run`.
`W`: any set with the stop entries and these ends. The other premises are `once_closed_in_on`'s. At the end of the run from `s0`, `eventually_tied` leaves these three only. -/
theorem once_ends_exact [CallShape] {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState)
    (hN : PoolUninit m0.dmem → SetupsEnd Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st ∨ SegStopOf W (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_ends_exact_from (tp := false) hW hEt hEp hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0 (.of_setups hN)

/-- **`once_ends_exact` with the lower bound alone** on the pages (`pagedRepr`). -/
theorem once_ends [CallShape] {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState)
    (hN : PoolUninit m0.dmem → SetupsEnd Et Ep (rt.withBudget Sl) tb off) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep (rt.withBudget Sl) tb off s0 st ∨ SegStopOf W (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  (once_ends_exact hW hEt hEp hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0 hN).paged

/-- **`execute_once` in the published run's call of `cpu::prove`**, with both bounds on the pages (`pagedReprExact`), its stops in the run from `s0`: a failed allocation; a stop inside a setup; a stop inside `segments::run`. The premises
are `once_closed_in_on`'s. At the end of the run from `s0`, `eventually_tied` leaves these three only. -/
theorem once_tied_exact_on [CallShape] {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopIn (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_ends_exact (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0 fun _ ↦ .wide

/-- **`once_tied_exact_on` for the C entry's program** (`shimRepr`). -/
theorem once_tied_exact {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopIn (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedReprExact Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_tied_exact_on hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0

/-- **`once_tied_exact_on` with the lower bound alone** on the pages (`pagedRepr`). -/
theorem once_tied_on [CallShape] {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopIn (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  (once_tied_exact_on hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0).paged

/-- **`once_tied_on` for the C entry's program** (`shimRepr`). -/
theorem once_tied {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopIn (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_tied_on hpl hps hkm hcode h hx hs loaded hsp hv hser hRC hdk henv h1 h2 h3 s0

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.segRunIn_tied
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_ends_exact_from
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_ends_exact
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_tied_exact
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_tied
