module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceTied
public import ProverX64V3Clmul.Execute.ExecOnce.SegRunLanes
public import ProverX64V3Clmul.Execute.SegRun.Top.RunLanes
import ProverX64V3Clmul.Execute.WalkMem.LanesSpec
import ProverAsm.Heavy

/-!
# `segments::run`'s contract at `execute_once`'s calls, with the steps' `Vec` after an error (x86-64)

- **`segRun_closed_lanes`**: `segRun_closed` with the clause (`SegRunAtOnceLanes`), from the same premises. After an error the `Vec` of the `KECCAK` steps has an aligned pointer that is not null,
  which `execute_once`'s drop of it needs. `SegRunAtOnceLanes.plain`: it gives `SegRunAtOnce`.
- `segRunIn_ends_lanes`: `segRunIn_ends` with the clause: the stops inside the call become `SegStopLanes`.

`SegStopLanes` is not `SegStopOf`: it says that the call has not returned with the stronger postcondition, and that it returns with that one or the run ends in `W`. So neither gives the other.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit (Runs StopsIn Returned SetupStops eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW)

@[expose] public section

/-- **What the calls of `segments::run` by `execute_once` in `cpu::prove`'s run from `m0` have** (`SegRunAtOnce`): the model's plan of the program and the witness, the walk's first state, the plan's header
in the caller's frame, and what the call says of the pool. -/
def OnceCalls [CallShape] [Host] (rt : Runtime) (tb : BitVec 64) (off S0 S : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData)
    (plan : Plan) (T : Nat) (s : WalkState GPow) (r : RtState) (t : Option Hints.GPowHdr) (d : MachineData) (R : BitVec 64 → Prop) (bl' : List Region) : Prop :=
    plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧
    s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 ∧ NoWrap (reg d .rsi) 48 ∧
    ∃ σ H bl seg m, ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 ProverAsm.Model.End.Repr.callRepr rt (S + segRunFrame + frameSize) σ H x
        program bl seg m ∧
      CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m0.dmem σ H m (· ∈ onceBuf m)) S T r t d R bl'

/-- **`OnceCalls` where few of the shared reads are enough** (`TightAt`), as in `SegRunAtTight`. -/
def OnceCallsTight [CallShape] [Host] (rt : Runtime) (tb : BitVec 64) (off S0 S : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData)
    (plan : Plan) (T : Nat) (s : WalkState GPow) (r : RtState) (t : Option Hints.GPowHdr) (d : MachineData) (R : BitVec 64 → Prop) (bl' : List Region) : Prop :=
  OnceCalls rt tb off S0 S x program σ0 H0 m0 plan T s r t d R bl' ∧ TightAt R plan x.prog s.2.1.streams d

/-- **`SegRunAtOnce`, after an error with the steps' `Vec` whole** (`SegRunPostLanes`). -/
def SegRunAtOnceLanes [CallShape] [Host] (Stp : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off S0 S : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState)
    (H0 : BitVec 64 → Prop) (m0 : MachineData) : Prop :=
  SegRunInLanes Stp (publishVocab tb off σ0 m0 m0.dmem) rt S (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0) (OnceCalls rt tb off S0 S x program σ0 H0 m0)

/-- **`SegStopOf` for the contract with the steps' `Vec`**: at the call's entry `m` its precondition holds, it has not returned with `SegRunPostLanes`, and it returns with that, or the run ends in `W`. -/
def SegStopLanes [Host] (W : MachineState → Prop) (V : ExecVocab) (rt : Runtime) (S : Nat) (s0 st : MachineState) : Prop :=
  JoinStop st ∧ ∃ (R : BitVec 64 → Prop) (r : RtState) (H : BitVec 64 → Prop) (plan : Plan) (prog : LeanVM.Semantics.LeanIsaProgram) (T : Nat) (s : WalkState GPow)
    (bl : List Region) (t : Option Hints.GPowHdr),
    StopsIn (Kraken.label! segRunLabel) (fun m ↦ SegRunPre (fixedKit R rowsHeld) (topoEnv fun _ ↦ False) rt S r plan prog T s [] bl t m ∧ V.Sh.At r m.dmem H ∧
        (∀ q, HeldMem r H q → ¬ scratchRet m (S + segRunFrame) q ∧ ¬ WalkW m bl q) ∧
        Eventually (step1 Host.exe) (fun st ↦ Returned (SegRunPostLanes (fixedKit R rowsHeld) V rt S r H plan prog T s [] bl) m st ∨ W st ∨ ¬ Runs Host.exe s0 st)
          ⟨m, Kraken.label! segRunLabel⟩)
      (SegRunPostLanes (fixedKit R rowsHeld) V rt S r H plan prog T s [] bl) s0 st

end

public section

variable [Host] {rt : Runtime} {S : Nat}

/-- The contract without the clause. -/
theorem SegRunAtOnceLanes.plain [CallShape] {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {σ0 : RtState} {H0 : BitVec 64 → Prop}
    {m0 : MachineData} (h : SegRunAtOnceLanes Stp rt tb off S0 S x program σ0 H0 m0) : SegRunAtOnce Stp rt tb off S0 S x program σ0 H0 m0 :=
  SegRunInLanes.plain h

/-- **`segRun_closed_on` with the steps' `Vec` after an error**, from the same premises. -/
theorem segRun_closed_lanes_on [CallShape] {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stp st) (hset : SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtOnceLanes Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  have pools : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
    intro q hq
    simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact loaded.align (by decide +kernel)
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e4 : drainFrame = 128 := rfl
  have hR := hRC.withBudget
  refine SegRun.Top.segRun_in_and (KE := fun _ _ _ _ ↦ True) (A := SegRun.Top.FixedKit) hps pools (by omega) (fun plan T s r t d R bl hD ↦ ?_) (fun _ _ _ _ _ _ _ _ _ _ _ h ↦ ⟨_, .fixed h⟩)
    (SegRun.Top.onceRuns_lanes (plan := (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1)
      (x0 := seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) j1 hset (show Sl ≤ S by omega) rfl hR.1
      (SegRun.Top.onceLibs_of_contracts hR h hx hdk.withBudget pools hal' loaded.tableAt h1 h2 h3)
      fun K ↦ WalkMem.walkMem_placed_lanes (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hR hal' (by
        rw [List.map_map]
        exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
        exact h.walk b hb) (by omega))
  obtain ⟨rfl, rfl, hn, σ, H, bl', seg, m, h, hC⟩ := hD
  exact ⟨⟨rfl, rfl⟩, ⟨SegRun.Top.loopBy_seed, .start hv hsp⟩, hn, _, hC, fun q hq ↦ entryWr_heap h hq⟩

/-- **`segRun_closed_lanes_on` for the C entry's program** (`shimRepr`). -/
theorem segRun_closed_lanes {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, JoinStop st → Stp st) (hset : SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtOnceLanes Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 :=
  segRun_closed_lanes_on hps h hx loaded hsp hv hRC hdk h1 h2 h3 j1 hset

/-- **`segRunIn_ends` with the steps' `Vec` after an error**: `JoinStop` becomes `SegStopLanes W`. `W` is any set with the stop entries (`hW`) and the other ends `J` (`hA`). -/
theorem segRunIn_ends_lanes {W : MachineState → Prop} (hW : ∀ st, AtStop st → W st) {V : ExecVocab} {s0 : MachineState} {G J : MachineState → Prop} {B : BitVec 64 → Prop}
    {D : Plan → Nat → WalkState GPow → RtState → Option Hints.GPowHdr → MachineData → (BitVec 64 → Prop) → List Region → Prop}
    (h : SegRunInLanes (fun st ↦ (JoinStop st ∨ J st) ∨ ¬ Runs Host.exe s0 st) V rt S B D) (hJ : ∀ st, J st → G st) (hA : ∀ st, J st → W st) (hG : ∀ st, SegStopLanes W V rt S s0 st → G st) :
    SegRunInLanes (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) V rt S B D := fun R r H plan prog T s bl t m hm ↦ by
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! segRunLabel⟩
  · refine (eventually_runsBy (R := Returned (SegRunPostLanes (fixedKit R rowsHeld) V rt S r H plan prog T s [] bl) m) (fun _ h' ↦ .inl h')
      (h R r H plan prog T s bl t m hm)).mono fun st h1 ↦ h1.1.imp_right fun hs ↦ ?_
    rcases hs with (hs | hs) | hs
    · exact .inl (hG st ⟨hs, R, r, H, plan, prog, T, s, bl, t, joinStop_ok.1 st hs, m, ⟨hm.1 _ fun _ hq ↦ hq.elim, hm.2.2.1, hm.2.2.2,
        (h R r H plan prog T s bl t m hm).mono fun st h' ↦ h'.imp_right (·.imp_left fun h' ↦ h'.elim (fun h ↦ hW st (joinStop_ok.1 st h)) (hA st))⟩, hr, h1.2⟩)
    · exact .inl (hJ st hs)
    · exact .inr hs
  · exact .done _ (.inr (.inr hr))

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.SegRunAtOnceLanes.plain
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.segRun_closed_lanes
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.segRunIn_ends_lanes
