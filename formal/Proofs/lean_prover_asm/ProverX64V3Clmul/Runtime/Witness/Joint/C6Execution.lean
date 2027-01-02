import ProverX64V3Clmul.Execute.ExecOnce.ExecuteAsTarget
import ProverX64V3Clmul.Execute.ExecOnce.InitializeTarget
import ProverX64V3Clmul.Execute.HintHandlersTarget
import ProverX64V3Clmul.Execute.MemoryAccessTarget
import ProverX64V3Clmul.Execute.OpHandlersTarget
import ProverX64V3Clmul.Execute.SegRun.Top.MergeWorkersTarget
import ProverX64V3Clmul.Execute.SegRun.Top.PredictionTarget
import ProverX64V3Clmul.Execute.SegRun.Top.SegmentWorkerTarget
import ProverX64V3Clmul.Runtime.Witness.Joint.AfterJoin
import ProverX64V3Clmul.Runtime.Witness.Joint.C6Rows

/-!
# C6.10 to C6.20: their premises on one host

All on `ColdLib.host2`, with 1312 bytes for the runtime, for a program of one `XOR`. The host is a model with a model library.

**With a state:**
- `c617_state` (C6.17): the entry of `segments::run` with the premises of the first part, and after it the loop's head with those of the second. The execution starts at a built state at directive 1216 of
  `execute_once`;
- `c620_state` (C6.20): the entry of `execute_as`, in an execution from `cpu::prove`'s call, with the premises of both texts for a program that halts.

`once_meets` (`Joint/FixedCalls.lean`) has such a state for the first part of C6.10.

**With the host's premises only**: `c619_host_joint`, `c618_host_joint`, `c610_refusal_joint` and `walkRows_joint` (C6.11 to C6.16). No state at the join, at a launch, of a refused call or at a handler is shown.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.CallerCall ProverAsm.Witness.CallerProgram
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimShape callRepr)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction WalkRoom segInit)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top (segRun_head workerPlaced_of_codes walkRoom_start PoolRest)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (CallLib LaunchLib LoopBy ShortBy Face44)
open ProverX64V3Clmul.DispKit (Trace trace_exists)
open Deployment.C6.Target

attribute [local instance high] instLabelsOfHost
attribute [local instance] shimShape

/-- **C6.19: the premises on the host hold together**, with 8000 bytes for `segments::run` (`c.S`). No state at the join is shown. -/
theorem c619_host_joint : ∃ (_ : Host) (rt : Runtime) (k : Nat), SegRun.Top.MergeLib rt (8000 + WalkMem.walkFrame) ∧ NativeRustcX64.Placed SegmentsRun.code k := by
  obtain ⟨_, k, h, hp, -⟩ := p07_ends_joint
  exact ⟨_, _, k, h, hp⟩

/-- **C6.17: a state at the entry of `segments::run` and one at its loop's head.** The execution `t` starts at a built state at directive 1216 of `execute_once`. At `i` it is at the entry, with the premises of
the text's first part; at `j` at the head, with those of the second. -/
theorem c617_state : ∃ (_ : Host) (k : Nat) (t : Nat → MachineState) (i j : Nat) (c : SegRun.Top.Ctx) (cell : BitVec 64) (off Sd : Nat),
    NativeRustcX64.Placed ExecuteExecuteOnce.code k ∧ Trace t ∧ (t 0).pc = Host.addrOf (k + 1216) ∧
      CallLib c (c.σ0.tls 0) cell off Sd ∧
      (t i = ⟨c.m0, Host.addrOf c.k⟩ ∧ SegRun.Top.Leave.StartPre c ∧ Contracts c.rt 1312 (c.σ0.tls 0) cell off ∧ 1312 ≤ c.S ∧ PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) ∧
      (i ≤ j ∧ LoopBy c.x0 ∧ ShortBy c.x0 ∧ Face44 c c.x0 (t j)) := by
  obtain ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m0, m1, y, es, t0, j0, T, E, ⟨f1, f2, f3, f4⟩, -, -, -, hpre, hheap, hrsp, hT⟩ := once_ready
  obtain ⟨t, i, c, R, H1, r, bl1, tab, ht, h0, hb, hi, -, ⟨L, -, -, hst, hc, hS, hpool, hx, hx'⟩, -, -, -, -, -, rfl⟩ := seg_call_meets E hpre hheap hrsp hT f1 f2 f3 f4
  obtain ⟨j, hj, h⟩ := ((PredictionAndSeeds_holds c _ off 1312 _ L).1 hst hc hS hpool).along_trace ht hb hi
  exact ⟨_, k, t, i, j, c, _, off, _, E.once, ht, h0, L, ⟨hi, hst, hc, hS, hpool⟩, hj, hx, hx', h⟩

/-- **C6.18: the premises on the host hold together**, for a call of `segments::run` in a state as in `c617_state`, and the worker's code is placed. No launch is shown: the program has no loop. -/
theorem c618_host_joint : ∃ (_ : Host) (c : SegRun.Top.Ctx) (cell : BitVec 64) (off S Sd : Nat), (∃ k, NativeRustcX64.Placed ExecuteRunClosure0.code k) ∧
    CallLib c (c.σ0.tls 0) cell off Sd ∧ LaunchLib c off S ∧ WalkMem.ShortKit c.K ∧ SegWalk.NoLong c.K.reads ∧
      ∀ (x : WalkState GPow) (p : Prediction ProverAsm.Model.Segments.Arg) (bs : List Nat) (i : Nat), WalkRoom c.plan (segInit x p bs i) := by
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨kp, cd, Sw, P, hT⟩ := call_premises shaped_shim
  obtain ⟨k, ks, ke, km, m1, y, es, E⟩ := exec_premises_of P
  obtain ⟨t, j, ht, h0, h1, h2, h3, h4, h5⟩ := ready_of P E memcpy2 rfl (heapQ ProverAsm.Witness.ColdLib.hostFacts2).1 hT
  obtain ⟨t', i, c, R, H1, r, bl1, tab, -, -, -, -, -, ⟨L, F, -⟩, -, -, hk, hn, hp, he⟩ := seg_call_meets E h2 h3 h4 h5 rfl rfl rfl rfl
  exact ⟨_, c, _, _, _, _, F.closure, he ▸ L, F, hk, hn, fun x p bs i ↦ hp ▸ walkRoom_start P.valid P.made P.reads x p bs i⟩

/-- **C6.10, a call that the model refuses: the premises on the host hold together**, with 2896 bytes for `execute_once`. No state of such a call is shown. -/
theorem c610_refusal_joint : ∃ (_ : Host) (rt : Runtime) (k S : Nat), NativeRustcX64.Placed ExecuteExecuteOnce.code k ∧ BcmpSpecDf S ∧ TwiceFormatSpec rt S ∧ SegWalk.ExecErrorNewAllocSpec rt S := by
  obtain ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m, m1, y, es, E⟩ := exec_premises
  have L := ProverX64V3Clmul.Execute.loneLib_of_contracts E.runtime E.df.bcmp
  exact ⟨_, _, k, (wrt 1312).budget + onceCallRoom, E.once, E.df.bcmp.up (by decide), once_format E.code L (Nat.le_refl _) (publishVocab tb off σ m m.dmem).Sh, once_errNew E.code L (Nat.le_refl _) _⟩

/-- **C6.11 to C6.16: the premises on one host hold together**: the library and the code of `walk::<Mem>` with 10448 bytes of stack, and for `walk::<Segment>` a claim's table in the memory of a state at the
entry of `segments::run`, with the code that the claim runs. No state at a handler is shown. -/
theorem walkRows_joint : ∃ (_ : Host) (rt : Runtime), WalkLib rt (8000 + 2448) ∧ (∃ k, NativeRustcX64.Placed StreamPop.code k) ∧ (∃ k, NativeRustcX64.Placed KeccakKeccakInput.code k) ∧
    ∃ (F : List Region) (S0 T : Nat) (R W Z : BitVec 64 → Prop) (m0 : MachineData), ProverX64V3Clmul.Hints.ClaimTable F S0 R W Z m0 m0.dmem ∧
      (∃ k, NativeRustcX64.Placed SegmentsSegment.code k) ∧ (∃ k, NativeRustcX64.Placed TraceRowSetRowSet.code k) ∧ SegWalk.CalleeCode ∧ ProverX64V3Clmul.Hints.DlogPlaced ∧ rt.budget + 6128 ≤ T := by
  obtain ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m0, m1, y, es, t0, j0, T, E, ⟨f1, f2, f3, f4⟩, -, -, -, hpre, hheap, hrsp, hT⟩ := once_ready
  obtain ⟨t, j, c, R, H1, r, bl1, tab, -, -, -, -, -, -, -, ⟨hP, -⟩, -⟩ := seg_call_meets E hpre hheap hrsp hT f1 f2 f3 f4
  have hal := E.loaded.align (l := ".LCPI195_0") (n := 32) (by decide +kernel)
  obtain ⟨h1, h2, C, D, -⟩ := workerPlaced_of_codes E.segCode E.extra hal
  have hsub : WalkMem.walkMemCode ⊆ (WalkMem.walkMemCode.map fun b ↦ (("", b) : Kraken.Label × List Directive)).map Prod.snd := by
    rw [List.map_map]
    exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩
  have hp : ∀ f ∈ WalkMem.walkMemCode.map fun b ↦ (("", b) : Kraken.Label × List Directive), ∃ k, NativeRustcX64.Placed f.2 k := fun f hf ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
    exact E.segCode.walk b hb
  have code := WalkMem.WalkMemPlaced.of_codes hsub hp
  exact ⟨_, (wrt 1312).withBudget 1312, ⟨code, WalkMem.placeValue_of_codes hsub hp, hal, ⟨_, _, _, _, E.runtime.withBudget⟩, by decide⟩, C.pop, C.keccak.input, [], _, 1312 + 6128, _, _, _, _,
    claimTable_consts (hP (fun _ ↦ False) fun _ h ↦ h.elim), h1, h2, C, D, Nat.le_refl _⟩

section
variable [Host]

/-- **From the call of `cpu::prove` to that of `execute_with`**, with its precondition. -/
theorem to_with_call {k ks ke km Sw kp cd T Te : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl Lw : List HeapBlock}
    {tb : BitVec 64} {off : Nat} {H : BitVec 64 → Prop} {m : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    (P : CallPremises shimShape (wrt 1312) T Sw kp cd σ x program bl tb off H m Lw) (E : ExecPremises 1312 k ks ke km Sw σ x program bl tb off T H m m1 y es) (hT : Te + 1024 ≤ T) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! executeWithLabel ∧
      ProverX64V3Clmul.Shim.ExecuteWith.In (publishVocab tb off σ m m.dmem) (fun q ↦ callMine T m q ∨ HeldMem σ H q) σ m (callRepr.only (· = program)) ((wrt 1312).withBudget 1312) Te σ H x program bl st.data)
      ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ := by
  have hpre : ProverX64V3Clmul.Shim.CpuProvePreGot (callRepr.only (· = program)) ((wrt 1312).withBudget 1312) T σ x program bl x.rho m := by
    obtain ⟨g1, g2, g3, g4⟩ := E.start.pre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (callRepr.only (· = program)) H (fun _ ↦ False) T σ program bl m := by
    obtain ⟨g1, wbl, g2, g3⟩ := E.start.inputs
    exact ⟨g1, wbl, g2, g3⟩
  have hr : (reg m .r9).toNat = x.rho := hpre.2.2.2.2.2.2.2.2.2.1
  have hρ : 1 ≤ (reg m .r9).toNat ∧ (reg m .r9).toNat ≤ 4 := hr ▸ E.start.rate
  have hpre := hr ▸ hpre
  rw [show Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel = Host.addrOf kp from P.prove.label (j := 0) rfl]
  exact (ProverX64V3Clmul.Shim.CpuProve.with_called P.prove (show 1024 ≤ T by omega) hρ hpre).mono fun st h ↦ ⟨h.pc, (with_in (V := publishVocab tb off σ m m.dmem) (Z := callMine T m) h hρ hpre
    ⟨tabled_start E.start.shared.1, E.start.shared.2⟩ hin P.call.shared.hole (fun q hq ↦ P.call.shared.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) hT).1⟩

end

/-- **C6.20: a state at the entry of `execute_as`** (`t j`), in an execution from `cpu::prove`'s call, for a program that halts, with the premises of `CompleteExecutionReturn` and `RestartRejectedExecution` and
the results of the serial run. -/
theorem c620_state : ∃ (_ : Host) (rt : Runtime) (tb : BitVec 64) (off S0 Sw Sc S Te k : Nat) (x : ProverAsm.Statement.Input) (σ : RtState) (H0 : BitVec 64 → Prop) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (m : MachineData) (t : Nat → MachineState) (j : Nat),
    (NativeRustcX64.Placed ExecuteExecuteWith.code k ∧ (∃ k, NativeRustcX64.Placed ExecuteExecuteOnce.code k) ∧ (∃ k, NativeRustcX64.Placed SegmentsRun.code k) ∧ (∃ k, NativeRustcX64.Placed ExecuteMemMem.code k) ∧
      (∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k) ∧ (∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code k) ∧ OnceCode ∧ SegRun.Top.SegRunPlaced ∧ ExtraPlaced) ∧
    (PublishStart rt tb off S0 x program bl x.rho σ H0 m ∧ ExecLoaded (fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q) σ m tb off ∧ ProverX64V3Clmul.Shim.StartProgram x program ∧ ProverAsm.Statement.ValidInput x ∧
      ProverAsm.Model.Segments.eventsFit x.adv = true) ∧
    (RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off ∧ ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off ∧ GetenvDbgProfSpec rt rt.budget) ∧
    (rt.budget + 6128 ≤ Sc ∧ Sc + SegRun.workerFrame ≤ Sw ∧ Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame ∧ S + segRunFrame + frameSize + 672 ≤ Te) ∧
    (∃ (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit), SerialRun x program m1 y es ∧
      ∃ C, ∀ p, ProverAsm.Contract.Prove.EntryImage.OnceRuns C (oneRun (Block := Unit) (serialExec program y es) ⟨y.2.2.toList⟩) x p) ∧
    Trace t ∧ t 0 = ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧ t j = ⟨(t j).data, Kraken.label! executeWithLabel⟩ ∧
    ProverX64V3Clmul.Shim.ExecuteWith.In (publishVocab tb off σ m m.dmem) (fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q) σ m (callRepr.only (· = program)) rt Te σ H0 x program bl (t j).data := by
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨kp, cd, Sw, P, -⟩ := call_premises shaped_shim
  obtain ⟨k, ks, ke, km, m1, y, es, E⟩ := exec_premises_of P
  obtain ⟨-, -, -, hvar, hget⟩ := execFns_of_listPlaced P.list P.more
  obtain ⟨kw, hw⟩ := (PlacedCode.runCode P.list P.more P.execution).executeWith
  obtain ⟨C, -, hC⟩ := callees_one (Block := Unit) (serialExec wProgram y es) ⟨y.2.2.toList⟩
  obtain ⟨t, ht, h0⟩ := trace_exists (fun _ h ↦ absurd h (P.noLib _)) ⟨_, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩
  obtain ⟨j, -, hpc, hj⟩ := (to_with_call (Te := 8000 + segRunFrame + frameSize + 672) P E (by decide)).along_trace ht (by rw [h0]; exact P.base) h0
  refine ⟨_, (wrt 1312).withBudget 1312, _, _, _, Sw, 7440, 8000, _, kw, _, _, _, _, _, _, t, j, ⟨hw, ⟨k, E.once⟩, ⟨ks, E.seg⟩, ⟨km, E.spread⟩, hvar, hget, E.code, E.segCode, E.extra⟩,
    ⟨E.start, E.loaded, E.made, E.valid, P.reads⟩, ⟨E.runtime.withBudget, .of_contracts ProverAsm.Witness.ColdLib.dfKept2 E.runtime.withBudget, P.getenv⟩, ⟨by decide, E.worker, by decide, Nat.le_refl _⟩,
    ⟨m1, y, es, E.serial, C, hC _⟩, ht, h0, ?_, hj⟩
  rw [← hpc]

#guard_axioms c619_host_joint
#guard_axioms c617_state
#guard_axioms c618_host_joint
#guard_axioms c610_refusal_joint
#guard_axioms walkRows_joint
#guard_axioms c620_state

end ProverX64V3Clmul.Runtime.Witness.Joint
