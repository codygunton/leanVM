import ProverX64V3Clmul.Execute.ExecOnce.OnceCalls
import ProverAsm.Witness.CallerCall
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkFromMem
import ProverAsm.Contract.Prove.PublishCaller

/-!
# P.06's and P.08's contracts of the executor on the host with all pinned functions

These theorems need the pinned setups and `drain`'s code too, which the joint host `hostS` leaves out. So the host is
`ColdLib.host2`: all pinned functions, with a library that makes no thread. The call is `cpu::prove`'s by the C entry
(`call_premises shaped_shim`): a pool of two threads, and the program of one `XOR`.

- `p06_walk_joint` (`walkFrom_of_mem`): `walk::<Mem>` from the first state of the program's run, without a stop;
- `p06_seg_joint` (`segRun_of_libs`): `segments::run`'s contract at `execute_once`'s calls;
- `p08_in_joint` (`once_in`), `p08_closed_joint` (`once_closed`): `execute_once`'s contract in the call.

**They show that the premises do not exclude each other, and no more.** The host is a model with a model library, and the
call is not shown to be one that a run reaches. The contracts are the theorems' conclusions. States that meet their
preconditions are in `Joint/OnceState.lean` (`execute_once`) and `Joint/SegRunState.lean` (`segments::run`, `walk::<Mem>`).
For P.08's `p08AppendCountFixup` no pre-state is shown (`Joint/AfterJoin.lean`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.CallerCall ProverAsm.Witness.CallerProgram
open ProverAsm.Model.Execute (planNew WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.End.Repr (shimShape)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok)

attribute [local instance high] instLabelsOfHost

/-- **What the four examples share**: the call's premises, and what follows from them for the executor: its code, the serial run of the program, the lookup of `DBG_PROF`,
and the start of the call. The runtime has `B` bytes, `S` is `B + 6688`, a claim's stack `B + 6128`; for the examples with a pool `1312`, `8000`, `7440`. -/
structure ExecPremises [Host] (B k ks ke km Sw : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List ProverAsm.Model.End.HeapBlock)
    (tb : BitVec 64) (off S0 : Nat) (H : BitVec 64 → Prop) (m : MachineData) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit) : Prop where
  once : Placed ExecuteExecuteOnce.code k
  seg : Placed SegmentsRun.code ks
  walk : Placed ExecuteMem.code ke
  spread : Placed ExecuteMemMem.code km
  code : OnceCode
  segCode : SegRun.Top.SegRunPlaced
  extra : ExtraPlaced
  start : PublishStart ((wrt B).withBudget B) tb off S0 x program bl x.rho σ H m
  loaded : ExecLoaded (fun q ↦ callMine S0 m q ∨ HeldMem σ H q) σ m tb off
  made : ProverX64V3Clmul.Shim.StartProgram x program
  valid : ProverAsm.Statement.ValidInput x
  serial : SerialRun x program m1 y es
  runtime : RuntimeContracts (wrt B) B Sw tb (tb + addrOf workerIdDtpoffLabel) off
  df : ProverX64V3Clmul.DispKit.LibDf (wrt B) B tb off
  env : EnvLookupSite ((wrt B).withBudget B) (B + 6688 + segRunFrame) off
  worker : B + 6128 + SegRun.workerFrame ≤ Sw
  noLib : ∀ a, ¬ Host.library.entry a
  thread : Host.tp = ProverAsm.Runtime.LibcWitness.modelTp

/-- **They hold at a call of `cpu::prove` from which the published run starts**, for a library of `B` bytes. -/
theorem exec_premises_from [Host] {B T Sw : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List ProverAsm.Model.End.HeapBlock} {tb : BitVec 64} {off : Nat}
    {H : BitVec 64 → Prop} {m : MachineData} (list : PlacedCode.ListPlaced) (more : PlacedCode.MorePlaced) (start : PublishStart (wrt B) tb off T x program bl x.rho σ H m)
    (loaded : ExecLoaded (fun q ↦ callMine T m q ∨ HeldMem σ H q) σ m tb off) (made : ProverX64V3Clmul.Shim.StartProgram x program) (valid : ProverAsm.Statement.ValidInput x)
    (halts : ∃ ex, LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex) (runtime : RuntimeContracts (wrt B) B Sw tb (tb + addrOf workerIdDtpoffLabel) off)
    (df : ProverX64V3Clmul.DispKit.LibDf (wrt B) B tb off) (getenv : GetenvDbgProfSpec (wrt B) B) (worker : B + 51888 ≤ Sw) (lock : NoWrap (addrOf envLockLabel) 12)
    (noLib : ∀ a, ¬ Host.library.entry a) (thread : Host.tp = ProverAsm.Runtime.LibcWitness.modelTp) :
    ∃ (k ks ke km : Nat) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit), ExecPremises B k ks ke km Sw σ x program bl tb off T H m m1 y es := by
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced list
  obtain ⟨⟨k, hk⟩, ⟨ks, hks⟩, ⟨km, hkm⟩, ⟨_, hvar⟩, ⟨_, hget⟩⟩ := execFns_of_listPlaced list more
  obtain ⟨ke, hke⟩ := c2 ExecuteMem.code (by simp only [SegRun.Top.segRunCode, WalkMem.walkMemCode, List.mem_append, List.mem_cons, true_or])
  obtain ⟨_, hex⟩ := halts
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute valid made hex
  exact ⟨k, ks, ke, km, m1, y, es, {
    once := hk
    seg := hks
    walk := hke
    spread := hkm
    code := c1
    segCode := c2
    extra := c3
    start := start
    loaded := loaded
    made := made
    valid := valid
    serial := hser
    runtime := runtime
    df := df
    env := .of_getenv hvar hget getenv runtime.1.2.2.1 (by omega) lock
    worker := by
      show B + 6128 + 2096 ≤ Sw
      omega
    noLib := noLib
    thread := thread }⟩

/-- **A call of `cpu::prove` by the C entry (`CallPremises`) gives them.** -/
theorem exec_premises_of [Host] {T Sw kp cd : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl Lw : List ProverAsm.Model.End.HeapBlock}
    {tb : BitVec 64} {off : Nat} {H : BitVec 64 → Prop} {m : MachineData} (P : CallPremises shimShape (wrt 1312) T Sw kp cd σ x program bl tb off H m Lw) :
    ∃ (k ks ke km : Nat) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit),
      ExecPremises 1312 k ks ke km Sw σ x program bl tb off T H m m1 y es := by
  have hlock : (envLockLabel, 12) ∈ proveImageAll.statics := by decide +kernel
  exact exec_premises_from P.list P.more (publish_start P.call.pre P.call.shared P.call.apart P.rate P.link.path) P.call.loaded P.made P.valid P.halts P.runtime P.df P.getenv P.worker
    ((P.call.shared.image.imageLink P.link.path).link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hlock, rfl⟩))) P.noLib P.thread

theorem exec_premises : ∃ (_ : Host) (k ks ke km Sw : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List ProverAsm.Model.End.HeapBlock)
    (tb : BitVec 64) (off S0 : Nat) (H : BitVec 64 → Prop) (m : MachineData) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit),
    ExecPremises 1312 k ks ke km Sw σ x program bl tb off S0 H m m1 y es := by
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨kp, cd, Sw, P, -⟩ := call_premises shaped_shim
  obtain ⟨k, ks, ke, km, m1, y, es, hE⟩ := exec_premises_of P
  exact ⟨_, k, ks, ke, km, Sw, _, _, _, _, _, _, _, _, _, m1, y, es, hE⟩

section
variable [Host] {B k ks ke km Sw : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List ProverAsm.Model.End.HeapBlock}
  {tb : BitVec 64} {off S0 : Nat} {H : BitVec 64 → Prop} {m : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

/-- The stops of a claim are in `OnceStop`. -/
theorem join_onceStop : ∀ st, SegRun.Top.Prep.JoinStop st → OnceStop st := fun _ h ↦ h.imp_left .inl

/-- `walk::<Mem>`'s contract, at each stack with `3344` bytes more than the library's. -/
theorem ExecPremises.walkMem (P : ExecPremises B k ks ke km Sw σ x program bl tb off S0 H m m1 y es) {K : WalkMem.MemWalkKit} {S : Nat} (hS : B + 3344 ≤ S) :
    WalkMem.WalkMemSpecIn K (wrt B) S :=
  WalkMem.walkMem_placed (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) P.runtime (P.loaded.align (by decide +kernel)) (by
    rw [List.map_map]
    exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
    exact P.segCode.walk b hb) hS

/-- The constant pools of `segments::run` are aligned. -/
theorem ExecPremises.aligned (P : ExecPremises B k ks ke km Sw σ x program bl tb off S0 H m m1 y es) : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
  intro q hq
  simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact P.loaded.align (l := ".LCPI485_0") (n := 16) (by decide +kernel)
  · exact P.loaded.align (l := ".LCPI485_1") (n := 16) (by decide +kernel)
  · exact P.loaded.align (l := ".LCPI485_2") (n := 16) (by decide +kernel)

/-- `segments::run`'s contract at `execute_once`'s calls. -/
theorem ExecPremises.segRun (P : ExecPremises B k ks ke km Sw σ x program bl tb off S0 H m m1 y es) :
    SegRunAtOnce OnceStop ((wrt B).withBudget B) tb off S0 (B + 6688) x program σ H m :=
  segRun_closed P.seg P.segCode P.extra P.loaded P.made P.valid P.runtime P.df (Nat.le_refl _) P.worker (by
    have h1 : SegRun.workerFrame = 2096 := rfl
    have h2 : WalkMem.walkFrame = 2688 := rfl
    have h3 : drainFrame + 232 ≤ 1152 := by decide
    omega) join_onceStop
    fun _ ↦ ProverX64V3Clmul.DispKit.setupStops_cold fun _ ↦ .inl

end

/-- **P.06 (`segRun_of_libs`) on the host**: `segments::run`'s callees have their contracts at each call of `execute_once` (`OnceLibs`), with the other premises. -/
theorem p06_seg_joint : ∃ (_ : Host) (k ks ke km Sw : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List ProverAsm.Model.End.HeapBlock)
    (tb : BitVec 64) (off S0 : Nat) (H : BitVec 64 → Prop) (m : MachineData) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit),
    ExecPremises 1312 k ks ke km Sw σ x program bl tb off S0 H m m1 y es ∧
      SegRun.Top.OnceLibs (wrt 1312) 8000 (tb + addrOf workerIdDtpoffLabel) off (7440 + SegRun.workerFrame) 7440 σ m (fun _ _ _ _ ↦ True) ∧
      ProverX64V3Clmul.DispKit.SetupStops OnceStop (wrt 1312) tb off ∧ SegRunAtOnce OnceStop (wrt 1312) tb off S0 8000 x program σ H m := by
  obtain ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m, m1, y, es, P⟩ := exec_premises
  have hl : SegRun.Top.OnceLibs (wrt 1312) 8000 (tb + addrOf workerIdDtpoffLabel) off (7440 + SegRun.workerFrame) 7440 σ m (fun _ _ _ _ ↦ True) :=
    SegRun.Top.onceLibs_of_contracts P.runtime P.segCode P.extra P.df P.aligned (P.loaded.align (by decide +kernel)) P.loaded.tableAt (Nat.le_refl _) P.worker (by decide)
  have h2 : ProverX64V3Clmul.DispKit.SetupStops OnceStop (wrt 1312) tb off := ProverX64V3Clmul.DispKit.setupStops_cold fun _ ↦ .inl
  exact ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m, m1, y, es, P, hl, h2,
    SegRun.Top.segRun_of_libs P.seg P.aligned (by decide) P.valid P.made join_onceStop h2 (by decide) P.runtime.1 hl⟩

/-- **P.06 (`walkFrom_of_mem`) on the host**: `walk::<Mem>` from the first state of the program's run to its end. -/
theorem p06_walk_joint : ∃ (_ : Host) (c : SegRun.Top.Ctx), WalkMem.WalkMemSpecIn c.K c.rt c.S ∧ WalkMem.WalkIn .never c.x0 ∧
    (∃ r, ProverAsm.Model.Execute.walk c.plan .never c.x0.2.2 c.x0.1 c.x0.2.1 = .ok r) ∧
    SegRun.Top.Serial.WalkFrom c c.x0 .never ProverX64V3Clmul.Runtime.AllocAbort := by
  obtain ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m, m1, y, es, P⟩ := exec_premises
  let c : SegRun.Top.Ctx :=
    { K := fixedKit (fun _ ↦ False) rowsHeld, KSreads := fun _ ↦ False, KSentries := fun _ _ _ ↦ True, E := topoEnv fun _ ↦ False, rt := wrt 1312, S := 8000, σ0 := σ,
      plan := (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1, prog := x.prog, threads := 2,
      x0 := seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1,
      es0 := [], bl0 := bl, tb0 := none, m0 := m, k := ks }
  have hW : WalkMem.WalkMemSpecIn c.K c.rt c.S := P.walkMem (show 1312 + 3344 ≤ 8000 by decide)
  have hin : WalkMem.WalkIn .never c.x0 := ⟨nofun, seed_sizes⟩
  have hr : ∃ r, ProverAsm.Model.Execute.walk c.plan .never c.x0.2.2 c.x0.1 c.x0.2.1 = .ok r := by
    have h := seed_walk_ok P.serial (s0 := c.x0) rfl
    cases he : ProverAsm.Model.Execute.walk c.plan .never c.x0.2.2 c.x0.1 c.x0.2.1 with
    | ok r => exact ⟨r, rfl⟩
    | error e => exact absurd ⟨e, he⟩ h
  exact ⟨_, c, hW, hin, hr, SegRun.Top.Serial.walkFrom_of_mem hW c.x0 .never hin hr⟩

/-- **P.08 (`once_closed`) on the host.** -/
theorem p08_closed_joint : ∃ (_ : Host) (k ks ke km Sw : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List ProverAsm.Model.End.HeapBlock)
    (tb : BitVec 64) (off S0 : Nat) (H : BitVec 64 → Prop) (m : MachineData) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit),
    ExecPremises 1312 k ks ke km Sw σ x program bl tb off S0 H m m1 y es ∧
      ExecuteOnceSharedIn OnceStop (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
        (pagedRepr Unit) ((wrt 1312).withBudget 1312) (8000 + segRunFrame + frameSize) x (fun q ↦ callMine S0 m q ∨ HeldMem σ H q) σ m := by
  obtain ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m, m1, y, es, P⟩ := exec_premises
  exact ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m, m1, y, es, P,
    once_closed P.once P.seg P.spread P.code P.segCode P.extra P.start P.loaded P.made P.valid P.serial P.runtime P.df P.env (Nat.le_refl _) P.worker (by decide)
      join_onceStop fun _ ↦ .inl⟩

/-- **P.08 (`once_in`) on the host**, with the contracts of the two interpreters (`hseg`, `hwalk` of the theorem) proved there. -/
theorem p08_in_joint : ∃ (_ : Host) (k ks ke km Sw : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List ProverAsm.Model.End.HeapBlock)
    (tb : BitVec 64) (off S0 : Nat) (H : BitVec 64 → Prop) (m : MachineData) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit),
    ExecPremises 1312 k ks ke km Sw σ x program bl tb off S0 H m m1 y es ∧
      SegRunAtOnce OnceStop ((wrt 1312).withBudget 1312) tb off S0 8000 x program σ H m ∧
      (∀ R, WalkMemIn OnceStop (fixedKit R rowsHeld) ((wrt 1312).withBudget 1312) (8000 + 2448) (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) ∧
      ExecuteOnceSharedIn OnceStop (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
        (pagedReprExact Unit) ((wrt 1312).withBudget 1312) (8000 + segRunFrame + frameSize) x (fun q ↦ callMine S0 m q ∨ HeldMem σ H q) σ m := by
  obtain ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m, m1, y, es, P⟩ := exec_premises
  have hw : ∀ R, WalkMemIn OnceStop (fixedKit R rowsHeld) ((wrt 1312).withBudget 1312) (8000 + 2448) (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) := fun R ↦
    walkIn_of_spec (P.walkMem (by decide)) (fun _ h ↦ .inl (.inl h.1)) seed_sizes (seed_walk_ok P.serial rfl)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, topo, pool, -⟩ := id P.runtime.withBudget.1
  obtain ⟨_, hkr⟩ := P.segCode.merge.rowSetDrop
  exact ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m, m1, y, es, P, P.segRun, hw,
    once_in (St := 1312) (Sp := 1312) (Sd := 7440 + SegRun.workerFrame) (Cs := ProverX64V3Clmul.Runtime.AllocAbort) P.once P.start P.loaded.image P.made P.valid P.serial
      (ProverX64V3Clmul.DispKit.setupStops_cold fun _ ↦ .inl) (fun _ h ↦ .inl (.inl h.1)) (fun _ h ↦ h) SegRun.Top.Prep.allocAbort_ok
      (by decide) (by decide) topo pool (by decide) (by decide) (P.runtime.withBudget.2.1 _ (by decide) P.worker) (ProverX64V3Clmul.Execute.loneLib_of_contracts P.runtime P.df.bcmp) P.df.bcmp P.code
      (by decide) P.env P.loaded.key ⟨P.df.topology, P.df.pool⟩ hkr P.spread P.segRun hw⟩

#guard_axioms exec_premises
#guard_axioms p06_seg_joint
#guard_axioms p06_walk_joint
#guard_axioms p08_closed_joint
#guard_axioms p08_in_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
