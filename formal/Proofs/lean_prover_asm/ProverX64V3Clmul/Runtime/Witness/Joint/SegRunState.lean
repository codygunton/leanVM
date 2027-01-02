import ProverX64V3Clmul.Runtime.Witness.Joint.OnceState
import ProverX64V3Clmul.Runtime.Witness.Joint.OnceFrames
import ProverX64V3Clmul.Runtime.Witness.Joint.SegCallBuilt
import ProverX64V3Clmul.Execute.ExecOnce.WalkFromSeg
import ProverX64V3Clmul.Execute.ExecOnce.LateProve

/-!
# P.06: states at the calls of `segments::run` and of `walk::<Mem>`

On `ColdLib.host2` (`Joint/ExecuteOnce.lean`), for the program of one `XOR`.

- `once_ready`: an execution from `cpu::prove`'s call reaches `execute_once`'s call, with the heap of the C library as it was.
- `seg_call_meets`: from there, a state at the entry of `segments::run` with the premises of its theorems;
- **`p06_seg_state`**: a state at the entry of `segments::run` that meets the precondition of `segRun_libs`, and the one inside `segRun_of_libs` (`SegRunAtOnce`).
- **`p06_walk_state`**: a state at the entry of `walk::<Mem>` that meets the precondition inside `walkFrom_of_mem` (`WalkFrom`).

**The last two states are reached from a built state**, at `execute_once`'s directive 1216, past its last allocation. No contract gives a run over an allocation without the end that
it fails. The built state has what these allocations leave (`at1216_built`). For `walk::<Mem>` it has the flag `segments` clear in its register, and
the entry's flag is set: the precondition does not speak of this flag.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.CallerCall ProverAsm.Witness.CallerProgram
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.End.Repr (shimShape callRepr)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Top (joinLib_of_contracts workerPlaced_of_codes gpowNew_of_contracts pool_of_call loopBy_seed)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (CallLib LaunchLib LoopBy ShortBy lib_of_entry)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)
open ProverX64V3Clmul.DispKit (Trace trace_exists)

attribute [local instance high] instLabelsOfHost
attribute [local instance] shimShape

/-- **From the call of `cpu::prove` to that of `execute_once`**, the heap and `TOPOLOGY` as they were, for a library of `B` bytes. -/
theorem ready_from [Host] {B k ks ke km Sw kp S0 T h : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
    {tb : BitVec 64} {off : Nat} {H : BitVec 64 → Prop} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    (E : ExecPremises B k ks ke km Sw σ x program bl tb off S0 H m0 m1 y es) (hprove : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hwith : ∃ kw, Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σ m0 H S0 σ program bl m0) (hb : ProverAsm.Contract.Layout.TablesBuilt m0.dmem) (hS : B + 16416 ≤ S0)
    (hmc : MemcpySpec (wrt B) (S0 - 1024)) (hsp : (rspOf m0).toNat = 0x40000008) (hi : HeapInv σ m0.dmem h) (hT : TopologyAt T m0.dmem) (hbase : m0.fsBase = Host.tp) :
    ∃ (t : Nat → MachineState) (j : Nat), Trace t ∧ t 0 = ⟨m0, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧ (t j).pc = Kraken.label! executeOnceLabel ∧
      ExecuteOncePre (publishVocab tb off σ m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ H q) σ m0 callRepr ((wrt B).withBudget B)
        (B + 6688 + segRunFrame + frameSize) σ H x program bl true (t j).data ∧
      HeapInv σ (t j).data.dmem h ∧ 0x20000000 + 2896 ≤ (rspOf (t j).data).toNat ∧ TopologyAt T (t j).data.dmem ∧
      (rspOf (t j).data).toNat ≤ (rspOf m0).toNat ∧
      ∀ {a : BitVec 64}, ¬ scratchRet m0 S0 a → ¬ InRange (reg m0 .rdi) 296 a → (∀ l ∈ runtimeSyms, ¬ InRange (gotAddr l) 8 a) → (t j).data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨_, hw⟩ := hwith
  have h1 : segRunFrame = 5136 := rfl
  have h2 : frameSize = 2896 := rfl
  obtain ⟨So, hSo⟩ : ∃ So, B + 6688 + segRunFrame + frameSize = So := ⟨_, rfl⟩
  rw [hSo]
  rw [h1, h2] at hSo
  obtain ⟨t, j, ht, h0, hpc, hpre, hown, hr, hT', same⟩ := once_reached (So := So) hprove hw E.start hsh hb hmc (by omega) hT E.noLib hbase
  rw [hsp] at hr
  exact ⟨t, j, ht, h0, hpc, hpre, hi.frame hown, by rw [hr]; decide, hT', by rw [hr, hsp]; decide, same⟩

/-- **The same from `CallPremises`**, for the library of 1312 bytes. -/
theorem ready_of [Host] {k ks ke km Sw kp cd S0 T : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl Lw : List HeapBlock}
    {tb : BitVec 64} {off : Nat} {H : BitVec 64 → Prop} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    (P : CallPremises shimShape (wrt 1312) S0 Sw kp cd σ x program bl tb off H m0 Lw) (E : ExecPremises 1312 k ks ke km Sw σ x program bl tb off S0 H m0 m1 y es)
    (hmc : ∀ S, MemcpySpec (wrt 1312) S) (hsp : (rspOf m0).toNat = 0x40000008) (hi : HeapInv σ m0.dmem Cells1216.bump0) (hT : TopologyAt T m0.dmem) :
    ∃ (t : Nat → MachineState) (j : Nat), Trace t ∧ t 0 = ⟨m0, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧ (t j).pc = Kraken.label! executeOnceLabel ∧
      ExecuteOncePre (publishVocab tb off σ m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ H q) σ m0 callRepr ((wrt 1312).withBudget 1312)
        (8000 + segRunFrame + frameSize) σ H x program bl true (t j).data ∧
      HeapInv σ (t j).data.dmem Cells1216.bump0 ∧ 0x20000000 + 2896 ≤ (rspOf (t j).data).toNat ∧ TopologyAt T (t j).data.dmem := by
  have hS : 1312 + 128448 ≤ S0 := Nat.le_trans (Nat.le_max_left _ _) P.stack
  obtain ⟨t, j, h0, h1, h2, h3, h4, h5, h6, -⟩ := ready_from E P.prove (PlacedCode.runCode P.list P.more P.execution).executeWith P.call.shared P.call.tables (by omega) (hmc _) hsp hi hT P.base
  exact ⟨t, j, h0, h1, h2, h3, h4, h5, h6⟩

/-- **`execute_once`'s call, reached, with the heap as at `cpu::prove`'s call.** The program has one instruction, no hint, no stream and an empty frame. -/
theorem once_ready : ∃ (_ : Host) (k ks ke km Sw : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (tb : BitVec 64) (off S0 : Nat) (H : BitVec 64 → Prop) (m0 : MachineData) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit)
    (t : Nat → MachineState) (j T : Nat),
    ExecPremises 1312 k ks ke km Sw σ x program bl tb off S0 H m0 m1 y es ∧
      (program.decoded.prog.length = 1 ∧ program.decoded.hints = [] ∧ program.decoded.witness = [] ∧ program.decoded.mainFrame = 0) ∧
      Trace t ∧ t 0 = ⟨m0, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧ (t j).pc = Kraken.label! executeOnceLabel ∧
      ExecuteOncePre (publishVocab tb off σ m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ H q) σ m0 callRepr ((wrt 1312).withBudget 1312)
        (8000 + segRunFrame + frameSize) σ H x program bl true (t j).data ∧
      HeapInv σ (t j).data.dmem Cells1216.bump0 ∧ 0x20000000 + 2896 ≤ (rspOf (t j).data).toNat ∧ TopologyAt T (t j).data.dmem := by
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨kp, cd, Sw, P, hT⟩ := call_premises shaped_shim
  obtain ⟨k, ks, ke, km, m1, y, es, E⟩ := exec_premises_of P
  obtain ⟨t, j, ht, h0, h1, h2, h3, h4, h5⟩ := ready_of P E memcpy2 rfl (heapQ ProverAsm.Witness.ColdLib.hostFacts2).1 hT
  exact ⟨_, k, ks, ke, km, Sw, _, _, _, _, _, _, _, _, _, m1, y, es, t, j, 2, E, ⟨rfl, rfl, rfl, rfl⟩, ht, h0, h1, h2, h3, h4, h5⟩

/-- **The precondition of `segments::run` inside `SegRunAtOnce`**, which is what `segRun_of_libs` proves: at the call in the memory `d`, for the shared reads `R`, the runtime's state `r` and the
shared memory `H1`. `SegOncePre.runs`: a state with it runs as `SegRunAtOnce` says. -/
def SegOncePre [Host] (rt : Runtime) (tb : BitVec 64) (off S0 S : Nat) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData)
    (R : BitVec 64 → Prop) (r : RtState) (H1 : BitVec 64 → Prop) (T : Nat) (bl : List ProverAsm.Statement.TranscriptTier.Region) (tab : Option Hints.GPowHdr) (d : MachineData) : Prop :=
  let plan := (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
  let s := seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1
  (∀ W : BitVec 64 → Prop, (∀ q, W q → HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r plan x.prog T s [] bl tab d) ∧
    (NoWrap (reg d .rsi) 48 ∧ ∃ σ H bl' seg m, ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr rt
        (S + segRunFrame + frameSize) σ H x program bl' seg m ∧
      CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m0.dmem σ H m (· ∈ onceBuf m)) S T r tab d R bl) ∧
    (publishVocab tb off σ0 m0 m0.dmem).Sh.At r d.dmem H1 ∧ ∀ q, HeldMem r H1 q → ¬ scratchRet d (S + segRunFrame) q ∧ ¬ WalkMem.WalkW d bl q

/-- It is `SegRunAtOnce`'s own precondition. -/
theorem SegOncePre.runs [Host] {Stp : MachineState → Prop} {rt : Runtime} {tb : BitVec 64} {off S0 S T : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {σ0 r : RtState}
    {H0 R H1 : BitVec 64 → Prop} {m0 d : MachineData} {bl : List ProverAsm.Statement.TranscriptTier.Region} {tab : Option Hints.GPowHdr} (h : SegOncePre rt tb off S0 S x program σ0 H0 m0 R r H1 T bl tab d)
    (hs : SegRunAtOnce Stp rt tb off S0 S x program σ0 H0 m0) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf d ∧ rspOf st.data = rspOf d + 8#64 ∧
      SegRunPostShared (fixedKit R rowsHeld) (publishVocab tb off σ0 m0 m0.dmem) rt S r H1 (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl d st.data) ∨ Stp st)
      ⟨d, Kraken.label! segRunLabel⟩ :=
  hs R r H1 _ _ T _ bl tab d ⟨h.1, ⟨rfl, rfl, h.2.1⟩, h.2.2⟩

/-- **The call of `segments::run` from the built state**, in a call of `execute_once` for a program with one instruction, no hint, no stream and an empty frame: what `p06_seg_state` says; and the kit
reads few bytes, for programs without long texts, the plan is the program's, and the thread pointer is `tb`; the call's runtime, stack, threads and environment; and where the heap ends. -/
theorem seg_call_low_meets [Host] {B k ks ke km Sw S0 T : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
    {tb : BitVec 64} {off : Nat} {H : BitVec 64 → Prop} {m0 m : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    (E : ExecPremises B k ks ke km Sw σ x program bl tb off S0 H m0 m1 y es)
    (hpre : ExecuteOncePre (publishVocab tb off σ m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ H q) σ m0 callRepr ((wrt B).withBudget B)
      (B + 6688 + segRunFrame + frameSize) σ H x program bl true m)
    (hheap : HeapInv σ m.dmem Cells1216.bump0) (hrsp : 0x20000000 + 2896 ≤ (rspOf m).toNat) (hT : TopologyAt T m.dmem)
    (f1 : program.decoded.prog.length = 1) (f2 : program.decoded.hints = []) (f3 : program.decoded.witness = []) (f4 : program.decoded.mainFrame = 0) :
    ∃ (t : Nat → MachineState) (j : Nat) (c : SegRun.Top.Ctx) (R H1 : BitVec 64 → Prop) (r : RtState) (bl1 : List ProverAsm.Statement.TranscriptTier.Region) (tab : Option Hints.GPowHdr),
    Trace t ∧ (t 0).pc = Host.addrOf (k + 1216) ∧ (t 0).data.fsBase = Host.tp ∧ t j = ⟨c.m0, Host.addrOf c.k⟩ ∧ c.k = ks ∧
      (CallLib c tb (tb + addrOf workerIdDtpoffLabel) off (B + 6128 + SegRun.workerFrame) ∧ LaunchLib c off (B + 6128) ∧ ProverX64V3Clmul.DispKit.SetupStops OnceStop c.rt tb off ∧ SegRun.Top.Leave.StartPre c ∧
        Contracts c.rt B tb (tb + addrOf workerIdDtpoffLabel) off ∧ B ≤ c.S ∧ SegRun.Top.PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem ∧ LoopBy c.x0 ∧ ShortBy c.x0) ∧
      Eventually (step1 Host.exe) (fun st ↦ (∃ c', SegRun.Top.Serial.Calls c tb (tb + addrOf workerIdDtpoffLabel) off (B + 6128 + SegRun.workerFrame) (B + 6128) c' ∧ SegRun.Top.AtRet c' st) ∨ OnceStop st) (t j) ∧
      SegOncePre ((wrt B).withBudget B) tb off S0 (B + 6688) x program σ H m0 R r H1 T bl1 tab (t j).data ∧
      WalkMem.ShortKit c.K ∧ SegWalk.NoLong c.K.reads ∧ c.plan = (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ c.σ0.tls 0 = tb ∧
      (c.rt = (wrt B).withBudget B ∧ c.S = (B + 6688) ∧ c.threads = T ∧ ∃ W, c.E = topoEnv W) ∧ SegRun.Top.ReadsOff c ∧
      (NoWrap (addrOf topologyLabel) 20 ∧ (∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0) ∧
        (¬ PoolUninit m0.dmem → ¬ PoolUninit c.m0.dmem)) ∧ (∃ hb ≤ 0x10300BD0, HeapInv c.σ0 c.m0.dmem hb) ∧
      (rspOf c.m0).toNat ≤ (rspOf m).toNat ∧ ∀ q, ¬ σ.own q → ¬ InRange (rspOf m - 2896#64) 2896 q → c.m0.dmem.get? q = m.dmem.get? q := by
  obtain ⟨wb, t, j, r, tab, ht, h0, hb, h, hbump, hback⟩ := seg_call_low E.once E.seg E.walk E.noLib E.thread E.start E.loaded E.made E.valid hpre hheap hrsp hT f1 f2 f3 f4
  obtain ⟨-, hnw, pb, bl1, -, hpc, -, hP, hC, ⟨R', hTi⟩, H1, g1, g2⟩ := h
  let e0 : SegRun.Top.Ctx :=
    { K := tightKit R', KSreads := R', KSentries := fun _ _ _ ↦ True, E := topoEnv fun _ ↦ False, rt := (wrt B).withBudget B, S := (B + 6688), σ0 := r,
      plan := (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1, prog := x.prog, threads := T,
      x0 := seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1,
      es0 := [], bl0 := bl1, tb0 := tab, m0 := (t j).data, k := ks }
  have hw : WalkMem.walkFrame = 2688 := rfl
  have hf : SegRun.workerFrame = 2096 := rfl
  have hd : drainFrame + 232 ≤ 1152 := by decide
  have n1 : 0 + drainFrame + 232 ≤ B + 6688 + WalkMem.walkFrame := by omega
  have n2 : B ≤ (B + 6688) := by omega
  have n3 : B + 3344 ≤ (B + 6688) := by omega
  have n4 : B + 1008 ≤ (B + 6688) + WalkMem.walkFrame := by omega
  have n5 : B + 6128 + SegRun.workerFrame + drainFrame + 232 ≤ (B + 6688) + WalkMem.walkFrame := by omega
  have hG : ∀ q, _ → HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ H q) σ m0 q := fun q hq ↦ entryWr_heap (cell := tb + addrOf workerIdDtpoffLabel) hpre hq
  obtain ⟨W, -, hst, hcall, hpool, hro, hrd, htb, hfit⟩ := pool_of_call (c := e0) (Sd := 0) (hC.sub hTi.sub) (fun W hW ↦ (hP W hW).tight hTi) hG n1
  have hR := E.runtime.withBudget
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := E.loaded.align (by decide +kernel)
  have Lb : SegRun.Top.Serial.Lib (e0.withW W) := lib_of_entry (.inl E.seg) hst (fun _ hq ↦ hq) hnw hC.here.noWrap.1 E.aligned hR.1 n2
  have J := joinLib_of_contracts Lb hR E.segCode E.extra E.df.bcmp n3
  have w : WalkMem.WalkMemSpecIn (e0.withW W).K (e0.withW W).rt (e0.withW W).S := E.walkMem (S := (B + 6688)) n3
  have L : CallLib (e0.withW W) tb (tb + addrOf workerIdDtpoffLabel) off (B + 6128 + SegRun.workerFrame) := .of_contracts E.seg J w hR E.segCode.merge (E.segCode.finish E.extra)
    (E.segCode _ (by simp only [SegRun.Top.segRunCode, List.mem_append, List.mem_cons, true_or, or_true])) E.df.bcmp n4 (by omega) E.worker (by omega) n5 htb hfit hro hrd
  have F : LaunchLib (e0.withW W) off (B + 6128) := .of_contracts hR E.df.pool htb
    (E.segCode _ (by simp only [SegRun.Top.segRunCode, List.mem_append, List.mem_cons, true_or, or_true])) E.loaded.tableAt J.counts.own (gpowNew_of_contracts hR E.segCode n3)
    (workerPlaced_of_codes E.segCode E.extra hal') (by omega) E.worker n5 ⟨W, rfl⟩
  have h2 : ProverX64V3Clmul.DispKit.SetupStops OnceStop ((wrt B).withBudget B) tb off := ProverX64V3Clmul.DispKit.setupStops_cold fun _ ↦ .inl
  have hS : B ≤ (e0.withW W).S := n2
  have hx : LoopBy (e0.withW W).x0 := loopBy_seed
  have hx' : ShortBy (e0.withW W).x0 := ShortBy.start E.valid E.made
  have est : t j = ⟨(e0.withW W).m0, Host.addrOf (e0.withW W).k⟩ := by
    show t j = ⟨(t j).data, Host.addrOf ks⟩
    rw [← hpc]
  have htls : (e0.withW W).σ0.tls 0 = tb := htb
  refine ⟨t, j, e0.withW W, _, H1, r, bl1, tab, ht, h0, hb, est, rfl, ⟨L, F, h2, hst, hR.1, hS, hpool, hx, hx'⟩, ?_, ⟨hP, ⟨hnw, _, _, _, _, _, hpre, hC⟩, g1, g2⟩,
    WalkMem.BareKit.short (tightKit_bare R'), hTi.few, rfl, htls, ⟨rfl, rfl, rfl, W, rfl⟩, hrd, ⟨hC.here.noWrap.1, E.aligned, pool_kept g1⟩, hbump, hback⟩
  rw [est]
  exact SegRun.Top.Serial.segRun_libs L F join_onceStop h2 hst hR.1 hS hpool hx hx'

/-- **The call of `segments::run` from the built state**, in a call of `execute_once` for a program with one instruction, no hint, no stream and an empty frame: what `p06_seg_state` says; and the kit
reads few bytes, for programs without long texts, the plan is the program's, and the thread pointer is `tb`. -/
theorem seg_call_meets [Host] {k ks ke km Sw S0 T : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
    {tb : BitVec 64} {off : Nat} {H : BitVec 64 → Prop} {m0 m : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    (E : ExecPremises 1312 k ks ke km Sw σ x program bl tb off S0 H m0 m1 y es)
    (hpre : ExecuteOncePre (publishVocab tb off σ m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ H q) σ m0 callRepr ((wrt 1312).withBudget 1312)
      (8000 + segRunFrame + frameSize) σ H x program bl true m)
    (hheap : HeapInv σ m.dmem Cells1216.bump0) (hrsp : 0x20000000 + 2896 ≤ (rspOf m).toNat) (hT : TopologyAt T m.dmem)
    (f1 : program.decoded.prog.length = 1) (f2 : program.decoded.hints = []) (f3 : program.decoded.witness = []) (f4 : program.decoded.mainFrame = 0) :
    ∃ (t : Nat → MachineState) (j : Nat) (c : SegRun.Top.Ctx) (R H1 : BitVec 64 → Prop) (r : RtState) (bl1 : List ProverAsm.Statement.TranscriptTier.Region) (tab : Option Hints.GPowHdr),
    Trace t ∧ (t 0).pc = Host.addrOf (k + 1216) ∧ (t 0).data.fsBase = Host.tp ∧ t j = ⟨c.m0, Host.addrOf c.k⟩ ∧ c.k = ks ∧
      (CallLib c tb (tb + addrOf workerIdDtpoffLabel) off (7440 + SegRun.workerFrame) ∧ LaunchLib c off 7440 ∧ ProverX64V3Clmul.DispKit.SetupStops OnceStop c.rt tb off ∧ SegRun.Top.Leave.StartPre c ∧
        Contracts c.rt 1312 tb (tb + addrOf workerIdDtpoffLabel) off ∧ 1312 ≤ c.S ∧ SegRun.Top.PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem ∧ LoopBy c.x0 ∧ ShortBy c.x0) ∧
      Eventually (step1 Host.exe) (fun st ↦ (∃ c', SegRun.Top.Serial.Calls c tb (tb + addrOf workerIdDtpoffLabel) off (7440 + SegRun.workerFrame) 7440 c' ∧ SegRun.Top.AtRet c' st) ∨ OnceStop st) (t j) ∧
      SegOncePre ((wrt 1312).withBudget 1312) tb off S0 8000 x program σ H m0 R r H1 T bl1 tab (t j).data ∧
      WalkMem.ShortKit c.K ∧ SegWalk.NoLong c.K.reads ∧ c.plan = (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ c.σ0.tls 0 = tb := by
  obtain ⟨t, j, c, R, H1, r, bl1, tab, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := seg_call_low_meets E hpre hheap hrsp hT f1 f2 f3 f4
  exact ⟨t, j, c, R, H1, r, bl1, tab, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- **P.06 (`segRun_libs`, `segRun_of_libs`): a state at the entry of `segments::run` meets the precondition of both.** The execution `t` starts at a built state at directive 1216 of `execute_once`,
in the call that `once_ready` reaches; at `j` it is at the entry. `c`: `segRun_libs`'s call, with each premise of the theorem. From there both theorems hold: the run comes to the
epilogue (returns, with the postcondition), or to a stop entry. -/
theorem p06_seg_state : ∃ (_ : Host) (k ks ke km Sw : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (tb : BitVec 64) (off S0 : Nat) (H : BitVec 64 → Prop) (m0 : MachineData) (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit)
    (t : Nat → MachineState) (j : Nat) (c : SegRun.Top.Ctx) (R H1 : BitVec 64 → Prop) (r : RtState) (T : Nat) (bl1 : List ProverAsm.Statement.TranscriptTier.Region) (tab : Option Hints.GPowHdr),
    ExecPremises 1312 k ks ke km Sw σ x program bl tb off S0 H m0 m1 y es ∧ Trace t ∧ (t 0).pc = Host.addrOf (k + 1216) ∧ t j = ⟨c.m0, Host.addrOf c.k⟩ ∧ c.k = ks ∧
      (CallLib c tb (tb + addrOf workerIdDtpoffLabel) off (7440 + SegRun.workerFrame) ∧ LaunchLib c off 7440 ∧ ProverX64V3Clmul.DispKit.SetupStops OnceStop c.rt tb off ∧ SegRun.Top.Leave.StartPre c ∧
        Contracts c.rt 1312 tb (tb + addrOf workerIdDtpoffLabel) off ∧ 1312 ≤ c.S ∧ SegRun.Top.PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem ∧ LoopBy c.x0 ∧ ShortBy c.x0) ∧
      Eventually (step1 Host.exe) (fun st ↦ (∃ c', SegRun.Top.Serial.Calls c tb (tb + addrOf workerIdDtpoffLabel) off (7440 + SegRun.workerFrame) 7440 c' ∧ SegRun.Top.AtRet c' st) ∨ OnceStop st) (t j) ∧
      SegOncePre ((wrt 1312).withBudget 1312) tb off S0 8000 x program σ H m0 R r H1 T bl1 tab (t j).data := by
  obtain ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m0, m1, y, es, t0, j0, T, E, ⟨f1, f2, f3, f4⟩, -, -, -, hpre, hheap, hrsp, hT⟩ := once_ready
  obtain ⟨t, j, c, R, H1, r, bl1, tab, h1, h2, -, h3, h4, h5, h6, h7, -⟩ := seg_call_meets E hpre hheap hrsp hT f1 f2 f3 f4
  exact ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m0, m1, y, es, t, j, c, R, H1, r, T, bl1, tab, E, h1, h2, h3, h4, h5, h6, h7⟩

/-- **P.06 (`walkFrom_of_mem`): a state at the entry of `walk::<Mem>` meets the precondition inside `WalkFrom`**, from the first state of the program's run to its end (the stop
`never`). The execution `t` starts at a built state at directive 1216 of `execute_once`. The premises of the theorem hold at `c`, and the run from there returns with the postcondition, or
an allocation fails. -/
theorem p06_walk_state : ∃ (_ : Host) (k : Nat) (t : Nat → MachineState) (j : Nat) (c : SegRun.Top.Ctx) (σ : RtState) (bl : List ProverAsm.Statement.TranscriptTier.Region) (tab : Option Hints.GPowHdr),
    NativeRustcX64.Placed ExecuteExecuteOnce.code k ∧ Trace t ∧ (t 0).pc = Host.addrOf (k + 1216) ∧ t j = ⟨(t j).data, Kraken.label! ExecuteMem.entryLabel⟩ ∧
      (WalkMem.WalkMemSpecIn c.K c.rt c.S ∧ WalkMem.WalkIn .never c.x0 ∧ ∃ r, ProverAsm.Model.Execute.walk c.plan .never c.x0.2.2 c.x0.1 c.x0.2.1 = .ok r) ∧
      WalkMem.WalkMemPre c.K c.rt c.S σ c.plan c.prog c.x0 [] .never bl tab (t j).data ∧
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf (t j).data ∧ rspOf st.data = rspOf (t j).data + 8#64 ∧
        WalkMem.WalkMemPost c.K c.rt c.S σ c.plan c.prog c.x0 [] .never bl (t j).data st.data) ∨ ProverX64V3Clmul.Runtime.AllocAbort st) (t j) := by
  obtain ⟨_, k, ks, ke, km, Sw, σ, x, program, bl, tb, off, S0, H, m0, m1, y, es, t0, j0, T, E, ⟨f1, f2, f3, f4⟩, -, -, -, hpre, hheap, hrsp, hT⟩ := once_ready
  obtain ⟨wb, t, j, r, tab, ht, h0, hb, h⟩ := seg_call_built E.once E.seg E.walk E.noLib E.thread E.start E.loaded E.made E.valid hpre hheap hrsp hT f1 f2 f3 f4 false
  obtain ⟨-, -, pb, bl1, -, hpc, -, -, hP⟩ := h
  obtain ⟨R, hP⟩ : ∃ R, WalkMem.WalkMemPre (fixedKit R rowsHeld) _ _ _ _ _ _ _ _ _ _ _ := ⟨_, hP⟩
  let c : SegRun.Top.Ctx :=
    { K := fixedKit R rowsHeld, KSreads := fun _ ↦ False, KSentries := fun _ _ _ ↦ True, E := topoEnv fun _ ↦ False, rt := (wrt 1312).withBudget 1312, S := 8000 + 2448, σ0 := r,
      plan := (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1, prog := x.prog, threads := T,
      x0 := seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1,
      es0 := [], bl0 := bl1, tb0 := tab, m0 := (t j).data, k := ks }
  have hP : WalkMem.WalkMemPre c.K c.rt c.S r c.plan c.prog c.x0 [] .never bl1 tab (t j).data := hP
  have n3 : 1312 + 3344 ≤ 8000 + 2448 := by decide
  have hW : WalkMem.WalkMemSpecIn c.K c.rt c.S := E.walkMem (S := 8000 + 2448) n3
  have hin : WalkMem.WalkIn .never c.x0 := ⟨nofun, seed_sizes⟩
  have hr : ∃ r, ProverAsm.Model.Execute.walk c.plan .never c.x0.2.2 c.x0.1 c.x0.2.1 = .ok r := by
    have h := seed_walk_ok E.serial (s0 := c.x0) rfl
    cases he : ProverAsm.Model.Execute.walk c.plan .never c.x0.2.2 c.x0.1 c.x0.2.1 with
    | ok r => exact ⟨r, rfl⟩
    | error e => exact absurd ⟨e, he⟩ h
  have est : t j = ⟨(t j).data, Kraken.label! ExecuteMem.entryLabel⟩ := by
    rw [show Kraken.label! ExecuteMem.entryLabel = Host.addrOf ke from E.walk.label (j := 0) ExecuteMem.entry_at, ← hpc]
  refine ⟨_, k, t, j, c, r, bl1, tab, E.once, ht, h0, est, ⟨hW, hin, hr⟩, hP, ?_⟩
  have := SegRun.Top.Serial.walkFrom_of_mem hW c.x0 .never hin hr r [] bl1 tab _ hP
  rwa [← est] at this

#guard_axioms once_ready
#guard_axioms p06_seg_state
#guard_axioms p06_walk_state

end ProverX64V3Clmul.Runtime.Witness.Joint
