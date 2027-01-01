module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverX64V3Clmul.Execute.ExecOnce.SegRunLanes
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolShare
public import ProverX64V3Clmul.Execute.SegRun.Top.SegRunShared
public import ProverX64V3Clmul.Execute.SegRun.Top.LayoutPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadBounds
import ProverAsm.Heavy

/-!
# `segments::run`'s contract as `execute_once` takes it (x86-64)

`segRun_in`: `SegRunIn`, from the run of `segments::run` to its epilogue (`OnceRuns`) at each call that `execute_once` makes. What such a call has
(`OnceEntry`) is proved here from the call's state: the precondition, the addresses, the loop's bounds, the pool that is there, and the ready state.
`segRun_in_and`: with one more fact of the epilogue's memory.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre StartPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)
open ProverX64V3Clmul.Execute.WalkMem (MemWalkKit fixedKit rowsHeld)

@[expose] public section

/-- **What a call of `segments::run` by `execute_once` has at its entry**, for the caller's shared memory `H`; `cell`, `off`: the dispatcher's `WORKER_ID` and the offset of
its `SCRATCH`; `σs`, `ms`: the start of `cpu::prove`'s call. -/
structure OnceEntry [Host] (I : WalkState GPow → Prop) (cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (H : BitVec 64 → Prop) (e : Ctx) : Prop where
  pre : StartPre e
  layout : Layout e
  /-- The bounds of the model's state that each pass keeps (`LoopBy`). -/
  loop : I e.x0
  pool : PoolRest e e.σ0 e.tb0 e.bl0 e.m0.dmem
  env : ∃ W, e.E = topoEnv W
  fit : ScratchDtpoff off
  /-- The bytes that the call only reads are off the pool and the setups' objects. -/
  roOff : RoOff e
  /-- What the environment reads is none that a dispatch may change. -/
  reads : ReadsOff e
  /-- What a dispatch may write is the caller's shared memory. -/
  writes : ∀ q, e.E.writes e.m0 q → HeldMem e.σ0 H q
  ready : ∃ M, ReadyCtx cell off σs ms e e H M

/-- A kit at fixed shared reads. -/
def FixedKit (K : MemWalkKit) : Prop := ∃ R, K = fixedKit R rowsHeld

/-- **`OnceRuns` for the calls whose plan and first state satisfy `F`.** -/
def OnceRunsAt [Host] (F : ProverAsm.Model.Execute.Plan → WalkState GPow → Prop) (I : WalkState GPow → Prop) (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat)
    (σs : RtState) (ms : MachineData) (KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) : Prop :=
  ∀ (R H : BitVec 64 → Prop) (e : Ctx), e.K = fixedKit R rowsHeld → e.KSreads = R → e.KSentries = KE R → e.rt = rt → e.S = S →
    Placed ProverX64V3Clmul.Execute.SegmentsRun.code e.k → F e.plan e.x0 → OnceEntry I cell off σs ms H e →
    ∃ G : Ctx → Prop, (∀ c, G c → (∃ M, ReadyCtx cell off σs ms e c H M) ∧ EntryPre c ∧ Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k ∧ Layout c ∧ ReadsOff c) ∧
      Eventually (step1 Host.exe) (fun st' ↦ (∃ c, G c ∧ AtRet c st') ∨ Stp st') ⟨e.m0, Host.addrOf e.k⟩

/-- **`OnceRunsAt` for the calls whose kit satisfies `A`**, with the reads `R`. -/
def OnceRunsFor [Host] (A : MemWalkKit → Prop) (F : ProverAsm.Model.Execute.Plan → WalkState GPow → Prop) (I : WalkState GPow → Prop) (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat)
    (σs : RtState) (ms : MachineData) (KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) : Prop :=
  ∀ (R H : BitVec 64 → Prop) (e : Ctx), A e.K → e.K.reads = R → e.KSreads = R → e.KSentries = KE R → e.rt = rt → e.S = S →
    Placed ProverX64V3Clmul.Execute.SegmentsRun.code e.k → F e.plan e.x0 → OnceEntry I cell off σs ms H e →
    ∃ G : Ctx → Prop, (∀ c, G c → (∃ M, ReadyCtx cell off σs ms e c H M) ∧ EntryPre c ∧ Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k ∧ Layout c ∧ ReadsOff c) ∧
      Eventually (step1 Host.exe) (fun st' ↦ (∃ c, G c ∧ AtRet c st') ∨ Stp st') ⟨e.m0, Host.addrOf e.k⟩

/-- **`OnceRunsAt` for the calls whose kit satisfies `A`, with the reads `R`**, and with the fact `Y` of the epilogue's memory, the result's place and the steps' `Vec`. -/
def OnceRunsAnd [Host] (Y : DataMem → BitVec 64 → BitVec 64 → Prop) (A : MemWalkKit → Prop) (F : ProverAsm.Model.Execute.Plan → WalkState GPow → Prop) (I : WalkState GPow → Prop) (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat)
    (σs : RtState) (ms : MachineData) (KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) : Prop :=
  ∀ (R H : BitVec 64 → Prop) (e : Ctx), A e.K → e.K.reads = R → e.KSreads = R → e.KSentries = KE R → e.rt = rt → e.S = S →
    Placed ProverX64V3Clmul.Execute.SegmentsRun.code e.k → F e.plan e.x0 → OnceEntry I cell off σs ms H e →
    ∃ G : Ctx → Prop, (∀ c, G c → (∃ M, ReadyCtx cell off σs ms e c H M) ∧ EntryPre c ∧ Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k ∧ Layout c ∧ ReadsOff c) ∧
      Eventually (step1 Host.exe) (fun st' ↦ (∃ c, G c ∧ AtRet c st' ∧ Y st'.data.dmem c.res c.la) ∨ Stp st') ⟨e.m0, Host.addrOf e.k⟩

/-- **The runs of `segments::run` from such calls**, to the epilogue in a context that starts with the ready state, or to a stop. `I`: the
bounds of the model's state that each pass keeps; `KE`: the workers' kit's entries. -/
def OnceRuns [Host] (I : WalkState GPow → Prop) (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData)
    (KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) : Prop :=
  ∀ (R H : BitVec 64 → Prop) (e : Ctx), e.K = fixedKit R rowsHeld → e.KSreads = R → e.KSentries = KE R → e.rt = rt → e.S = S →
    Placed ProverX64V3Clmul.Execute.SegmentsRun.code e.k → OnceEntry I cell off σs ms H e →
    ∃ G : Ctx → Prop, (∀ c, G c → (∃ M, ReadyCtx cell off σs ms e c H M) ∧ EntryPre c ∧ Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k ∧ Layout c ∧ ReadsOff c) ∧
      Eventually (step1 Host.exe) (fun st' ↦ (∃ c, G c ∧ AtRet c st') ∨ Stp st') ⟨e.m0, Host.addrOf e.k⟩

end

public section

/-- **`execute_once`'s first state has the loop's bounds**: no step, no count, no link, no read, no Keccak row. -/
theorem loopBy_seed {cp : ProverAsm.Model.Execute.Compiled} {wit : List (String × List (List LeanVM.Parameters.E))} {mf : Nat} {v0 v1 : LeanVM.Parameters.E} :
    LoopBy (seedState cp wit mf v0 v1) where
  counts := ⟨fun k ↦ by
    have h : ((seedState cp wit mf v0 v1).1.cells k).count = 0 := by
      show (pubCells v0 v1 k).count = 0
      simp only [pubCells, putC]
      split
      · rfl
      · split <;> rfl
    omega, Nat.zero_le _⟩
  sizes := .of_seed (fun _ ↦ rfl) rfl rfl (Nat.zero_le _)

/-- **The dispatcher's block of thread-local storage at the call.** -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.CallShare.tls [Host] {tb cell : BitVec 64} {off S T : Nat} {σs r : RtState} {ms d : MachineData} {G R : BitVec 64 → Prop}
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} {bl : List ProverAsm.Statement.TranscriptTier.Region} (h : CallShare tb cell off σs ms G S T r t d R bl) : r.tls 0 = tb := by
  obtain ⟨H, ⟨⟨M, hr, -⟩, -⟩, -⟩ := h.pool
  rcases hr.pool with hc | ⟨T, p, wp, sc, h1, -, h3, -⟩
  · obtain ⟨line, hs, -⟩ := hc.scratch
    exact (hs 0 Nat.one_pos).2.2.2.2.1
  · have hT : 0 < T := by
      obtain ⟨_, _, -, -, -, -, h1⟩ := h3.1.1
      exact h1
    exact (h3.1.2.2.2.1 0 hT).2.2.2.2.1.trans h1

variable [Host] {I : WalkState GPow → Prop} {Stp : MachineState → Prop} {rt : Runtime} {tb : BitVec 64} {off S k : Nat} {σ0 : RtState} {m0 : MachineData} {G : BitVec 64 → Prop}
  {D : ProverAsm.Model.Execute.Plan → Nat → WalkState GPow → RtState → Option ProverX64V3Clmul.Hints.GPowHdr → MachineData → (BitVec 64 → Prop) → List ProverAsm.Statement.TranscriptTier.Region → Prop}
  {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}

/-- **A kit `K` for a call that has the reads `R`**: it satisfies `A`, it reads no more, the callee's precondition holds for it, and its postcondition gives the one for `R`. -/
structure KitFor (A : MemWalkKit → Prop) (V : ProverAsm.Contract.Prove.EntryImage.ExecVocab) (rt : Runtime) (S : Nat) (G : BitVec 64 → Prop) (R : BitVec 64 → Prop) (r : RtState) (H : BitVec 64 → Prop)
    (plan : ProverAsm.Model.Execute.Plan) (prog : LeanVM.Semantics.LeanIsaProgram) (T : Nat) (s : WalkState GPow) (bl : List ProverAsm.Statement.TranscriptTier.Region)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) (m : MachineData) (K : MemWalkKit) : Prop where
  ok : A K
  sub : ∀ q, K.reads q → R q
  pre : ∀ W : BitVec 64 → Prop, (∀ q, W q → G q) → SegRunPre K (topoEnv W) rt S r plan prog T s [] bl t m
  post : ∀ m', SegRunPostShared K V rt S r H plan prog T s [] bl m m' → SegRunPostShared (fixedKit R rowsHeld) V rt S r H plan prog T s [] bl m m'

omit [Host] in
/-- A fixed kit is known by its reads. -/
theorem FixedKit.of_reads {K : MemWalkKit} {R : BitVec 64 → Prop} (h : FixedKit K) (e : K.reads = R) : K = fixedKit R rowsHeld := by
  obtain ⟨R', rfl⟩ := h
  obtain rfl : R' = R := e
  rfl

/-- The call's own kit. -/
theorem KitFor.fixed {V : ProverAsm.Contract.Prove.EntryImage.ExecVocab} {R H : BitVec 64 → Prop} {r : RtState} {plan : ProverAsm.Model.Execute.Plan} {prog : LeanVM.Semantics.LeanIsaProgram}
    {T : Nat} {s : WalkState GPow} {bl : List ProverAsm.Statement.TranscriptTier.Region} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {m : MachineData}
    (h : ∀ W : BitVec 64 → Prop, (∀ q, W q → G q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r plan prog T s [] bl t m) :
    KitFor FixedKit V rt S G R r H plan prog T s bl t m (fixedKit R rowsHeld) := ⟨⟨R, rfl⟩, fun _ h ↦ h, h, fun _ h ↦ h⟩

omit [Host] in
/-- The call's shared facts for fewer reads. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.CallShare.mono [Host] {cell : BitVec 64} {T : Nat} {r : RtState} {d : MachineData} {R R' : BitVec 64 → Prop}
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} {bl : List ProverAsm.Statement.TranscriptTier.Region} (h : CallShare tb cell off σ0 m0 G S T r t d R bl) (hs : ∀ q, R' q → R q) :
    CallShare tb cell off σ0 m0 G S T r t d R' bl :=
  have ro : ∀ q, CallRo R' d q → CallRo R d q := fun q hq ↦ hq.imp_right (·.imp_left (hs q))
  { h with
    pool := h.pool.imp fun _ h ↦ ⟨h.1, fun q hq ↦ have ⟨a, b, c, e, f⟩ := h.2 q hq; ⟨a, b, c, fun hx ↦ e (ro q hx), f⟩⟩
    ro := fun q hq ↦ h.ro q (ro q hq) }

/-- **`segRun_in_at` with a kit that satisfies `A`** (`hK`), and with the fact `Y` of the epilogue's memory, the result's place and the steps' `Vec`. -/
theorem segRun_in_and {Y : DataMem → BitVec 64 → BitVec 64 → Prop} {A : MemWalkKit → Prop} {F : ProverAsm.Model.Execute.Plan → WalkState GPow → Prop} (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hS : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hD : ∀ plan T s r t d R bl, D plan T s r t d R bl → F plan s ∧ I s ∧ NoWrap (reg d .rsi) 48 ∧
      ∃ G', CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 G' S T r t d R bl ∧ ∀ q, G' q → G q)
    (hK : ∀ R r H plan prog T s bl t m, D plan T s r t m R bl → (∀ W : BitVec 64 → Prop, (∀ q, W q → G q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r plan prog T s [] bl t m) →
      ∃ K, KitFor A (publishVocab tb off σ0 m0 m0.dmem) rt S G R r H plan prog T s bl t m K)
    (hrun : OnceRunsAnd Y A F I Stp rt S (tb + addrOf workerIdDtpoffLabel) off σ0 m0 KE) : SegRunInAnd Y Stp (publishVocab tb off σ0 m0 m0.dmem) rt S G D := by
  rintro R r H plan prog T s bl t m ⟨hpre, hd, hsh, hoff⟩
  obtain ⟨hF, hs, hpl, G', hC, hG⟩ := hD _ _ _ _ _ _ _ _ hd
  obtain ⟨K, hKit⟩ := hK _ _ H _ _ _ _ _ _ _ hd hpre
  have hpre := hKit.pre
  have hC := hC.mono hKit.sub
  obtain rfl := hC.tls
  rw [show Kraken.label! segRunLabel = Host.addrOf k from hp.label (j := 0) rfl]
  let e0 : Ctx := { K := K, KSreads := K.reads, KSentries := KE K.reads, E := topoEnv fun _ ↦ False, rt := rt, S := S, σ0 := r, plan := plan, prog := prog,
                    threads := T, x0 := s, es0 := [], bl0 := bl, tb0 := t, m0 := m, k := k }
  obtain ⟨W, -, hst, hcall, hrest, hro, hrd, -⟩ := pool_of_call (c := e0) (Sd := 0) hC hpre hG (by show 0 + drainFrame + 232 ≤ S + _; omega)
  have hL : Layout (e0.withW W) := .of_pre hst.toSegRunPre (fun q hq ↦ (hst.planOff q hq).2) hpl hC.here.noWrap.1 (.of_reads fun q hq ↦ .inr (.inl hq))
    ⟨hal _ (.head _), hal _ (.tail _ (.head _))⟩
  have hpool : (∃ P l, PoolSite (e0.withW W) P r l t bl m.dmem ∧ P.tbs 0 = r.tls 0 ∧ P.off = off ∧ P.cell = r.tls 0 + addrOf workerIdDtpoffLabel ∧
        ∀ q, W q → WarmW (e0.withW W) P l q) ∨
      ∃ (J : Image) (line : BitVec 64 × Nat), ColdSite J (e0.withW W) r (r.tls 0) off line m.dmem ∧ ∀ q, W q → ColdW (e0.withW W) line q := by
    rcases hcall with ⟨P, l, A, h0, h1, h2, -, hw⟩ | ⟨line, C, -, hw⟩
    · refine .inl ⟨P, l, A, h0, h1, h2, fun q hq ↦ ?_⟩
      rcases (hw q).1 hq with h | h | h | ⟨b, hb, h⟩
      · exact .inl h
      · exact .inr (.inl ⟨h.1, .inl h⟩)
      · exact .inr (.inl ⟨h.1, .inr h.2⟩)
      · obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
        refine .inr (.inr ⟨i, List.mem_range.1 hi, ?_⟩)
        rcases List.mem_cons.1 hb with rfl | hb
        · exact .inl h
        · rw [List.mem_singleton.1 hb] at h
          exact .inr h
    · refine .inr ⟨_, line, C, fun q hq ↦ ?_⟩
      rcases (hw q).1 hq with h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · rw [scratchCell_obj C.cold.loader.scratch] at h
        exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
  obtain ⟨hW, hT, M, hM⟩ := ready_start (e := e0.withW W) (H := H) hsh.1 hoff hC.here proveImage_statics hst.table.1
    (hpool.imp_left fun ⟨P, l, A, h⟩ ↦ ⟨P, l, A.ready, h⟩)
  obtain ⟨Gs, hGs, hr⟩ := hrun K.reads H (e0.withW W) hKit.ok rfl rfl rfl rfl rfl hp hF ⟨hst, hL, hs, hrest, ⟨W, rfl⟩, hC.here.loader.scratch, hro, hrd, hW, M, hM⟩
  exact (segRun_shared_and hr hGs hL hst.rt.2.2.1 (fun b hb ↦ (hst.live b hb).1) hW hT hsh.2).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, hKit.post _ h.2.2.1, h.2.2.2⟩

/-- **`segRun_in_at` with a kit that satisfies `A`** (`hK`). -/
theorem segRun_in_for {A : MemWalkKit → Prop} {F : ProverAsm.Model.Execute.Plan → WalkState GPow → Prop} (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hS : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hD : ∀ plan T s r t d R bl, D plan T s r t d R bl → F plan s ∧ I s ∧ NoWrap (reg d .rsi) 48 ∧
      ∃ G', CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 G' S T r t d R bl ∧ ∀ q, G' q → G q)
    (hK : ∀ R r H plan prog T s bl t m, D plan T s r t m R bl → (∀ W : BitVec 64 → Prop, (∀ q, W q → G q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r plan prog T s [] bl t m) →
      ∃ K, KitFor A (publishVocab tb off σ0 m0 m0.dmem) rt S G R r H plan prog T s bl t m K)
    (hrun : OnceRunsFor A F I Stp rt S (tb + addrOf workerIdDtpoffLabel) off σ0 m0 KE) : SegRunIn Stp (publishVocab tb off σ0 m0 m0.dmem) rt S G D :=
  (segRun_in_and (Y := fun _ _ _ ↦ True) hp hal hS hD hK fun R H e a0 a1 a2 a3 a4 a5 a6 a7 a8 ↦ (hrun R H e a0 a1 a2 a3 a4 a5 a6 a7 a8).imp fun _ h ↦
    ⟨h.1, h.2.mono fun _ h ↦ h.imp_left fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, h2, trivial⟩⟩).plain

/-- At a fixed kit. -/
theorem OnceRunsAt.fixed {F : ProverAsm.Model.Execute.Plan → WalkState GPow → Prop} {cell : BitVec 64} (h : OnceRunsAt F I Stp rt S cell off σ0 m0 KE) :
    OnceRunsFor FixedKit F I Stp rt S cell off σ0 m0 KE := fun R H e a0 a1 ↦ h R H e (a0.of_reads a1)

/-- **`segRun_in` for the calls whose plan and first state satisfy `F`.** -/
theorem segRun_in_at {F : ProverAsm.Model.Execute.Plan → WalkState GPow → Prop} (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hS : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hD : ∀ plan T s r t d R bl, D plan T s r t d R bl → F plan s ∧ I s ∧ NoWrap (reg d .rsi) 48 ∧
      ∃ G', CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 G' S T r t d R bl ∧ ∀ q, G' q → G q)
    (hrun : OnceRunsAt F I Stp rt S (tb + addrOf workerIdDtpoffLabel) off σ0 m0 KE) : SegRunIn Stp (publishVocab tb off σ0 m0 m0.dmem) rt S G D :=
  segRun_in_for hp hal hS hD (fun _ _ _ _ _ _ _ _ _ _ _ h ↦ ⟨_, .fixed h⟩) hrun.fixed

/-- **`segments::run`'s contract as `execute_once` takes it.** `hp`: the code; `hal`: the constant pools' alignment (the image); `hS`: room for a dispatch's stack;
`hD`: what `execute_once` says of the call: its first state's bounds, the plan's header, the shared memory (`CallShare`); `hrun`: the run to the epilogue. -/
theorem segRun_in (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hS : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hD : ∀ plan T s r t d R bl, D plan T s r t d R bl → I s ∧ NoWrap (reg d .rsi) 48 ∧
      ∃ G', CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 G' S T r t d R bl ∧ ∀ q, G' q → G q)
    (hrun : OnceRuns I Stp rt S (tb + addrOf workerIdDtpoffLabel) off σ0 m0 KE) : SegRunIn Stp (publishVocab tb off σ0 m0 m0.dmem) rt S G D :=
  segRun_in_at (F := fun _ _ ↦ True) hp hal hS (fun plan T s r t d R bl h ↦ ⟨trivial, hD plan T s r t d R bl h⟩) fun R H e a1 a2 a3 a4 a5 hp _ hE ↦ hrun R H e a1 a2 a3 a4 a5 hp hE

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_in_and
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_in_for
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_in_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_in
