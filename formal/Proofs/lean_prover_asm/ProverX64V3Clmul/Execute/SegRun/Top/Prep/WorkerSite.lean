module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Worker
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Keep
public import ProverX64V3Clmul.Execute.SegRun.Launch.ConstKeep

/-!
# `segments::run`'s dispatch (x86-64): a segment worker's entry, and its read-only data

The segment worker is entered by a direct call (one thread) or by the pool's jobs. `AtWorker` is
what both entries give: from the launch's memory `d` and the runtime `σ` there, the worker's machine
`m` and the runtime `σ1` at its entry, for the segments of its RSI and RDX. The bytes `Ch` may have
changed since the launch; the others that the launch leaves (`AtLaunch`), and those of the pages `P`, are data memory, not the
runtime's and off the worker's stack. It says nothing of how the dispatch was made. The worker's runtime `rt` need not be the
launch's: a claim's proof has it on a ghost runtime, which owns all but the claim's bytes and the blocks `Lv`.

- `PoolsRo`: the segment workers' constant pools (`SegWalk.segPoolRegions`) at the launch;
  `poolsRo_of`: from the entry's precondition (`SegRunPre.segPools`), carried by `Sofar`;
- `roAt_walk`: the workers' read-only data (`walkConsts`, `segConsts`) at the launch: safe, off
  `TABLE`, the call's blocks, the plan's shared reads and `Ch`;
- `AtWorker.area`, `AtWorker.offTable`: such a region at the worker's entry.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt OffTable ConstArea tableLabel tableBytes
  dlog_unique inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre SegRunRoAt RoPlaced segRunFrame segRunRoRegions segRunImageRegions)
open ProverX64V3Clmul.Execute.SegRun (workerFrame walkConsts keccakRoRegions)
open ProverX64V3Clmul.Execute.WalkMem (roData constRegs)
open ProverX64V3Clmul.Execute.WalkMem.E2.Callee (apart_of_bytes)
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyGroupLabel)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

@[expose] public section

/-- **The segment workers' constant pools at the launch**: their bytes; safe, off `TABLE`, the
call's blocks `lv` and the bytes `Ch`. -/
structure PoolsRo [Host] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (d : DataMem)
    (lv : List Region) (Ch : BitVec 64 → Prop) : Prop where
  bytes : SegWalk.SegPoolsAt d
  noWrap : ∀ r ∈ SegWalk.segPoolRegions, NoWrap r.1 r.2
  at' : ∀ q, InRegions SegWalk.segPoolRegions q → Safe c σ d q ∧ ¬ TableMem tb q ∧
    ¬ InRegions lv q ∧ ¬ Ch q

/-- **A read-only region at the launch**: not empty, not wrapping, its bytes safe, off `TABLE`, the
call's blocks, the plan's shared reads and the bytes `Ch`. -/
def RoAt [Host] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (d : DataMem) (lv : List Region)
    (Ch : BitVec 64 → Prop) (r : Region) : Prop :=
  0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q →
    Safe c σ d q ∧ ¬ TableMem tb q ∧ ¬ InRegions lv q ∧ ¬ c.K.reads q ∧ ¬ Ch q

/-- **A segment worker's entry** (the module doc), with `S` bytes of stack below its frame: its
stack, its direction flag, RSP's alignment; RDI the closure's environment; its segments among the
`segs`; what the launch leaves; the frame's bytes from `R + 24` and the safe bytes, but `Ch`, as at
the launch; `TABLE` in a state `tb1`, off the stack, its memory new since the launch no byte the
launch leaves. -/
structure AtWorker [Host] (c : Ctx) (rt : Runtime) (P : BitVec 64 → Prop) (Lv : List Region) (σ : RtState) (tb : Option GPowHdr) (d : DataMem)
    (Ch : BitVec 64 → Prop) (segs S : Nat) (σ1 : RtState) (m : MachineData) : Prop where
  rt : RtPre rt (S + workerFrame) σ1 m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  rdi : reg m .rdi = c.R + 448#64
  hi : (reg m .rdx).toNat ≤ segs
  good : ∀ q, AtLaunch c σ d q → ¬ Ch q ∨ P q →
    (m.dmem.get? q).isSome ∧ ¬ σ1.own q ∧ ¬ scratchRet m (S + workerFrame) q
  frame : ∀ o, 24 ≤ o → o < 2448 → ¬ Ch (c.R + BitVec.ofNat 64 o) →
    m.dmem.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)
  same : ∀ q, Safe c σ d q → ¬ Ch q → m.dmem.get? q = d.get? q
  live : ∀ b ∈ Lv, b ∈ σ1.live
  table : ∃ tb1, DlogTableAt σ1 m.dmem tb1 ∧
    (∀ hb, tb1 = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2) ∧
    ∀ q, TableMem tb1 q → ¬ scratchRet m (S + workerFrame) q ∧
      (AtLaunch c σ d q → ¬ Ch q ∨ P q → TableMem tb q)

end

public section

variable [Host] {c : Ctx} {σ σ1 : RtState} {tb : Option GPowHdr} {d : DataMem}
  {lv : List Region} {Ch : BitVec 64 → Prop} {segs S : Nat} {m : MachineData}
  {rt : Runtime} {P : BitVec 64 → Prop} {Lv : List Region}

/-! ## The read-only data at the launch -/

/-- **The entry's facts that `Sofar` does not carry**: the plan well formed; the shared reads none of a GOT slot's bytes or of the read-only data; the read-only objects
and the workers' pools, their bytes and places; `TABLE`. -/
structure Orig (c : Ctx) : Prop where
  planWF : ProverAsm.Model.Execute.PlanWF c.plan
  readsGot : ∀ p, c.K.reads p → ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i
  roReads : ∀ p, InRegions segRunImageRegions p → ¬ c.K.reads p
  segRo : SegRunRoAt c.m0.dmem ∧ RoPlaced c.E c.S c.σ0 c.bl0 c.tb0 c.m0 segRunRoRegions
  segPools : SegWalk.SegPoolsAt c.m0.dmem ∧ RoPlaced c.E c.S c.σ0 c.bl0 c.tb0 c.m0 SegWalk.segPoolRegions
  table : ProverX64V3Clmul.Hints.DlogTableAt c.σ0 c.m0.dmem c.tb0

theorem Orig.of_pre (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) : Orig c :=
  ⟨h.planWF, h.readsGot, h.roReads, ⟨h.segRo.1, h.segRo.2.1⟩, h.segPools, h.table.1⟩

omit [Host] in
/-- The workers' pools are read-only bytes. -/
theorem pool_ro [Kraken.Labels] {c : Ctx} {q : BitVec 64} (h : InRegions SegWalk.segPoolRegions q) : Top.RoByte c q :=
  let ⟨r, hr, hin⟩ := h
  .inl ⟨r, by unfold segRunImageRegions; exact List.mem_append_right _ (List.mem_append_right _ hr), hin⟩

/-- **The segment workers' constant pools at the launch** (`PoolsRo`), from the entry's precondition,
carried by `Sofar`; `htm`: `LaunchFacts.poolsTable`. -/
theorem poolsRo_of
    (h0 : Orig c)
    (hso : Sofar c σ lv tb d) (htm : ∀ q, InRegions SegWalk.segPoolRegions q → ¬ TableMem tb q)
    (hch : ∀ q, InRegions SegWalk.segPoolRegions q → ¬ Ch q) : PoolsRo c σ tb d lv Ch := by
  have key := fun q (hq : InRegions SegWalk.segPoolRegions q) ↦ h0.segPools.2.byte hq
  have ro := fun q (hq : InRegions SegWalk.segPoolRegions q) ↦
    have ⟨k1, k2, k3, k4, _, k6, k8⟩ := key q hq
    ro_of_sofar hso ⟨k1, k2, k3, k4, k6, k8.2⟩ (htm q hq)
  refine ⟨h0.segPools.1.of_agree fun q hq ↦ (ro q hq).1,
    fun r hr ↦ (h0.segPools.2 r hr).2.1, fun q hq ↦ ⟨⟨⟨(ro q hq).2.1, ?_⟩, (key q hq).2.1⟩,
      htm q hq, fun ⟨b, hb, hin⟩ ↦ (ro q hq).2.2 ⟨b, hso.live_of_lv hb, hin⟩, hch q hq⟩⟩
  rw [(ro q hq).1]
  exact (key q hq).1

omit [Host] in
/-- The segment workers' pools among `walkConsts` and `segConsts`: the rest is constant data the
call's callees read. -/
theorem mem_image_args [Kraken.Labels] {q : Kraken.Label × List UInt8} (hq : q ∈ argsConsts) :
    (addrOf q.1, 16) ∈ segRunImageRegions := by
  unfold segRunImageRegions segRunRoRegions
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))))

/-- **The segment workers' read-only data at the launch** (`RoAt`): `hch`, the bytes `Ch` no
constant data; `hro`, `MergeKeep.roTable`. -/
theorem roAt_walk (hL : Layout c)
    (h0 : Orig c)
    (hso : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) (hargs : ArgsEnv c σ d)
    (hro : ∀ q, (∃ r ∈ ExecOnce.runRoData, InRange (addrOf r.1) r.2.length q) ∨ ArgsFoot q →
      ¬ TableMem tb q)
    (hP : PoolsRo c σ tb d lv Ch) (hch : ∀ q, ConstRead c q → ¬ Ch q) :
    ∀ r ∈ walkConsts ++ HashTable.poolRegions SegWalk.segConsts, RoAt c σ tb d lv Ch r := by
  have mk : ∀ r : Region, 0 < r.2 → NoWrap r.1 r.2 → r ∈ segRunImageRegions →
      (∀ q, InRange r.1 r.2 q → ConstRead c q) → RoAt c σ tb d lv Ch r :=
    fun r hp hn hi hc ↦ ⟨hp, hn, fun q hq ↦ ⟨(hc q hq).safe hL hso henv hargs,
      (hc q hq).notTable henv hro,
      fun ⟨b, hb, hin⟩ ↦ hso.lv_not_constRead hb (hc q hq) hin,
      h0.roReads q ⟨r, hi, hq⟩, hch q (hc q hq)⟩⟩
  have pool : ∀ r ∈ SegWalk.segPoolRegions, RoAt c σ tb d lv Ch r := fun r hr ↦
    ⟨SegWalk.segPoolRegions_pos r hr, hP.noWrap r hr, fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hP.at' q ⟨r, hr, hq⟩
      refine ⟨h1, h2, h3, h0.roReads q ⟨r, ?_, hq⟩, h4⟩
      unfold segRunImageRegions
      exact List.mem_append_right _ (List.mem_append_right _ hr)⟩
  have cr : ∀ r ∈ constRegs, r ∈ segRunImageRegions := fun r hr ↦ by
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hr)))
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · refine pool r ?_
    unfold SegWalk.segPoolRegions
    exact List.mem_append_right _ hr
  unfold walkConsts at hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · refine mk r (errConstRegions_pos r hr) (henv.errConsts.1.2 r hr).1 ?_ fun q hq ↦
      .inr (.inr (.inr (.inr (.inl ⟨r, hr, hq⟩))))
    unfold segRunImageRegions
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  rcases List.mem_append.mp hr with hr | hr
  swap
  · rcases List.mem_cons.mp hr with rfl | hr
    · have hq : (emptyGroupLabel, List.replicate 16 HashTable.ctrlEmpty) ∈ argsConsts :=
        List.mem_cons_self
      exact mk _ (Nat.succ_pos _) (hargs.consts _ hq).1.2.1 (mem_image_args hq) fun q hin ↦
        .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, hq, by simpa using hin⟩))))))
    · have hrd : r ∈ roData := List.mem_append_right _ hr
      refine mk r (roData_pos r hrd) (henv.ro r hrd).2.1 ?_ fun q hq ↦ .inr (.inl ⟨r, hrd, hq⟩)
      unfold segRunImageRegions
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hrd)))
  rcases List.mem_append.mp hr with hr | hr
  swap
  · exact pool r hr
  have hcr : r ∈ constRegs := hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact mk _ (Nat.succ_pos _) (henv.consts.1.1 l hl).2.2.1 (cr _ hcr) fun q hq ↦
      .inr (.inr (.inl (.inl ⟨l, hl, hq⟩)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact mk _ (Nat.succ_pos _) henv.consts.1.2.2.1 (cr _ hcr) fun q hq ↦
        .inr (.inr (.inl (.inr (.inl hq))))
    · exact mk _ (Nat.succ_pos _) henv.consts.2.2.1.1 (cr _ hcr) fun q hq ↦
        .inr (.inr (.inr (.inl hq)))
    · exact mk _ (Nat.succ_pos _) henv.consts.1.2.1.2.1.2.1 (cr _ hcr) fun q hq ↦
        .inr (.inr (.inl (.inr (.inr hq))))

/-! ## At the worker's entry -/

omit [Host] in
private theorem stack_top {a n : Nat} (h1 : n ≤ a) (h2 : a + 8 ≤ 2 ^ 64) : a - n + (n + 8) ≤ 2 ^ 64 := by
  omega

/-- The worker's stack does not wrap. -/
theorem AtWorker.stack_noWrap (H : AtWorker c rt P Lv σ tb d Ch segs S σ1 m) :
    NoWrap (rspOf m - BitVec.ofNat 64 (S + workerFrame)) (S + workerFrame + 8) := by
  obtain ⟨k1, k2, -⟩ := H.rt.1
  unfold NoWrap
  rw [toNat_sub_ofNat_le k1]
  exact stack_top k1 k2

/-- **A region the launch leaves is constant data at the worker's entry** (`ConstArea`). -/
theorem AtWorker.area (H : AtWorker c rt P Lv σ tb d Ch segs S σ1 m) {a : BitVec 64} {n : Nat}
    (h0 : 0 < n) (hn : NoWrap a n) (h : ∀ q, InRange a n q → AtLaunch c σ d q ∧ ¬ Ch q) :
    ConstArea σ1 m (S + workerFrame) a n :=
  ⟨hn, apart_of_bytes hn H.stack_noWrap h0 (Nat.succ_pos _) fun q hq hs ↦
    (H.good q (h q hq).1 (.inl (h q hq).2)).2.2 hs, fun _ hi ↦ (H.good _ (h _ (inRange_off0 hi)).1 (.inl (h _ (inRange_off0 hi)).2)).2.1⟩

/-- **A region the launch leaves, off `TABLE` there, is off it at the worker's entry**, in whatever
state `TABLE` is. -/
theorem AtWorker.offTable (H : AtWorker c rt P Lv σ tb d Ch segs S σ1 m) {rs : List Region}
    (h : ∀ r ∈ rs, 0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q →
      AtLaunch c σ d q ∧ ¬ Ch q ∧ ¬ TableMem tb q) {tb' : Option GPowHdr}
    (ht : DlogTableAt σ1 m.dmem tb') : OffTable tb' rs := by
  obtain ⟨tb1, h1, hpos, hT⟩ := H.table
  obtain rfl : tb1 = tb' := dlog_unique h1 ht fun _ _ ↦ rfl
  intro r hr
  obtain ⟨h0, hn, hq⟩ := h r hr
  refine ⟨apart_of_bytes hn h1.2.1 h0 (by decide) fun q hin ht' ↦
    (hq q hin).2.2 ((hT q (.inl ht')).2 (hq q hin).1 (.inl (hq q hin).2.1)), fun g hg b hb ↦ ?_⟩
  subst hg
  exact apart_of_bytes hn (tableBlocks_live h1 b hb).2.2 h0 (hpos g rfl b hb) fun q hin ht' ↦
    (hq q hin).2.2 ((hT q (.inr ⟨g, rfl, b, hb, ht'⟩)).2 (hq q hin).1 (.inl (hq q hin).2.1))

/-- A read-only region of the launch, at the worker's entry. -/
theorem AtWorker.ro (H : AtWorker c rt P Lv σ tb d Ch segs S σ1 m) {r : Region}
    (h : RoAt c σ tb d lv Ch r) : ConstArea σ1 m (S + workerFrame) r.1 r.2 ∧
      (∀ tb', DlogTableAt σ1 m.dmem tb' → OffTable tb' [r]) ∧
      ∀ q, InRange r.1 r.2 q → m.dmem.get? q = d.get? q :=
  ⟨H.area h.1 h.2.1 fun q hq ↦ ⟨atLaunch_safe (h.2.2 q hq).1, (h.2.2 q hq).2.2.2.2⟩,
    fun _ ht ↦ H.offTable (fun r' hr' ↦ by
      obtain rfl := List.mem_singleton.mp hr'
      exact ⟨h.1, h.2.1, fun q hq ↦ ⟨atLaunch_safe (h.2.2 q hq).1, (h.2.2 q hq).2.2.2.2, (h.2.2 q hq).2.1⟩⟩) ht,
    fun q hq ↦ H.same q (h.2.2 q hq).1 (h.2.2 q hq).2.2.2.2⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
