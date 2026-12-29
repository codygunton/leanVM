module

public import ProverX64V3Clmul.Execute.ExecOnce.PoolEnv
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolStart
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.EntrySofar
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PoolRest
public import ProverAsm.Contract.Prove.LayoutWarm
import ProverAsm.Heavy

/-!
# The pool at directive 0 of `segments::run`, from the state of its caller (x86-64)

`pool_exact`: the caller (`execute_once`) holds the pool as shared memory `H` (`ReadySharedAt`). Every byte that the pool's code uses is in `H`
(`PoolUse`, `pool_start`), and the call's objects, its blocks, `TABLE` and its read-only data are not (`CallOff`). So the pool is set up at its place
(`PoolSite`), or there is none (`ColdSite`, with the dispatcher's line): `PoolCall`, and `IN_TASK` is clear. The place, or the line, is the one in memory
at this call: `Plan::new` may have set the pool up, or have made the line longer.

The write set of the environment is **equal** to what a dispatch writes of that pool: `WarmWr`, `ColdWr`. It is known only here, so `pool_exact` gives
it, and the call's precondition is taken for it (`Ctx.withW`).

The image of the cold arm is `setupImage`: `proveImage` has `TABLE` itself, which the call writes.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Kraken.Labels] {I J : Image} {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {m : MachineData}

theorem cells_sub (hs : J.Sub I) : J.cells tb ⊆ I.cells tb := fun r hr ↦ by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
  exact List.mem_map.2 ⟨l, hs.locals hl, rfl⟩

theorem imageRegions_sub (hs : J.Sub I) : imageRegions J tb ⊆ imageRegions I tb := fun _ hr ↦
  (List.mem_append.1 hr).elim (fun h ↦ List.mem_append_left _ (hs.all h)) fun h ↦ List.mem_append_right _ (cells_sub hs h)

theorem ImageLink.of_sub (h : ImageLink I tb) (hs : J.Sub I) : ImageLink J tb where
  link := h.link.of_sub hs
  cellsNoWrap r hr := h.cellsNoWrap r (cells_sub hs hr)
  cellsGot r hr := h.cellsGot r (cells_sub hs hr)
  cellsOff r hr c hc := h.cellsOff r (hs.all hr) c (cells_sub hs hc)
  cellsApart a ha b hb := h.cellsApart a (hs.locals ha) b (hs.locals hb)
  path := h.path

/-- **A part of the image is here.** -/
theorem ImageHere.of_sub (h : ImageHere I S σ tb off m) (hs : J.Sub I) (hJ : setupImage.Sub J) : ImageHere J S σ tb off m where
  sub := hJ
  link := h.link.of_sub hs
  file := h.file.of_sub hs
  loader := ⟨fun l hl ↦ h.loader.got l (hs.got hl), fun l hl ↦ h.loader.weak l (hs.weak hl), fun l hl ↦ h.loader.tls l (hs.tls hl), h.loader.scratch,
    h.loader.cxa⟩
  image r hr := h.image r (imageRegions_sub hs hr)
  hole := h.hole
  stk q hq := fun ⟨r, hr, hin⟩ ↦ h.stk q hq ⟨r, imageRegions_sub hs hr, hin⟩

end

end ProverAsm.Contract.Prove.EntryImage

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches PoolReady)
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (segRunRoRegions segRunFrame)
open ProverX64V3Clmul.Hints (TableMem tableLabel tableBytes)
open ProverX64V3Clmul.Pool.FinishCall (linePos)

@[expose] public section

/-- **What the caller knows of the shared memory `H` at the call**: it is off the call's stack, and none of the objects', the blocks', `TABLE`'s and
the read-only data's; `TABLE`'s memory is the program's; the image is none of the objects' and the blocks'. -/
structure CallOff [Host] (c : Ctx) (H : BitVec 64 → Prop) : Prop where
  stk : ∀ q, H q → ¬ scratchRet c.m0 (c.S + segRunFrame) q
  objs : ∀ q, H q → ¬ InRegions (objRegions c ++ c.bl0) q
  table : ∀ q, H q → ¬ TableMem c.tb0 q
  ro : ∀ q, H q → ¬ InRegions segRunRoRegions q
  tableAt : ∀ q, TableMem c.tb0 q → (c.m0.dmem.get? q).isSome ∧ ¬ c.σ0.own q ∧ GotApart q 1 ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q
  tableLive : ∀ h, c.tb0 = some h → ∀ b ∈ h.blocks ProverAsm.Model.Hints.babyTable, b ∈ c.σ0.live
  image : ∀ q, InRegions (imageRegions setupImage (c.σ0.tls 0)) q → ¬ InRegions (objRegions c ++ c.bl0) q

/-- **The pool at the call**, the one in memory there: `PoolSite` or, with none, `ColdSite` with the dispatcher's line. What the environment writes is
what a dispatch writes of it, no more and no less. -/
def PoolCall [Host] (c : Ctx) (cell : BitVec 64) (off Sd : Nat) : Prop :=
  (∃ P l, PoolSite c P c.σ0 l c.tb0 c.bl0 c.m0.dmem ∧ P.tbs 0 = c.σ0.tls 0 ∧ P.off = off ∧ P.cell = cell ∧ P.Sd = Sd ∧
      ∀ q, c.E.writes c.m0 q ↔ WarmWr c P c.σ0 l c.m0.dmem q) ∨
    ∃ line, ColdSite setupImage c c.σ0 (c.σ0.tls 0) off line c.m0.dmem ∧ ColdOff setupImage c (c.σ0.tls 0) line c.tb0 c.bl0 ∧
      ∀ q, c.E.writes c.m0 q ↔ ColdWr (c.σ0.tls 0) c.threads off line q

/-- The call with the write set `W` in its environment. -/
def Ctx.withW [Kraken.Labels] (c : Ctx) (W : BitVec 64 → Prop) : Ctx := { c with E := ExecOnce.topoEnv W }

end

public section

variable [Host] {c : Ctx} {σs : RtState} {ms : MachineData} {tb cell : BitVec 64} {off Sd : Nat} {H : BitVec 64 → Prop} {q : BitVec 64}

/-- `TABLE` is none of the setups' image. -/
theorem table_image {I : Image} {S : Nat} (K : ImageHere I S c.σ0 tb off c.m0) (ht : (tableLabel, tableBytes) ∈ I.statics)
    (hlive : ∀ h, c.tb0 = some h → ∀ b ∈ h.blocks ProverAsm.Model.Hints.babyTable, b ∈ c.σ0.live)
    (hq : InRegions (imageRegions setupImage tb) q) : ¬ TableMem c.tb0 q := by
  obtain ⟨r, hr, hin⟩ := hq
  rintro (hx | ⟨h, e, b, hb, hx⟩)
  · have ho : Obj.In I (.static (tableLabel, tableBytes)) := ht
    rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact obj_fixed K.link ho (K.sub.fixed hr) hin hx
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
        refine obj_disjoint K.link (a := .static l) (K.sub.statics hl) ho (fun e ↦ ?_) hin hx
        cases e
        exact absurd hl (by decide +kernel)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
      exact obj_disjoint K.link (a := .cell l) (K.sub.locals hl) ho (fun e ↦ Obj.noConfusion e) hin hx
  · exact ((K.image r (imageRegions_sub K.sub hr)).2 q hin).2 b (hlive h e b hb) hx

/-- **`finish`'s stack context** in the call's: `Sd` bytes for `drain`. -/
theorem ctxStack_of {P : PoolPlace} {l : Nat → BitVec 64 × Nat} (rt : RtPre c.rt (c.S + segRunFrame) c.σ0 c.m0) (hal : (rspOf c.m0).toNat % 16 = 8)
    (hSd : P.Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame) : (site c P c.σ0 l c.m0.dmem).CtxStack := by
  obtain ⟨h1, h2, -⟩ := rt.1
  have hN : c.S + segRunFrame = c.S + 2448 + WalkMem.walkFrame := by
    rw [show segRunFrame = 2448 + WalkMem.walkFrame from rfl]
    omega
  rw [hN] at h1
  have hR : c.R.toNat = (rspOf c.m0).toNat - 2440 := by
    show (rspOf c.m0 - BitVec.ofNat 64 2440).toNat = _
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf c.m0).isLt
    omega
  refine ⟨⟨?_, ?_⟩, ?_, hSd, fun q hq ↦ (stk_iff c c.m0.dmem q).1 hq⟩
  · show c.S + WalkMem.walkFrame + 8 ≤ c.R.toNat
    omega
  · show c.R.toNat + 2448 ≤ 2 ^ 64
    omega
  · show c.R.toNat % 16 = 0
    omega

/-- **The blocks that the pool needs** each have a byte that its code uses. -/
theorem needs_use {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {d : DataMem} {σ : RtState} {b : Region} (hpos : 0 < b.2)
    (h : SiteNeeds (site c P σ l d) b) : ∃ q, InRange b.1 b.2 q ∧ PoolUse c P σ l d q := by
  have self : ∀ {a : BitVec 64} {n : Nat}, 0 < n → InRange a n a := fun h ↦ ProverAsm.Runtime.inRange_self h
  rcases h with ⟨i, hi, rfl⟩ | ⟨hT, rfl | rfl | ⟨i, hi, ho, rfl⟩ | ⟨i, h0, hi, rfl⟩⟩
  · exact ⟨_, self hpos, .inr (.inl ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩, self hpos⟩)⟩
  · exact ⟨_, self hpos, .inl (.inl (.inl ⟨hT, .inl (self hpos)⟩))⟩
  · exact ⟨_, self hpos, .inl (.inl (.inl ⟨hT, .inr (.inl (self hpos))⟩))⟩
  · exact ⟨_, ProverAsm.Runtime.inRange_add (show threadParker < threadBytes by decide), .inl (.inl (.inl ⟨hT, .inr (.inr ⟨i, hi, ho, self (by decide)⟩)⟩))⟩
  · exact ⟨_, self hpos, .inl (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl (self hpos)⟩⟩))⟩

/-- **The pool's places at the call.** -/
theorem pool_site {P : PoolPlace} {l : Nat → BitVec 64 × Nat} (hpre : Leave.StartPre c) (hO : CallOff c H) (K : ImageHere proveImage (c.S + segRunFrame) c.σ0 tb off c.m0)
    (e0 : c.σ0.tls 0 = tb) (hP : PoolHome c P c.σ0 l c.m0.dmem) (hU : ∀ q, PoolUse c P c.σ0 l c.m0.dmem q → H q)
    (hSd : P.Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame) :
    PoolSite c P c.σ0 l c.tb0 c.bl0 c.m0.dmem := by
  have so : Sofar c c.σ0 c.bl0 c.tb0 c.m0.dmem := Leave.Sofar.entry hpre
  have Ks := K.of_sub setup_sub_prove ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h,
    fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h⟩
  have tab : ∀ {q}, InRegions (imageRegions setupImage tb) q → ¬ TableMem c.tb0 q := table_image K (by decide +kernel) hO.tableLive
  -- a byte of the program's that is not shared is away from the pool
  have away : ∀ {q}, (c.m0.dmem.get? q).isSome → ¬ c.σ0.own q → GotApart q 1 → ¬ scratchRet c.m0 (c.S + segRunFrame) q → ¬ H q →
      Away c P c.σ0 l c.m0.dmem q := fun a1 a2 a3 a4 a5 ↦
    ⟨a1, a2, a3, a4, fun hx ↦ a5 (hU _ (.inr (.inl hx))), fun hx ↦ a5 (hU _ (.inl hx)), fun hx ↦ a5 (hU _ (.inr (.inr hx)))⟩
  have ho : ∀ {q}, InRegions (objRegions c) q → InRegions (objRegions c ++ c.bl0) q := fun ⟨r, hr, hq⟩ ↦ ⟨r, List.mem_append_left _ hr, hq⟩
  refine hP.site so (ctxStack_of hpre.rt hpre.align hSd) (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun b hb hn ↦ ?_
  · obtain ⟨r, hr, hin⟩ := id hq
    obtain ⟨b1, b2, b3, -⟩ := ExecOnce.RoPlaced.byte hpre.segRo.2.1 hq
    exact away b1 b3 ((hpre.segRo.2.1 r hr).2.2.1.at_byte hin) b2 fun hx ↦ hO.ro q hx hq
  · rcases hq with hq | hq
    · obtain ⟨w1, w2, -⟩ := hpre.wOk q (ho hq)
      have hm : (c.m0.dmem.get? q).isSome := by
        obtain ⟨r, hr, hin⟩ := hq
        simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact BarFix.mapped hpre.res hin
        · exact BarFix.mapped hpre.objsMapped.1 hin
        · exact BarFix.mapped hpre.objsMapped.2.1 hin
        · exact BarFix.mapped hpre.objsMapped.2.2 hin
      refine ⟨away hm w1 (fun s hs i hi hx ↦ hpre.wGot s hs i hi ?_) w2 fun hx ↦ hO.objs q hx (ho hq), fun _ ht ↦ ?_⟩
      · rw [BarFix.one hx]
        exact ho hq
      · obtain ⟨r, hr, hin⟩ := Ks.threadRo ht
        exact hO.image q ⟨r, e0 ▸ fixed_region hr, hin⟩ (ho hq)
    · obtain ⟨t1, t2, t3, t4⟩ := hO.tableAt q hq
      refine ⟨away t1 t2 t3 t4 fun hx ↦ hO.table q hx hq, fun _ ht ↦ ?_⟩
      obtain ⟨r, hr, hin⟩ := Ks.threadRo ht
      exact tab ⟨r, fixed_region hr, hin⟩ hq
  · obtain ⟨q, hin, hu⟩ := needs_use (hpre.pos b hb) hn
    exact hO.objs q (hU q hu) ⟨b, List.mem_append_right _ hb, hin⟩

/-- **The pool at `segments::run`'s call, from its caller's shared memory**, with the exact set `W` of the bytes that a dispatch writes of it. `h`: the pool
as the caller holds it; `K`: the image; `topo`: the threads that `TOPOLOGY` has; `hpre`: the call's precondition for each write set in `H`. -/
theorem pool_exact (h : ReadySharedAt tb cell off σs ms c.σ0 c.m0.dmem H) (hO : CallOff c H)
    (hpre : ∀ W : BitVec 64 → Prop, (∀ q, W q → H q) → Leave.StartPre (c.withW W)) (K : ImageHere proveImage (c.S + segRunFrame) c.σ0 tb off c.m0)
    (topo : TopologyAt c.threads c.m0.dmem) (hSd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame) :
    ∃ W : BitVec 64 → Prop, (∀ q, W q → H q) ∧ Leave.StartPre (c.withW W) ∧ PoolCall (c.withW W) cell off Sd ∧
      WordAt c.m0.dmem (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 0 := by
  have hT0 : 0 < c.threads := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := topo
    exact h1
  have p0 := hpre (fun _ ↦ False) fun _ h ↦ h.elim
  have Ks := K.of_sub setup_sub_prove ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h,
    fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h⟩
  have off' : ∀ W, CallOff (c.withW W) H := fun _ ↦ ⟨hO.stk, hO.objs, hO.table, hO.ro, hO.tableAt, hO.tableLive, hO.image⟩
  obtain ⟨hit, tlt, hs⟩ := pool_start Sd h p0.rt p0.df p0.align hO.stk Ks topo
  rcases hs with ⟨P, l, h0, h1, h2, h3, hP, hU⟩ | ⟨hT, line, cold, stk, hl⟩
  · have e0 : c.σ0.tls 0 = tb := (hP.ready.1.2.2.2.1 0 hT0).2.2.2.2.1.trans h0
    have hW : ∀ q, WarmWr c P c.σ0 l c.m0.dmem q → H q := fun q hq ↦ hU q (by
      rcases hq with hq | hq | ⟨hT, hq⟩ | hq
      · exact .inr (.inr hq)
      · exact .inl (.inl (.inl hq))
      · exact .inl (late_poolBytes hT hq)
      · exact .inr (.inl hq))
    refine ⟨_, hW, hpre _ hW, .inl ⟨P, l, ?_, h0.trans e0.symm, h1, h2, h3, fun _ ↦ Iff.rfl⟩, e0 ▸ hit⟩
    exact pool_site (c := c.withW _) (hpre _ hW) (off' _) K e0 { hP with } hU (h3 ▸ hSd)
  · obtain rfl : c.σ0.tls 0 = tb := (cold.scratch 0 Nat.one_pos).2.2.2.2.1
    refine ⟨_, hl, hpre _ hl, .inr ⟨line, ⟨cold, Ks.link, Ks.sub, topo, hT, tlt, p0.rt, fun q hq ↦ (stk.off q hq).2⟩, fun q hq ↦ ?_, fun _ ↦ Iff.rfl⟩, hit⟩
    rcases hq with hq | hq
    · exact ⟨hO.image q hq, table_image K (by decide +kernel) hO.tableLive hq⟩
    · have hq := hl q (.inr (.inr (.inr hq)))
      exact ⟨hO.objs q hq, hO.table q hq⟩

/-- With no pool, a dispatch writes no byte of `TOPOLOGY`: the link, and no live block holds one. -/
private theorem coldWr_topo {I : Image} {line : BitVec 64 × Nat} {σ : RtState} {d : DataMem} (C : ColdSite I c σ tb off line d)
    (hq : InRange (addrOf topologyLabel) topoBytes q) : ¬ ColdWr tb c.threads off line q := by
  have ht : InRange (addrOf topologyLabel) 24 q := Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide)
  have topo : Obj.static (topologyLabel, 24) ∈ setupObjs := by decide +kernel
  have o1 : Obj.static (poolLabel, 16) ∈ setupObjs := by decide +kernel
  have o2 : Obj.cell (inTaskDtpoffLabel, 1) ∈ setupObjs := by decide +kernel
  have o3 : Obj.cell (scratchDtpoffLabel, scratchCellBytes) ∈ setupObjs := by decide +kernel
  have o4 : ∀ o ∈ spawnObjs, o ∈ setupObjs ∧ o ≠ .static (topologyLabel, 24) := by decide +kernel
  have o5 : ∀ l ∈ startStatics, Obj.static l ∈ setupObjs ∧ Obj.static l ≠ .static (topologyLabel, 24) := by decide +kernel
  have off' : ∀ {o : Obj}, o ∈ setupObjs → o ≠ .static (topologyLabel, 24) → InRange (o.at tb).1 (o.at tb).2 q → False := fun ho hne hin ↦
    obj_disjoint C.link (setupObj_in C.sub ho) (setupObj_in C.sub topo) hne hin ht
  rintro (((h | ⟨-, r, hr, h⟩) | h) | ⟨l, hl, h⟩ | h | h)
  · exact off' o1 (by decide +kernel) h
  · rw [spawnStatics_eq] at hr
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
    exact off' (o4 o ho).1 (o4 o ho).2 h
  · exact off' o2 (by decide +kernel) h
  · exact off' (o5 l hl).1 (o5 l hl).2 h
  · rw [scratchCell_obj C.cold.loader.scratch] at h
    exact off' o3 (by decide +kernel) h
  · have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun e ↦ by
      have := Nat.zero_lt_of_lt h
      simp [lineBlock, e] at this
    exact ((C.cold.image _ (Obj.region (setupObj_in C.sub topo))).2 q ht).2 _ ((C.cold.scratch 0 Nat.one_pos).2.1 h0) h

/-- **What the environment reads** (`TOPOLOGY`) is none that a dispatch of the call may change. -/
theorem PoolCall.reads {W : BitVec 64 → Prop} (h : PoolCall (c.withW W) cell off Sd) (hpre : Leave.StartPre (c.withW W)) (m : MachineData)
    (hq : (c.withW W).E.reads m q) : ¬ EnvW (c.withW W) q := by
  obtain ⟨r1, r2⟩ := (c.withW W).E.reads_own _ _ _ q hpre.pool hq
  rintro (hw | hw | hw | ⟨b, hb, hin⟩)
  · rcases h with ⟨P, l, A, -, -, -, -, e⟩ | ⟨line, C, -, e⟩
    · have k := A.ctx.stat (.inl (.inl hq))
      rcases (e q).1 hw with hw | hw | ⟨hT, hw⟩ | ⟨r, hr, hin⟩
      · exact k.it hw
      · exact (k.pool hw.1).1 hw
      · exact (k.pool hT).2 hw
      · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
        refine k.off.2.2 i (List.mem_range.1 hi) ?_
        rcases List.mem_cons.1 hr with rfl | hr
        · exact .inl hin
        · rw [List.mem_singleton.1 hr] at hin
          exact .inr hin
    · exact coldWr_topo C hq ((e q).1 hw)
  · exact r1 hw
  · rw [Option.isNone_iff_eq_none] at hw
    rw [hw] at r2
    cases r2
  · exact (hpre.poolReads q hq).1 ⟨b, List.mem_append_right _ hb, hin⟩

/-- What a dispatch may change of the pool is what it writes of it. -/
theorem siteW_warm {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {σ : RtState} {d : DataMem} (h : SiteW (site c P σ l d) q) : WarmWr c P σ l d q := by
  rcases h with hq | ⟨hT, hq | hq⟩ | ⟨i, hi, hq⟩
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl ⟨hT, hq⟩))
  · exact .inr (.inr (.inr (Pool.FinishCall.inScratch_regions (sc := ⟨P.tbs, P.off, l⟩) hi hq)))

/-- **`PoolRest` at directive 0.** -/
theorem PoolCall.rest (h : PoolCall c cell off Sd) (hf : ScratchDtpoff off) (hit : WordAt c.m0.dmem (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 0)
    (hls : ExecOnce.LinksStatic c.m0.dmem c.ma) :
    PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem :=
  ⟨fun _ ↦ h.imp (fun ⟨P, l, h1, h2, h3, _, _, hw⟩ ↦ ⟨P, l, h1, h2, by rw [h3]; exact hf, fun q hq ↦ .inl ((hw q).2 (siteW_warm hq))⟩)
    fun ⟨line, h1, h2, hw⟩ ↦ ⟨_, off, line, h1, h2, fun q hq ↦ (hw q).2 hq⟩, fun _ ↦ hit, fun _ ↦ hls, h.elim (fun ⟨_, _, h1, _⟩ ↦ Nat.lt_trans h1.ctx.T59 (by decide)) fun ⟨_, h1, _⟩ ↦ h1.lt⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.pool_exact
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PoolCall.reads
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PoolCall.rest
