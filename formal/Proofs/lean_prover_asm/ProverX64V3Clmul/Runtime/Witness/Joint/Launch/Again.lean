import ProverX64V3Clmul.Execute.ExecOnce.CallPre
import ProverX64V3Clmul.Execute.ExecOnce.ImageTail
import ProverX64V3Clmul.Execute.ExecOnce.PoolEnv
import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
import ProverX64V3Clmul.Execute.SegRun.Top.Safe
import ProverX64V3Clmul.Execute.SegRun.Top.Site
import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PoolRest
import ProverAsm.Heavy

/-!
# A call of `segments::run` made again with another program

From a state at the entry of `segments::run`, the runtime gives out more blocks, and a caller writes another plan and other objects in them. This file says that the state is then again one at the entry.

- `again c ...`: the new call. It has the stack, the objects' places and the code of `c`; its plan is at another address, its objects' blocks are `nb`;
- `AgainOk`: what the new memory must hold: the plan in blocks `pb`, the objects in blocks `nb`, all given out since `c`;
- **`AgainOk.start`**: the precondition of `segments::run` holds for the new call.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (Plan PlanWF WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open LeanVM.Semantics (LeanIsaProgram)

section
variable [Host]

/-- **The call `c` made again** in the memory `d`, the runtime at `σ`: the plan at `pl`, the objects' blocks `nb`, the kit `K`; the dispatches write in `W`. -/
def again (c : SegRun.Top.Ctx) (W : BitVec 64 → Prop) (K : MemWalkKit) (pl : BitVec 64) (plan : Plan) (prog : LeanIsaProgram) (x : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit) (σ : RtState)
    (nb : List Region) (d : DataMem) : SegRun.Top.Ctx :=
  { c with
    K := K, KSreads := K.reads, E := topoEnv W, σ0 := σ, plan := plan, prog := prog, x0 := x, es0 := es, bl0 := nb,
    m0 := { c.m0 with regs := { c.m0.regs with rsi := ⟨pl⟩ }, dmem := d } }

/-- **What the new call's memory holds**: `xb` the blocks given out since `c`, `pb` those of the plan, `nb` those of the objects. -/
structure AgainOk (c : SegRun.Top.Ctx) (W : BitVec 64 → Prop) (K : MemWalkKit) (pl : BitVec 64) (plan : Plan) (prog : LeanIsaProgram) (x : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit) (σ : RtState)
    (xb pb nb : List Region) (d : DataMem) : Prop where
  so : Sofar c σ (xb ++ c.bl0) c.tb0 d
  topo : ∃ W0, c.E = topoEnv W0
  planAt : ∃ ph, K.Shared d pl plan prog ph ∧ WordAt d (c.ma + 728#64) 8 ph.program.toNat
  planWF : PlanWF plan
  ins : InsMatch plan prog
  noPrint : plan.NoPrint
  marks : ∀ pc l st, plan.lists pc = some l → l.mark = some st → ProverAsm.Model.Segments.mayBeLoop (ProverAsm.Model.Segments.streamLen x st) = true
  streams : plan.streams.size ≤ x.2.1.streams.size
  counts : CountsOk x.1 x.2.1
  cnts : x.1.cnt = ProverAsm.Model.Trace.esCnt es ∧ x.2.1.bytecodeCount = ProverAsm.Model.Trace.esBc es
  fp : x.2.1.fp < ProverAsm.Model.Execute.maxCells
  reads : ∀ q, K.reads q → InRegions pb q
  head : ∀ q, InRange pl 8 q → InRegions pb q
  planIn : ∀ b ∈ pb, b ∈ xb
  objsIn : ∀ b ∈ nb, b ∈ xb ∧ b ∉ pb
  apart : nb.Nodup
  objs : ObjsAt K d c.ma c.ra c.la x es nb
  len : WordAt d (c.ra + 40#64) 8 plan.prog.size
  links : LinksStatic d c.ma
  rows : ∀ rh, RowSetAt d (c.ra + 48#64) rh → SegRun.RhAligned rh
  /-- No block that was live at the call `c` has a byte of the image's read-only data. -/
  old : ∀ q, InRegions segRunImageRegions q → ∀ b ∈ c.σ0.live, ¬ InRange b.1 b.2 q
  /-- The dispatches write none of the image's read-only data. -/
  writes : ∀ q, InRegions segRunImageRegions q → ¬ W q

variable {c : SegRun.Top.Ctx} {W : BitVec 64 → Prop} {K : MemWalkKit} {pl : BitVec 64} {plan : Plan} {prog : LeanIsaProgram} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {σ : RtState}
  {xb pb nb : List Region} {d : DataMem} {q : BitVec 64}

/-- The image's read-only regions at the entry: each off the stack. -/
theorem image_area (h : Leave.StartPre c) : ∀ r ∈ segRunImageRegions, NoWrap r.1 r.2 ∧ Apart r.1 r.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := by
  have hstk : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := by
    obtain ⟨⟨h1, h2, -⟩, -⟩ := h.rt
    unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h1, ← Nat.add_assoc, Nat.sub_add_cancel h1]
    exact h2
  have placed : ∀ r ∈ segRunImageRegions, NoWrap r.1 r.2 → (∀ i < r.2, ¬ scratchRet c.m0 (c.S + segRunFrame) (r.1 + BitVec.ofNat 64 i)) →
      Apart r.1 r.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := fun r hr _ hs ↦
    Apart.symm' (ProverAsm.Runtime.apart_of_bytes (by omega) (image_pos r hr) hs)
  intro r hr
  have hr' := hr
  simp only [segRunImageRegions, List.mem_append] at hr'
  rcases hr' with (((h1 | h1) | h1) | h1) | (h1 | h1)
  · exact ⟨(h.ro r h1).2.1, (h.ro r h1).2.2.1⟩
  · obtain ⟨⟨k1, ⟨-, ⟨-, k2⟩, -⟩, k3⟩, -, k4, -⟩ := h.consts
    rcases List.mem_append.1 h1 with h1 | h1
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h1
      exact ⟨(k1 l hl).2.2.1, (k1 l hl).2.2.2.1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact ⟨k3.1, k3.2.1⟩
      · exact ⟨k4.1, k4.2.1⟩
      · exact ⟨k2.1, k2.2.1⟩
  · have := h.errConsts.1.2 r h1
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1
    obtain ⟨-, -, k1, k2⟩ := h.runRo.1 t ht
    exact ⟨k1, k2⟩
  · obtain ⟨-, k1, -, k2⟩ := h.segRo.2.1 r h1
    exact ⟨k1, placed r hr k1 fun i hi ↦ (k2 i hi).1⟩
  · obtain ⟨-, k1, -, k2⟩ := h.segPools.2 r h1
    exact ⟨k1, placed r hr k1 fun i hi ↦ (k2 i hi).1⟩

namespace AgainOk
variable (A : AgainOk c W K pl plan prog x es σ xb pb nb d)
include A

theorem live {b : Region} (hb : b ∈ xb) : b ∈ σ.live := A.so.live_of_lv (List.mem_append_left _ hb)

/-- A byte of a block given out since. -/
theorem block (hq : InRegions xb q) : ¬ σ.own q ∧ (d.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧ ¬ TableMem c.tb0 q ∧ OffGot q ∧ ¬ c.E.reads (c.virt d) q := by
  obtain ⟨b, hb, hq⟩ := hq
  have h1 := A.so.wOk q (.inr ⟨b, List.mem_append_right _ (List.mem_append_left _ hb), hq⟩)
  exact ⟨h1.1, h1.2.2.2.2, (A.so.live_safe (A.live hb) hq).2, h1.2.1, h1.2.2.2.1, h1.2.2.1⟩

theorem planByte (hq : InRegions pb q) : InRegions xb q := let ⟨b, hb, h⟩ := hq; ⟨b, A.planIn b hb, h⟩

/-- A byte of the objects or of a live block is one only. -/
theorem obj_live (hL : Layout c) (hq : InRegions (objRegions c) q) {b : Region} (hb : b ∈ σ.live) : ¬ InRange b.1 b.2 q := fun h ↦ by
  obtain ⟨r, hr, hq⟩ := hq
  exact ProverAsm.Runtime.not_inRange_both (A.so.objsLive r hr b hb) (hL.objs_noWrap r hr) (A.so.apart.2.2 b hb).2.1 hq h

theorem plan_written (hL : Layout c) (hq : InRegions pb q) : ¬ InRegions (objRegions c ++ nb) q := fun ⟨r, hr, h⟩ ↦ by
  obtain ⟨b, hb, hq⟩ := hq
  rcases List.mem_append.1 hr with hr | hr
  · exact A.obj_live hL ⟨r, hr, h⟩ (A.live (A.planIn b hb)) hq
  · exact (A.objsIn r hr).2 (ProverX64V3Clmul.Pool.FinishCall.live_eq A.so.apart (A.live (A.objsIn r hr).1) (A.live (A.planIn b hb)) h hq ▸ hb)

/-- What the new call writes. -/
theorem written (hL : Layout c) (hstk : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)) (hq : InRegions (objRegions c ++ nb) q) :
    ¬ σ.own q ∧ (d.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧ ¬ TableMem c.tb0 q ∧ OffGot q ∧ ¬ c.E.reads (c.virt d) q := by
  obtain ⟨r, hr, hq⟩ := hq
  rcases List.mem_append.1 hr with hr | hr
  · have h1 := A.so.wOk q (.inr ⟨r, List.mem_append_left _ hr, hq⟩)
    exact ⟨h1.1, h1.2.2.2.2, fun hs ↦ ProverAsm.Runtime.not_inRange_both (A.so.objsOff r hr) (hL.objs_noWrap r hr) hstk hq hs, h1.2.1, h1.2.2.2.1, h1.2.2.1⟩
  · exact A.block ⟨r, (A.objsIn r hr).1, hq⟩

/-- **The read-only data at the new call.** -/
theorem here (h : Leave.StartPre c) : RoHere σ (c.S + segRunFrame) nb c.tb0 (again c W K pl plan prog x es σ nb d).m0 := by
  have ro : ∀ {q}, InRegions segRunImageRegions q → Static0 c q ∧ ¬ TableMem c.tb0 q ∧ d.get? q = c.m0.dmem.get? q := fun hq ↦ A.so.image _ (.inl hq)
  have src : ∀ {q}, InRegions segRunImageRegions q → ¬ σ.own q := fun {q} hq ho ↦ by
    obtain ⟨⟨h1, h2, -, h3⟩, -⟩ := ro hq
    rcases A.so.own q ho with h | h | h
    · exact h1 h
    · rw [Option.isNone_iff_eq_none.1 h] at h2
      cases h2
    · exact h3 (let ⟨b, hb, hq⟩ := h; ⟨b, List.mem_append_right _ hb, hq⟩)
  -- a live block is one of the entry's, where the data is in none, or came from the runtime
  have liveOff : ∀ {q}, InRegions segRunImageRegions q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun {q} hq b hb hin ↦ by
    rcases A.so.swap.live b hb with h | h
    · exact A.old q hq b h hin
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
      obtain ⟨⟨h1, h2, -, h3⟩, -⟩ := ro hq
      rcases h i hi with h | h | h
      · exact h1 h
      · rw [Option.isNone_iff_eq_none.1 h] at h2
        cases h2
      · exact h3 (let ⟨b, hb, hq⟩ := h; ⟨b, List.mem_append_right _ hb, hq⟩)
  exact {
    mapped := fun r hr i hi ↦ by
      obtain ⟨⟨-, h2, -⟩, -, h3⟩ := ro (region_byte hr hi)
      show (d.get? _).isSome
      rw [h3]
      exact h2
    noWrap := fun r hr ↦ (image_area h r hr).1
    stack := fun r hr ↦ (image_area h r hr).2
    own := fun p hp ↦ src hp
    written := fun p hp hw ↦ by
      have hw : InRegions (objRegions c ++ nb) p := hw
      obtain ⟨r, hr, hq⟩ := hw
      rcases List.mem_append.1 hr with hr | hr
      · exact (ro hp).1.2.2.2 ⟨r, List.mem_append_left _ hr, hq⟩
      · exact liveOff hp r (A.live (A.objsIn r hr).1) hq
    table := fun p hp ↦ (ro hp).2.1
    live := fun p hp ↦ liveOff hp
    got := fun r hr ↦ (List.mem_append.1 hr).elim (fun hr ↦ (h.segRo.2.1 r hr).2.2.1) fun hr ↦ (h.segPools.2 r hr).2.2.1 }

/-- **The new call starts as `segments::run` asks.** -/
theorem start (h : Leave.StartPre c) (hL : Layout c) : Leave.StartPre (again c W K pl plan prog x es σ nb d) := by
  have hP := A.here h
  have hI : SegRunImage d := h.entry.image.of_agree fun q hq ↦ (A.so.image q (.inl hq)).2.2
  have hstk : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := by
    obtain ⟨⟨h1, h2, -⟩, -⟩ := h.rt
    unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h1, ← Nat.add_assoc, Nat.sub_add_cancel h1]
    exact h2
  have hT : DlogTableAt σ d c.tb0 := (A.so.table _ h.table.1).1
  have hM : LiveMapped σ d := A.so.apart.2.2
  obtain ⟨W0, hE⟩ := A.topo
  have hw : ∀ q, WalkW (again c W K pl plan prog x es σ nb d).m0 nb q → InRegions (objRegions c ++ nb) q := fun _ h ↦ h
  have topoR : ∀ q, InRange (addrOf topologyLabel) topoBytes q → c.E.reads (c.virt d) q := fun q hq ↦ by rw [hE]; exact hq
  have hK : ∀ q, K.reads q → InRegions pb q := A.reads
  have hKro : ∀ q, InRegions segRunImageRegions q → ¬ K.reads q := fun q hq hr ↦ by
    obtain ⟨b, hb, hin⟩ := A.reads q hr
    exact hP.live q hq b (A.live (A.planIn b hb)) hin
  have placed : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunRoRegions ++ SegWalk.segPoolRegions) → (∀ r ∈ rs, ∀ i < r.2, ¬ c.E.reads c.m0 (r.1 + BitVec.ofNat 64 i)) →
      RoPlaced (topoEnv W) c.S σ nb c.tb0 (again c W K pl plan prog x es σ nb d).m0 rs := fun {rs} hr hx r hm ↦ by
    have hg := hr r hm
    have hi : r ∈ segRunImageRegions := (List.mem_append.mp hg).elim mem_segRo mem_segPool
    refine ⟨hP.mapped r hi, hP.noWrap r hi, hP.got r hg, fun i hlt ↦ ?_⟩
    have hq := region_byte hi hlt
    refine ⟨fun hs ↦ ProverAsm.Runtime.not_inRange_both (hP.stack r hi) (hP.noWrap r hi) hstk (ProverAsm.Runtime.inRange_add hlt) hs, hP.own _ hq, hP.written _ hq, hP.table _ hq, A.writes _ hq, fun ht ↦ ?_,
      hP.live _ hq⟩
    have := hx r hm i hlt
    rw [hE] at this
    exact this ht
  have pos : ∀ b ∈ nb, 0 < b.2 := fun b hb ↦ (hM b (A.live (A.objsIn b hb).1)).2.2.2.2.1
  have hcr : ∀ {r : Region}, r ∈ segRunImageRegions → ∀ q, InRegions (objRegions c ++ nb) q → ¬ InRange r.1 r.2 q := fun hr q hq hin ↦ hP.written q ⟨_, hr, hin⟩ hq
  have objPos : ∀ r ∈ objRegions c, 0 < r.2 := fun r hr ↦ by
    simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl 
    · exact (by decide : 0 < SegRun.walkResBytes)
    · exact (by decide : 0 < memBytes)
    · exact (by decide : 0 < SegRun.runBytes)
    · exact (by decide : 0 < 24)
  have nbApart : ∀ a ∈ nb, ∀ b ∈ nb, a ≠ b → Apart a.1 a.2 b.1 b.2 := fun a ha b hb hne ↦
    Apart.symm' (ProverAsm.Runtime.apart_of_bytes (pos b hb) (pos a ha) fun i hi hx ↦
      hne (ProverX64V3Clmul.Pool.FinishCall.live_eq A.so.apart (A.live (A.objsIn a ha).1) (A.live (A.objsIn b hb).1) (ProverAsm.Runtime.inRange_add hi) hx))
  have emp : ∀ r ∈ objRegions c ++ nb, 0 < r.2 ∧ ∀ q, InRegions segRunImageRegions q → ¬ InRange r.1 r.2 q := fun r hr ↦
    ⟨(List.mem_append.1 hr).elim (objPos r) (pos r), fun q hq hin ↦ hP.written q hq ⟨r, hr, hin⟩⟩
  exact {
    rt := A.so.rtPre
    df := h.df
    align := h.align
    shared := A.planAt
    planWF := A.planWF
    ins := A.ins
    readsOk := fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4, -⟩ := A.block (A.planByte (hK q hq))
      exact ⟨h2, h1, h3, h4⟩
    readsGot := fun q hq ↦ (A.block (A.planByte (hK q hq))).2.2.2.2.1
    counts := A.counts
    cnts := A.cnts
    empty := by
      refine ⟨hP.emptyGroup hI A.links fun r hr ↦ ?_, fun ctrl h1 h2 ↦ ?_⟩
      · rcases List.mem_append.1 hr with hr | hr
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact .inr (emp (c.res, SegRun.walkResBytes) (by simp [objRegions]))
          · exact .inr (emp (c.ma, memBytes) (by simp [objRegions]))
          · exact .inr (emp (c.ra, SegRun.runBytes) (by simp [objRegions]))
          · exact .inr (emp (c.la, 24) (by simp [objRegions]))
          · exact .inl rfl
        · exact .inr (emp r (List.mem_append_right _ hr))
      · obtain rfl := A.links ctrl h1 h2
        exact hP.offTable hT hM fun r hr ↦ by
          rw [List.mem_singleton] at hr
          exact hr ▸ mem_segRo emptyGroup_mem
    emptyLive := hP.emptyGroup hI A.links fun r hr ↦ .inr ⟨(hM r hr).2.2.2.2.1, fun q hq ↦ hP.live q hq r hr⟩
    objs := A.objs
    live := fun b hb ↦ by
      have := hM b (A.live (A.objsIn b hb).1)
      exact ⟨A.live (A.objsIn b hb).1, this.1, this.2.1⟩
    disj := by
      have hd := List.pairwise_append.1 h.disj.2
      refine ⟨fun r hr ↦ (List.mem_append.1 hr).elim (fun hr ↦ h.disj.1 r (List.mem_append_left _ hr)) fun hr ↦ (hM r (A.live (A.objsIn r hr).1)).2.1,
        List.pairwise_append.2 ⟨hd.1, List.Pairwise.imp_of_mem (fun h1 h2 hne ↦ nbApart _ h1 _ h2 hne) A.apart, fun a ha b hb ↦ A.so.objsLive a ha b (A.live (A.objsIn b hb).1)⟩⟩
    res := fun i hi ↦ (A.so.wOk _ (.inr ⟨(c.res, SegRun.walkResBytes), List.mem_append_left _ (by simp [objRegions]), ProverAsm.Runtime.inRange_add hi⟩)).2.2.2.2
    jt := hI.jt
    wconsts := hI.wconsts
    roTable := hP.offTable hT hM fun _ hr ↦ mem_roData hr
    constsTable := hP.offTable hT hM fun _ hr ↦ mem_constRegs hr
    ro := hP.ro
    objsMapped := by
      have key : ∀ r ∈ objRegions c, Mapped d r.1 r.2 := fun r hr i hi ↦ (A.so.wOk _ (.inr ⟨r, List.mem_append_left _ hr, ProverAsm.Runtime.inRange_add hi⟩)).2.2.2.2
      exact ⟨key (c.ma, memBytes) (by simp [objRegions]), key (c.ra, SegRun.runBytes) (by simp [objRegions]), key (c.la, 24) (by simp [objRegions])⟩
    countsLen := A.len
    streamsLen := A.streams
    fpLt := A.fp
    pos := pos
    consts := hP.consts hI
    table := by
      refine ⟨hT, h.table.2.1, fun g hg b hb ↦ ?_⟩
      obtain ⟨-, -, -, -, -, -, -, hl, -⟩ := hg ▸ hT
      have hbl := (hl b hb).1
      exact Apart.symm' (ProverAsm.Runtime.apart_of_bytes (by omega) (hM b hbl).2.2.2.2.1 fun i hi ↦ (A.so.live_safe hbl (ProverAsm.Runtime.inRange_add hi)).2)
    wOk := fun q hq ↦ by
      obtain ⟨h1, -, h3, h4, -⟩ := A.written hL hstk (hw q hq)
      refine ⟨h1, h3, fun hr ↦ A.plan_written hL (hK q hr) (hw q hq), fun b hb hn hin ↦ ?_, h4, fun r hr ↦ hcr (mem_roData hr) q (hw q hq), fun l hl ↦ ?_, ?_, ?_, ?_, fun r hr ↦ hcr (mem_segPool hr) q (hw q hq)⟩
      · obtain ⟨r, hr, hrin⟩ := hw q hq
        rcases List.mem_append.1 hr with hr | hr
        · exact A.obj_live hL ⟨r, hr, hrin⟩ hb hin
        · exact hn (ProverX64V3Clmul.Pool.FinishCall.live_eq A.so.apart (A.live (A.objsIn r hr).1) hb hrin hin ▸ hr)
      · exact hcr (r := (addrOf l, 16)) (mem_constRegs (List.mem_append_left _ (List.mem_map_of_mem hl))) q (hw q hq)
      · exact hcr (r := (addrOf Field.Inv.frobLabel, 6144)) (mem_constRegs (by simp [constRegs])) q (hw q hq)
      · exact hcr (r := (addrOf vtableLabel + 32#64, 8)) (mem_constRegs (by simp [constRegs])) q (hw q hq)
      · exact hcr (r := (errnoSlot, 8)) (mem_constRegs (by simp [constRegs])) q (hw q hq)
    wGot := fun l hl i hi hq ↦ (A.written hL hstk (hw _ hq)).2.2.2.2.1 l hl i hi rfl
    errConsts := hP.errConsts hI hT hM hKro
    roReads := hKro
    noPrint := A.noPrint
    marks := A.marks
    pool := by
      have := A.so.pool
      rw [hE] at this
      exact this
    poolReads := fun q hq ↦ ⟨fun hx ↦ (A.written hL hstk (hw q hx)).2.2.2.2.2 (topoR q hq), (A.so.reads q (topoR q hq)).2.1⟩
    poolNeeds := fun _ _ ↦ id
    stackLive := A.so.stackLive
    planHead := fun q hq ↦ by
      obtain ⟨h1, h2, h3, -⟩ := A.block (A.planByte (A.head q hq))
      exact ⟨h1, fun ⟨b, hb, hx⟩ ↦ A.plan_written hL (A.head q hq) ⟨b, List.mem_append_right _ hb, hx⟩, h2, h3⟩
    runRo := hP.runRo hI A.writes
    segRo := ⟨hI.segRo, placed (fun _ hr ↦ List.mem_append_left _ hr) fun r hr i hi ↦ ((h.segRo.2.1 r hr).2.2.2 i hi).2.2.2.2.2.1, hI.groupPool⟩
    segPools := ⟨hI.segPools, placed (fun _ hr ↦ List.mem_append_right _ hr) fun r hr i hi ↦ ((h.segPools.2 r hr).2.2.2 i hi).2.2.2.2.2.1⟩
    rowsAligned := A.rows
    hole := h.hole.of_kept A.so.hole
    tabReads := fun q hq ↦ A.so.tabReads q (topoR q hq)
    planOff := fun q hq ↦ ⟨(A.block (A.planByte (A.head q hq))).2.2.2.1, fun hx ↦ A.plan_written hL (A.head q hq) (hw q hx)⟩ }

end AgainOk

end

#guard_axioms image_area
#guard_axioms AgainOk.start

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
