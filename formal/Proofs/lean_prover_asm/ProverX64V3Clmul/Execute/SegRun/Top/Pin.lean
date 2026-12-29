module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf
public import ProverX64V3Clmul.Execute.SegRun.Top.Origin
public import ProverX64V3Clmul.Execute.SegRun.Top.Site
import ProverAsm.Heavy

/-!
# The outputs' array's address held through the merge (x86-64)

`Ctx.pin` is what the merge's cuts hold the outputs' array's address to (`OutsPin`). No fact at the segments' run, at `finish` or of the pool reads it, so each moves
between a call and the same call with another `pin` (`Ctx.pinned`): `AtRan.pinned`, `AtFin.unpin`, `AtSite.unpin`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- The call `c`, the outputs' array's address held to `f`. -/
def Ctx.pinned [Kraken.Labels] (c : Ctx) (f : BitVec 64 → Prop) : Ctx := { c with pin := f }

end

public section

section

variable [Kraken.Labels] {c : Ctx} {f : BitVec 64 → Prop} {s t yp : WalkState GPow} {p : Prediction Arg} {n i L : Nat} {es' es : List ProverAsm.Model.Trace.Emit}
  {bl own lv : List Region} {σ : RtState} {tb : Option GPowHdr} {d : DataMem} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {it : BitVec 64}

theorem Sofar.pinned (h : Sofar c σ lv tb d) : Sofar (c.pinned f) σ lv tb d :=
  ⟨h.inv, h.apart, h.same, h.kept, h.threads, h.own, h.got, h.swap, h.handed, h.table, h.hole, h.pool, h.stackLive, h.rtPre,
    h.fresh, h.objsOff, h.objsLive, h.reads, h.wOk, h.tabReads, h.tabSrc, h.image, h.dispOff⟩

theorem Sofar.unpin (h : Sofar (c.pinned f) σ lv tb d) : Sofar c σ lv tb d :=
  ⟨h.inv, h.apart, h.same, h.kept, h.threads, h.own, h.got, h.swap, h.handed, h.table, h.hole, h.pool, h.stackLive, h.rtPre,
    h.fresh, h.objsOff, h.objsLive, h.reads, h.wOk, h.tabReads, h.tabSrc, h.image, h.dispOff⟩

theorem SetupStep.pinned {W : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} (h : SetupStep c W σ d σ1 d1) : SetupStep (c.pinned f) W σ d σ1 d1 :=
  ⟨h.kept, h.same, h.own, h.live, h.new, h.hole, h.rt⟩

theorem Origin.pinned {e : Ctx} (h : Origin e c) : Origin (e.pinned f) (c.pinned f) := by
  rcases h with rfl | ⟨σ, σ1, pn, lv, tb, W, d, d1, h1, h2, h3, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨σ, σ1, pn, lv, tb, W, d, d1, h1.pinned, h2.pinned, h3, rfl⟩

theorem Pass.pinned (h : Pass c s t p n yp) : Pass (c.pinned f) s t p n yp := ⟨h.walk, h.prep, h.cont⟩

theorem Pass.unpin (h : Pass (c.pinned f) s t p n yp) : Pass c s t p n yp := ⟨h.walk, h.prep, h.cont⟩

theorem PassE.pinned (h : PassE c p n yp es') : PassE (c.pinned f) p n yp es' :=
  ⟨⟨h.1.counts, h.1.cnts, h.1.marks, h.1.inv, h.1.streams, h.1.ins⟩, h.2⟩

theorem PassE.unpin (h : PassE (c.pinned f) p n yp es') : PassE c p n yp es' :=
  ⟨⟨h.1.counts, h.1.cnts, h.1.marks, h.1.inv, h.1.streams, h.1.ins⟩, h.2⟩

theorem HeadSlots.pinned (h : HeadSlots c it d) : HeadSlots (c.pinned f) it d :=
  ⟨h.ma, h.ra, h.la, h.res, h.pl, h.plan8, h.plan16, h.plan40, h.plan32, h.links, h.g, h.prog, h.counts, h.rows, h.inTask, h.zero, h.mask, h.anon⟩

theorem HeadSlots.unpin (h : HeadSlots (c.pinned f) it d) : HeadSlots c it d :=
  ⟨h.ma, h.ra, h.la, h.res, h.pl, h.plan8, h.plan16, h.plan40, h.plan32, h.links, h.g, h.prog, h.counts, h.rows, h.inTask, h.zero, h.mask, h.anon⟩

theorem PoolSite.pinned (h : PoolSite c P σ l tb lv d) : PoolSite (c.pinned f) P σ l tb lv d :=
  ⟨h.ctx, h.ready, h.image, h.objs, h.ro, h.blks, h.table⟩

theorem PoolSite.unpin (h : PoolSite (c.pinned f) P σ l tb lv d) : PoolSite c P σ l tb lv d :=
  ⟨h.ctx, h.ready, h.image, h.objs, h.ro, h.blks, h.table⟩

theorem AtSite.pinned (h : AtSite c P σ l tb lv d) : AtSite (c.pinned f) P σ l tb lv d :=
  ⟨h.toPoolSite.pinned, h.inTask, h.clear⟩

theorem AtSite.unpin (h : AtSite (c.pinned f) P σ l tb lv d) : AtSite c P σ l tb lv d :=
  ⟨h.toPoolSite.unpin, h.inTask, h.clear⟩

theorem OwnHeld.pinned {outs : Region → Prop} {h : Hdrs} {buf : List Region} (H : OwnHeld c yp own outs h buf d) : OwnHeld (c.pinned f) yp own outs h buf d :=
  ⟨H.table, H.pages, H.cursors, H.steps, H.args, H.bounds, H.flag, H.len, H.mem, H.nodup, H.off⟩

theorem OwnHeld.unpin {outs : Region → Prop} {h : Hdrs} {buf : List Region} (H : OwnHeld (c.pinned f) yp own outs h buf d) : OwnHeld c yp own outs h buf d :=
  ⟨H.table, H.pages, H.cursors, H.steps, H.args, H.bounds, H.flag, H.len, H.mem, H.nodup, H.off⟩

theorem OutsRan.unpin {ob : BitVec 64} {obl : Nat → List Region} (h : OutsRan (c.pinned f) yp p n own ob obl L d) : OutsRan c yp p n own ob obl L d where
  sub := h.sub
  fresh := h.fresh
  apart := h.apart
  kitOff := h.kitOff
  table := h.table
  cap := h.cap
  held := have ⟨x, buf, H, e⟩ := h.held; ⟨x, buf, H.unpin, e⟩
  counts := h.counts
  rows := h.rows

end

section

variable [Host] {c : Ctx} {f : BitVec 64 → Prop} {s t yp : WalkState GPow} {p : Prediction Arg} {n i : Nat} {es' es : List ProverAsm.Model.Trace.Emit}
  {bl own lv : List Region} {σ : RtState} {tb : Option GPowHdr} {d : DataMem} {st : MachineState}

theorem Base.pinned (h : Base c i σ lv tb st) : Base (c.pinned f) i σ lv tb st := ⟨h.at', h.df, h.saved, h.sofar.pinned⟩

theorem Base.unpin (h : Base (c.pinned f) i σ lv tb st) : Base c i σ lv tb st := ⟨h.at', h.df, h.saved, h.sofar.unpin⟩

theorem RunEnv.pinned (h : RunEnv c σ tb d) : RunEnv (c.pinned f) σ tb d := by
  cases h; constructor <;> assumption

theorem RunEnv.unpin (h : RunEnv (c.pinned f) σ tb d) : RunEnv c σ tb d := by
  cases h; constructor <;> assumption

theorem ArgsEnv.pinned (h : ArgsEnv c σ d) : ArgsEnv (c.pinned f) σ d := ⟨h.table, h.tableWords, h.consts, h.groupPool⟩

theorem ArgsEnv.unpin (h : ArgsEnv (c.pinned f) σ d) : ArgsEnv c σ d := ⟨h.table, h.tableWords, h.consts, h.groupPool⟩

theorem MergeKeep.pinned {ob : BitVec 64} (h : MergeKeep c yp p n ob bl own σ tb d) : MergeKeep (c.pinned f) yp p n ob bl own σ tb d :=
  ⟨⟨h.env.1.pinned, h.env.2.pinned⟩, h.fit, h.out, h.pred, h.bounds, h.segs, h.outVec, h.table, h.roTable, h.disj, h.objs⟩

theorem RanKeep.pinned {ob : BitVec 64} {pg : Nat → BitVec 64} {obl : Nat → List Region} (h : RanKeep c yp p n ob pg obl es bl own σ tb d) :
    RanKeep (c.pinned f) yp p n ob pg obl es bl own σ tb d :=
  ⟨h.keep.pinned, h.objs, h.rest, h.past, h.fresh, h.apart, h.kitOff, h.tableOff, have ⟨x, buf, H, e⟩ := h.held; ⟨x, buf, H.pinned, e⟩⟩

/-- **The segments' run returned**, the outputs' array's address held to `f`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Merge.AtRan.pinned (h : AtRan c s t yp p n es' bl own σ tb st) :
    AtRan (c.pinned f) s t yp p n es' bl own σ tb st := by
  obtain ⟨hR, hbx, ⟨ob, pg, obl, hS, hK, hC⟩, hcb⟩ := h
  obtain ⟨v, hv, e⟩ := hR.pass
  obtain ⟨P, l, S⟩ := hR.site
  obtain ⟨it, hs⟩ := hR.slots
  exact ⟨⟨hR.base.pinned, ⟨v, hv.pinned, e⟩, hR.passE.pinned, ⟨P, l, S.pinned⟩, ⟨it, hs.pinned⟩, hR.ran, hR.ownLive⟩, hbx, ⟨ob, pg, obl, hS, hK.pinned, hC⟩, hcb⟩

/-- The pool at a cut of the merge does not read `pin`. -/
theorem SiteIn.pinned (h : SiteIn c σ tb lv d) : SiteIn (c.pinned f) σ tb lv d :=
  have ⟨P, l, S, F⟩ := h
  ⟨P, l, S.pinned, F.fit, F.wr⟩

/-- **`AtFin` does not read `pin`.** -/
theorem AtFin.unpin (h : AtFin (c.pinned f) s t yp p n es' bl own σ tb st) : AtFin c s t yp p n es' bl own σ tb st := by
  obtain ⟨v, hv, e⟩ := h.pass
  obtain ⟨it, hs⟩ := h.slots
  obtain ⟨s', gs, w, ob, obl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.model
  exact ⟨h.base.unpin, ⟨v, hv.unpin, e⟩, h.passE.unpin, ⟨it, hs.unpin⟩, ⟨h.env.1.unpin, h.env.2.unpin⟩,
    ⟨s', gs, w, ob, obl, h1, h2, h3, h4, h5, h6, h7, h8.unpin, h9⟩, h.ownLive, h.disj, h.objs⟩

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.unpin
