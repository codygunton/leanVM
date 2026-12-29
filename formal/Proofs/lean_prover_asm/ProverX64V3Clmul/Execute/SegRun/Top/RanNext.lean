module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinCalls
public import ProverX64V3Clmul.Execute.SegRun.Top.FinInput
public import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrame
public import ProverX64V3Clmul.Execute.SegRun.Top.Pin
public import ProverX64V3Clmul.Execute.SegRun.Top.RanEnds
public import ProverX64V3Clmul.Execute.SegRun.Top.SitePlace
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadBounds
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.LibOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Passes
import ProverAsm.Heavy

/-!
# A dispatch of `segments::run` from the workers' join to the outputs' last drop, or to the epilogue (x86-64)

`ran_next`: from the end of the segments' dispatch (`AtRan`, 2131), in a pass whose head state has the loop's bounds
(`LoopBy`), whatever the segments and the merge do: the merge and `finish`, to the outputs' last drop (`Dispatched`, 4690);
or the model's dispatch fails and the code is at the epilogue with `Ok(false)` (`AtRet`, 4843); or the process ends at an
allocation failure's entry. It is about any call `c` that has the serial part's facts (`Lib`): the entry's, or the call that
goes on after a setup of the pool.

- `FinishLib`: `finish`'s callees (`FinishCalls`) and the facts of the call that it takes;
- `EntryPre.pinned`: the entry's facts do not name the outputs' array.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre dispatchCounts_of_entry)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Lib LoopBy Dispatched)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **What `finish` takes of a call `c`**: its callees, at the call's runtime and stack, for the calling thread's block `tls`, `WORKER_ID` at `cell` and
`SCRATCH` at the offset `off`; and three facts of the call: its `SCRATCH` offset, its read-only bytes off the pool's statics, and what the environment
reads. -/
structure FinishLib [Host] (c : Ctx) (tls cell : BitVec 64) (off Sd : Nat) : Prop where
  calls : FinishCalls c.rt (c.S + walkFrame) Sd tls cell off
  tls : c.σ0.tls 0 = tls
  /-- The offset is the word that the link fixes. -/
  scr : ScratchDtpoff off
  /-- The read-only bytes are off the pool's statics. -/
  ro : RoOff c
  /-- No dispatch may change what the environment reads. -/
  reads : ∀ m q, c.E.reads m q → ¬ EnvW c q

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es : List ProverAsm.Model.Trace.Emit} {bl own lv : List Region} {σ : RtState} {tb : Option GPowHdr}
  {l : Nat → BitVec 64 × Nat} {P : PoolPlace} {d : DataMem} {st : MachineState}

/-- **The entry's facts do not name the outputs' array.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Leave.EntryPre.pinned {f : BitVec 64 → Prop} (h : EntryPre c) :
    EntryPre (c.pinned f) :=
  ⟨h.df, h.align, h.shared, h.planWF, h.ins, h.readsGot, h.image, h.imageStat, h.readsStat, h.disj, h.ro, h.consts, h.table,
    h.tabOff, h.errConsts, h.roReads, h.noPrint, h.planHead, h.runRo, h.segRo, h.segPools, h.hole⟩

/-- **The merge's and `finish`'s facts of the entry**, from the serial part's. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.Lib.facts (G : Lib c) {f : BitVec 64 → Prop} :
    EntryFacts (c.pinned f) :=
  ⟨⟨G.layout.noWrap, G.layout.mapped, G.layout.apart, G.layout.align, G.layout.lcpi, G.layout.runRo0, G.layout.entry0,
      G.layout.planHeadOff, G.layout.runOff, G.layout.hole⟩, G.kit, G.pre.pinned.held⟩

/-- The return cut does not name the outputs' array. -/
theorem AtRet.unpin {f : BitVec 64 → Prop} (h : AtRet (c.pinned f) st) : AtRet c st :=
  have ⟨σ, bl, eb, tb, hR, hP⟩ := h
  ⟨σ, bl, eb, tb, ⟨hR.base.unpin, hR.apart, hR.run⟩,
    match hP.pool with
    | .inl ⟨P, l, hS, e, F⟩ => .inl ⟨P, l, hS.unpin, e, ⟨F.fit, F.wr⟩⟩
    | .inr ⟨I, off, line, C, H⟩ =>
      .inr ⟨I, off, line, ⟨C.cold, C.link, C.sub, C.topo, C.two, C.lt, C.rt, C.stk⟩, H⟩, hP.inTask, hP.clear⟩

/-- **From the workers' join (2131) to the outputs' last drop (4690), or to the epilogue (4843)**, or to an allocation
failure's entry. `ob`: the outputs' array, at the frame's word that the merge reads. -/
theorem ran_next {tls cell ob : BitVec 64} {off Sd : Nat} (G : Lib c) (M : MergeLib c.rt (c.S + walkFrame))
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame)) (F : FinishLib c tls cell off Sd)
    (h : AtRan c s t yp p n es bl own σ tb st)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem) (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat) (hby : LoopBy s) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ t yp p n, Dispatched c s t yp p n st') ∨ AtRet c st' ∨ AtAllocFailure st') st := by
  have hT : ∀ {σ tb lv d}, SiteIn c σ tb lv d → 0 < c.threads := fun ⟨_, _, hS, _⟩ ↦ by
    obtain ⟨_, _, -, -, -, -, h1⟩ := hS.ready.1.1
    exact h1
  have hp := G.placed
  refine (ran_ends (c := c.pinned (· = ob)) M hp G.facts G.pre.pinned hdrop (dispatchCounts_of_entry G.pre.pinned) h.pinned
    hby.sizes.links (fun ob' h' ↦ BitVec.eq_of_toNat_eq (h'.2.symm.trans hob.2)) hsi.pinned).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨bl', own', σ1, tb1, -, hA, ⟨P, l, S, hh⟩, -⟩ | ⟨-, h1⟩ | h1
  · replace hA := hA.unpin
    have hh1 : PoolHeld c P σ1 l st1.data.dmem := ⟨hh.fit, hh.wr⟩
    have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off := F.scr.trans hh.fit.symm
    replace S : AtSite c { P with Sd := Sd, off := off } σ1 l tb1 (bl' ++ own') st1.data.dmem :=
      ⟨S.unpin.toPoolSite.withPlace F.calls.fit ho, S.inTask, S.clear⟩
    replace hh1 := hh1.withPlace (Sd := Sd) ho
    refine (hA.finish_calls G.pre G.layout S hh1 (hA.finInput S hh1 F.ro G.kit (F.reads _)) hp F.calls rfl rfl F.tls).mono fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨es2, bl2, own2, σ2, tb2, D, hS⟩
    · exact .inr (.inr h2)
    obtain ⟨_, _, hD, -⟩ := D.model
    exact .inl ⟨t, yp, p, n, es2, bl2, own2, σ2, tb2, D, hS.poolAt hD.base.sofar (hT hS)⟩
  · exact .done _ (.inr (.inl h1.unpin))
  · exact .done _ (.inr (.inr h1.atAlloc))

end

#guard_axioms ran_next

end ProverX64V3Clmul.Execute.SegRun.Top
