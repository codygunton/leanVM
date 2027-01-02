module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverAsm.Runtime.X64.BcmpDf
public import ProverX64V3Clmul.Execute.SegRun.Top.FinOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergeStages
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.OutDrop
public import ProverX64V3Clmul.Execute.SegRun.Top.Origin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf
public import ProverX64V3Clmul.Execute.SegRun.Top.Origin
public import ProverX64V3Clmul.Execute.SegRun.Top.SitePlace
import ProverAsm.Heavy

/-!
# From the joined segments to `finish`'s frame (x86-64)

`finish_frame`: from the end of the segments' dispatch (`AtRan`, 2131), when the model's merge succeeds, the machine reaches `finish` (`.LBB485_567`, 3625) with the
cut `AtFin`, the pool there, and all that `finish` asks (`finG`'s `FinPre`, `FixPre`, `CntPre`, `SrcPcs`, `RowSetForm`); or a run
ends the process at a failed allocation.

`MergeLib`: the contracts of the functions that the merge calls, with `S` bytes of stack.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine mergeAll)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverX64V3Clmul.Runtime (ReserveAlloc AllocAbort)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.Links (LinksRehashKept)
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpec argsFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (MemGrowHoleSpec MemLinkHoleSpec MemConflictHoleSpec MemSpreadHoleSpec InsMatch walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The functions that the merge calls**, each with `S` bytes of stack: the C library's, `Prediction::args`, the `Mem`'s four, the drops of an output and of an
error, the links' `reserve_rehash` and `Vec<u32>`'s `reserve`. -/
structure MergeLib [Host] (rt : Runtime) (S : Nat) : Prop where
  alloc : RustAllocSpec rt S
  free : FreeSpec rt S
  bcmp : BcmpSpec S
  memcpy : MemcpySpec rt S
  /-- `bcmp` with the direction flag: what the merge calls. `bcmp` does not give it. -/
  bcmpDf : BcmpSpecDf S
  args : ArgsSpec rt (S - argsFrame)
  grow : MemGrowHoleSpec rt S
  link : MemLinkHoleSpec rt S
  conflict : MemConflictHoleSpec rt S
  spread : MemSpreadHoleSpec rt S
  outDrop : ProverX64V3Clmul.DropGlue.RunVec2.RunVec2DropSpecH rt S
  errDrop : ProverX64V3Clmul.DropGlue.GlueSpecH ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.entryLabel 48 (fun _ _ ↦ True)
    ProverX64V3Clmul.DropGlue.execResultFree (fun _ _ ↦ []) rt S
  rehash : LinksRehashKept rt S
  reserve : ReserveAlloc coreReserveSym 4 4 rt S

end

public section

variable [Host] {c e : Ctx} {s t yp w s' : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own lv : List Region}
  {σ : RtState} {tb : Option GPowHdr} {d : DataMem} {st : MachineState} {gs : List SegOut} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {Sd : Nat}

theorem MergeLib.callees (L : MergeLib c.rt (c.S + walkFrame)) (hp : PlacedBut 3626 code c.k) (E : EntryFacts c) : Callees c where
  code := hp
  layout := E.layout
  alloc := L.alloc
  free := L.free
  bcmp := L.bcmpDf
  args := L.args
  grow := L.grow
  drop := outDropSpec L.outDrop _ _
  table0 := E.held.table
  kit := E.kit

theorem MergeLib.writes [ObPin] (L : MergeLib c.rt (c.S + walkFrame)) (hp : PlacedBut 3626 code c.k) (E : EntryFacts c) : MergeWrites c :=
  mergeWrites (L.callees hp E) ⟨L.grow, L.link, L.conflict, L.spread, E.held.table⟩ ⟨L.free, L.errDrop⟩ L.rehash L.reserve L.memcpy

/-- **The pool at a cut with another stack for `drain`**, which only has to fit (`hs`). -/
theorem AtSite.withSd (h : AtSite c P σ l tb lv d) (hs : Sd + drainFrame + 232 ≤ c.S + walkFrame) : AtSite c { P with Sd := Sd } σ l tb lv d :=
  ⟨h.toPoolSite.withPlace hs rfl, h.inTask, h.clear⟩

/-- **The pool's place at a later cut of the merge, as at the place `P0` before**: the cut has the pool at some place `P1`; then also at a place with the stack for `drain` of `P0`, its `WORKER_ID`, the threads' blocks and, where the environment
is one that `finish` takes, the offset of `SCRATCH`. The addresses of the pool and its workers are those of `P1`: no cut says that `POOL`'s word is kept. -/
theorem place_of_cut {P0 P1 : PoolPlace} {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {tb1 : Option GPowHdr} {lv1 : List Region} {d1 : DataMem} (S0 : AtSite c P0 σ l tb lv d)
    (F0 : ReadsOff c → PoolHeld c P0 σ l d) (S1 : AtSite c P1 σ1 l1 tb1 lv1 d1) (F1 : ReadsOff c → PoolHeld c P1 σ1 l1 d1) (ht : SameThreads σ σ1) :
    ∃ P, P.Sd = P0.Sd ∧ P.cell = P0.cell ∧ (∀ i < c.threads, P.tbs i = P0.tbs i) ∧ (ReadsOff c → P.off = P0.off ∧ PoolHeld c P σ1 l1 d1) ∧
      AtSite c P σ1 l1 tb1 lv1 d1 := by
  have tbs : ∀ i < c.threads, P1.tbs i = P0.tbs i := fun i hi ↦
    (S1.ready.1.2.2.2.1 i hi).2.2.2.2.1.symm.trans ((congrFun ht.1 i).trans (S0.ready.1.2.2.2.1 i hi).2.2.2.2.1)
  have h0 : 0 < c.threads := let ⟨_, _, _, _, _, _, h⟩ := S0.ready.1.1; h
  have cell : P1.cell = P0.cell := S1.ready.1.2.2.2.2.1.trans ((congrArg (· + _) (tbs 0 h0)).trans S0.ready.1.2.2.2.2.1.symm)
  have hs := S0.ctx.stack.sd
  by_cases hr : ReadsOff c
  · have e : BitVec.ofNat 64 P0.off = BitVec.ofNat 64 P1.off := (F0 hr).fit.trans (F1 hr).fit.symm
    exact ⟨{ P1 with Sd := P0.Sd, off := P0.off }, rfl, cell, tbs, fun _ ↦ ⟨rfl, (F1 hr).withPlace e⟩, ⟨S1.toPoolSite.withPlace hs e, S1.inTask, S1.clear⟩⟩
  · exact ⟨{ P1 with Sd := P0.Sd }, rfl, cell, tbs, fun h ↦ absurd h hr, S1.withSd hs⟩

/-- **From the joined segments (2131) to `finish` (3625)**, when the model's merge gives `w`, with the pool at the place `P0` at the join. `hz`: the stacks of `finish`'s callees fit there. At `finish` the pool is at a place `P` with the
stack, `WORKER_ID`, the threads' blocks and `SCRATCH`'s offset of `P0` (`place_of_cut`).
The last output's bytes, the counts and the runtime are those of `AtFin`'s memory; the outputs' array is the segments' run's (`hob`: the code reads its address
at the frame's word `536`). -/
theorem finish_frame_at {z : StackParts} {ob : BitVec 64} {P0 : PoolPlace} {l0 : Nat → BitVec 64 × Nat} (L : MergeLib c.rt (c.S + walkFrame)) (hp : PlacedBut 3626 code c.k) (E : EntryFacts c)
    (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : ProverAsm.Model.Segments.LinksBy s) (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat)
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w)
    (S0 : AtSite c P0 σ l0 tb (bl ++ own) st.data.dmem) (F0 : ReadsOff c → PoolHeld c P0 σ l0 st.data.dmem) (hz0 : z.Fit (c.S + walkFrame) P0.Sd) :
    Eventually (step1 Host.exe) (fun fin ↦ AllocAbort fin ∨
      ∃ bl' own' σ' tb' P l obl fx sb,
        let F := finG c P σ' l fin.data.dmem obl fx z
        (P.Sd = P0.Sd ∧ P.cell = P0.cell ∧ (∀ i < c.threads, P.tbs i = P0.tbs i) ∧ (ReadsOff c → P.off = P0.off)) ∧
        c.At 3625 fin ∧ AtFin c s t yp p n es' bl' own' σ' tb' fin ∧ AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧ (ReadsOff c → PoolHeld c P σ' l fin.data.dmem) ∧ z.Fit (c.S + walkFrame) P.Sd ∧
        F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧ WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧ InsMatch c.plan c.prog ∧ F.FinPre c.rt ∧
        F.OutsHeap obl ∧ PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧ F.RowSetForm fin.data.dmem) st := by
  let _ : ObPin := ⟨(· = ob), False⟩
  -- the model's merge does not fail
  have hok : ¬Failed c p n yp := by
    rintro (hx | ⟨s2, gs2, hx, hy⟩)
    · cases hr.det hx
    · cases hr.det hx
      cases hm.symm.trans hy
  refine (ran_atFin (L.callees hp E) (L.writes hp E) h hlk (fun ob' h' ↦ BitVec.eq_of_toNat_eq (h'.2.symm.trans hob.2)) ⟨P0, l0, S0, F0⟩ False.elim).mono fun fin h1 ↦ ?_
  rcases h1 with (h1 | ⟨_, _, _, _, hF⟩) | ⟨bl', own', σ', tb', -, hA, ⟨P1, l1, S1, F1⟩, hpin, -⟩
  · exact .inl (h1.abort fun h ↦ hok h.1)
  · exact absurd hF.failed hok
  obtain ⟨P, e1, e2, e3, e4, S⟩ := place_of_cut S0 F0 S1 F1 ⟨hA.base.sofar.threads.1.trans h.ran.base.sofar.threads.1.symm, hA.base.sofar.threads.2.trans h.ran.base.sofar.threads.2.symm⟩
  have hz0 : z.Fit (c.S + walkFrame) P.Sd := e1 ▸ hz0
  obtain ⟨obl, fx, sb, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hA.finIn E.held S hz0
  obtain ⟨s2, gs2, _, ob2, _, hx, -, hpos, -, -, -, -, -, h24, -, h16, -⟩ := hA.model
  cases hr.det hx
  have hL : wordOf fin.data.dmem (c.R + 16#64) 8 = gs.length := h16.2
  obtain rfl : ob2 = ob := hpin ob2 h24
  obtain ⟨it, hs⟩ := hA.slots
  refine .inr ⟨bl', own', σ', tb', P, l1, obl, fx, sb, ⟨e1, e2, e3, fun h ↦ (e4 h).1⟩, hA.base.at', hA, S, fun h ↦ (e4 h).2, hz0, ?_, hL, ?_, ?_, hA.ins, f1, f6, f8, f5, f2, f3, f4, f7⟩
  · show BitVec.ofNat 64 (wordOf fin.data.dmem (c.R + 24#64) 8) = ob2
    rw [h24.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · show 0 < wordOf fin.data.dmem (c.R + 16#64) 8
    rw [hL]
    exact hpos
  · exact hs.mask

/-- **From the joined segments (2131) to `finish` (3625)**, when the model's merge gives `w`. `hz`: the stacks of `finish`'s callees fit with the pool where the segments
ran. The last output's bytes, the counts and the runtime are those of `AtFin`'s memory; the outputs' array is the segments' run's (`hob`: the code reads its address
at the frame's word `536`). -/
theorem finish_frame {z : StackParts} {ob : BitVec 64} (L : MergeLib c.rt (c.S + walkFrame)) (hp : PlacedBut 3626 code c.k) (E : EntryFacts c)
    (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : ProverAsm.Model.Segments.LinksBy s) (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat)
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem) (hz : ∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + walkFrame) P.Sd) :
    Eventually (step1 Host.exe) (fun fin ↦ AllocAbort fin ∨
      ∃ bl' own' σ' tb' P l obl fx sb,
        let F := finG c P σ' l fin.data.dmem obl fx z
        c.At 3625 fin ∧ AtFin c s t yp p n es' bl' own' σ' tb' fin ∧ AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧ (ReadsOff c → PoolHeld c P σ' l fin.data.dmem) ∧ z.Fit (c.S + walkFrame) P.Sd ∧
        F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧ WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧ InsMatch c.plan c.prog ∧ F.FinPre c.rt ∧
        F.OutsHeap obl ∧ PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧ F.RowSetForm fin.data.dmem) st := by
  obtain ⟨P0, l0, S0, F0⟩ := id hsi
  exact (finish_frame_at L hp E h hlk hob hr hm S0 F0 (hz P0 l0 S0)).mono fun _ h ↦ h.imp_right fun ⟨bl', own', σ', tb', P, l, obl, fx, sb, _, h⟩ ↦ ⟨bl', own', σ', tb', P, l, obl, fx, sb, h⟩

/-- **`finish`'s frame from the call's precondition.** `e`: the call as it started; `hks`, `hpl`: the segment workers' shared reads are the call's, and the plan's header
does not wrap. -/
theorem finish_frame_of_pre {z : StackParts} {ob : BitVec 64} (L : MergeLib c.rt (c.S + walkFrame)) (hp : PlacedBut 3626 code c.k)
    (he : SegRunPre e.K e.E e.rt e.S e.σ0 e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.tb0 e.m0) (hks : ∀ q, e.KSreads q → e.K.reads q)
    (hpl : NoWrap e.pl 48) (hc : Origin e c) (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : ProverAsm.Model.Segments.LinksBy s)
    (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat)
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem) (hz : ∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + walkFrame) P.Sd) :
    Eventually (step1 Host.exe) (fun fin ↦ AllocAbort fin ∨
      ∃ bl' own' σ' tb' P l obl fx sb,
        let F := finG c P σ' l fin.data.dmem obl fx z
        c.At 3625 fin ∧ AtFin c s t yp p n es' bl' own' σ' tb' fin ∧ AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧ (ReadsOff c → PoolHeld c P σ' l fin.data.dmem) ∧ z.Fit (c.S + walkFrame) P.Sd ∧
        F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧ WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧ InsMatch c.plan c.prog ∧ F.FinPre c.rt ∧
        F.OutsHeap obl ∧ PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧ F.RowSetForm fin.data.dmem) st := by
  obtain ⟨_, _, S0⟩ := h.ran.site
  obtain ⟨_, _, _, -, hK, -⟩ := h.outs
  have hal : (addrOf Serial.lcpi0).toNat % 16 = 0 ∧ (addrOf Serial.lcpi1).toNat % 16 = 0 :=
    ⟨(hK.keep.env.1.runRo _ List.mem_cons_self).2.2, (hK.keep.env.1.runRo _ (.tail _ List.mem_cons_self)).2.2⟩
  have E := entryFacts he hks hpl S0.ctx.topoNw hc h.ran.base.sofar hal
  exact finish_frame L hp E h hlk hob hr hm hsi hz

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.finish_frame_of_pre
