module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergeStages
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.OutDrop
public import ProverX64V3Clmul.Execute.SegRun.Top.Origin
public import ProverX64V3Clmul.Execute.SegRun.Top.Pin
import ProverAsm.Heavy

/-!
# From the joined segments to `finish`'s frame (x86-64)

`finish_frame`: from the end of the segments' dispatch (`AtRan`, 2131), when the model's merge succeeds, the machine reaches `finish` (`.LBB485_567`, 3625) with the
cut `AtFin`, the pool there, and all that `finish` asks (`finG`'s `FinPre`, `FixPre`, `CntPre`, `SrcPcs`, `RowSetForm`); or a run
ends the process at a failed allocation.

`MergeLib`: the contracts of the functions that the merge calls, with `S` bytes of stack.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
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
  memcpy : MemcpySpec S
  df : DfKept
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

theorem MergeLib.callees (L : MergeLib c.rt (c.S + walkFrame)) (hp : NativeRustcX64.Placed code c.k) (E : EntryFacts c) : Callees c where
  code := hp
  layout := E.layout
  alloc := L.alloc
  free := L.free
  bcmp := L.bcmp
  df := L.df
  args := L.args
  grow := L.grow
  drop := outDropSpec L.outDrop _ _
  table0 := E.held.table
  kit := E.kit

theorem MergeLib.writes (L : MergeLib c.rt (c.S + walkFrame)) (hp : NativeRustcX64.Placed code c.k) (E : EntryFacts c) : MergeWrites c :=
  mergeWrites (L.callees hp E) ⟨L.grow, L.link, L.conflict, L.spread, E.held.table⟩ ⟨L.free, L.errDrop⟩ L.rehash L.reserve L.memcpy

/-- **The pool at a cut with another stack for `drain`**, which only has to fit (`hs`). -/
theorem AtSite.withSd (h : AtSite c P σ l tb lv d) (hs : Sd + drainFrame + 232 ≤ c.S + walkFrame) : AtSite c { P with Sd := Sd } σ l tb lv d := by
  have still : ∀ {q}, (site c P σ l d).Still q → (site c { P with Sd := Sd } σ l d).Still q := fun h ↦ ⟨h.m, h.off, h.stk, h.it, h.pool⟩
  have quiet : ∀ {q}, Quiet (site c P σ l d) q → Quiet (site c { P with Sd := Sd } σ l d) q := fun h ↦ ⟨still h.1, h.2⟩
  have k := h.ctx
  exact
    { ctx :=
        { stack := ⟨k.stack.frame, k.stack.align, hs, k.stack.low⟩
          rtp := k.rtp
          scr := k.scr
          ex := k.ex
          topo := k.topo
          cellW := k.cellW
          topoNw := k.topoNw
          poolNw := k.poolNw
          panicNw := k.panicNw
          tlt := k.tlt
          itM := k.itM
          itOff := k.itOff
          itStk := k.itStk
          stat := fun hq ↦ still (k.stat hq)
          ro := fun hT _ hq ↦ still (k.ro hT hq) }
      ready := h.ready
      image := h.image
      objs := fun q hq ↦ quiet (h.objs q hq)
      ro := fun q hq ↦ ⟨still (h.ro q hq).1, (h.ro q hq).2⟩
      blks := h.blks
      table := fun q hq ↦ quiet (h.table q hq)
      inTask := h.inTask
      clear := h.clear }

/-- **From the joined segments (2131) to `finish` (3625)**, when the model's merge gives `w`. `hz`: the stacks of `finish`'s callees fit with the pool where the segments
ran. The last output's bytes, the counts and the runtime are those of `AtFin`'s memory; the outputs' array is the segments' run's (`hob`: the code reads its address
at the frame's word `536`). -/
theorem finish_frame {z : StackParts} {ob : BitVec 64} (L : MergeLib c.rt (c.S + walkFrame)) (hp : NativeRustcX64.Placed code c.k) (E : EntryFacts c)
    (E' : EntryFacts (c.pinned (· = ob))) (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : ProverAsm.Model.Segments.LinksBy s) (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat)
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w)
    (hz : ∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + walkFrame) P.Sd) :
    Eventually (step1 Host.exe) (fun fin ↦ AllocAbort fin ∨
      ∃ bl' own' σ' tb' P l obl fx sb,
        let F := finG c P σ' l fin.data.dmem obl fx z
        c.At 3625 fin ∧ AtFin c s t yp p n es' bl' own' σ' tb' fin ∧ AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧ z.Fit (c.S + walkFrame) P.Sd ∧
        F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧ WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧ InsMatch c.plan c.prog ∧ F.FinPre c.rt ∧
        F.OutsHeap obl ∧ PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧ F.RowSetForm fin.data.dmem) st := by
  obtain ⟨P0, l0, S0⟩ := h.ran.site
  have hz0 := hz P0 l0 S0
  have L' : MergeLib (c.pinned (· = ob)).rt ((c.pinned (· = ob)).S + walkFrame) := L
  -- the model's merge does not fail
  have hok : ¬Failed c p n yp := by
    rintro (hx | ⟨s2, gs2, hx, hy⟩)
    · cases hr.det hx
    · cases hr.det hx
      cases hm.symm.trans hy
  refine (ran_atFin (L'.callees hp E') (L'.writes hp E') h.pinned hlk fun ob' h' ↦ BitVec.eq_of_toNat_eq (h'.2.symm.trans hob.2)).mono fun fin h1 ↦ ?_
  rcases h1 with (h1 | ⟨_, _, _, _, hF⟩) | ⟨bl', own', σ', tb', -, hA, ⟨P1, l1, S1⟩, hpin⟩
  · exact .inl (h1.abort hok)
  · exact absurd hF.failed hok
  replace hA := hA.unpin
  have S := S1.unpin.withSd (Sd := P0.Sd) S0.ctx.stack.sd
  obtain ⟨obl, fx, sb, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hA.finIn E.held S hz0
  obtain ⟨s2, gs2, _, ob2, _, hx, -, hpos, -, -, -, -, -, h24, -, h16, -⟩ := hA.model
  cases hr.det hx
  have hL : wordOf fin.data.dmem (c.R + 16#64) 8 = gs.length := h16.2
  obtain rfl : ob2 = ob := hpin ob2 h24
  obtain ⟨it, hs⟩ := hA.slots
  refine .inr ⟨bl', own', σ', tb', _, l1, obl, fx, sb, hA.base.at', hA, S, hz0, ?_, hL, ?_, ?_, hA.ins, f1, f6, f8, f5, f2, f3, f4, f7⟩
  · show BitVec.ofNat 64 (wordOf fin.data.dmem (c.R + 24#64) 8) = ob2
    rw [h24.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · show 0 < wordOf fin.data.dmem (c.R + 16#64) 8
    rw [hL]
    exact hpos
  · exact hs.mask

/-- **`finish`'s frame from the call's precondition.** `e`: the call as it started; `hks`, `hpl`: the segment workers' shared reads are the call's, and the plan's header
does not wrap. -/
theorem finish_frame_of_pre {z : StackParts} {ob : BitVec 64} (L : MergeLib c.rt (c.S + walkFrame)) (hp : NativeRustcX64.Placed code c.k)
    (he : SegRunPre e.K e.E e.rt e.S e.σ0 e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.tb0 e.m0) (hks : ∀ q, e.KSreads q → e.K.reads q)
    (hpl : NoWrap e.pl 48) (hc : Origin e c) (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : ProverAsm.Model.Segments.LinksBy s)
    (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat)
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w)
    (hz : ∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + walkFrame) P.Sd) :
    Eventually (step1 Host.exe) (fun fin ↦ AllocAbort fin ∨
      ∃ bl' own' σ' tb' P l obl fx sb,
        let F := finG c P σ' l fin.data.dmem obl fx z
        c.At 3625 fin ∧ AtFin c s t yp p n es' bl' own' σ' tb' fin ∧ AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧ z.Fit (c.S + walkFrame) P.Sd ∧
        F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧ WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧ InsMatch c.plan c.prog ∧ F.FinPre c.rt ∧
        F.OutsHeap obl ∧ PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧ F.RowSetForm fin.data.dmem) st := by
  obtain ⟨_, _, S0⟩ := h.ran.site
  obtain ⟨_, _, _, -, hK, -⟩ := h.outs
  have hal : (addrOf Serial.lcpi0).toNat % 16 = 0 ∧ (addrOf Serial.lcpi1).toNat % 16 = 0 :=
    ⟨(hK.keep.env.1.runRo _ List.mem_cons_self).2.2, (hK.keep.env.1.runRo _ (.tail _ List.mem_cons_self)).2.2⟩
  have E := entryFacts he hks hpl S0.ctx.topoNw hc h.ran.base.sofar hal
  have he' : SegRunPre e.K e.E e.rt e.S e.σ0 e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.tb0 e.m0 := he
  have hc' : Origin (e.pinned (· = ob)) (c.pinned (· = ob)) := hc.pinned
  exact finish_frame L hp E (entryFacts (e := e.pinned (· = ob)) he' hks hpl S0.ctx.topoNw hc' h.ran.base.sofar.pinned hal) h hlk hob hr hm hz

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.finish_frame_of_pre
