module

public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.Run
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Segments.E2b
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.TraceAppendSite
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Launch.Done
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjsTail
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Calls
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Run
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadA
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopA
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB
public import ProverX64V3Clmul.Execute.SegRun.Top.PreKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `segments::run`'s tail (x86-64): what is off `TABLE` stays so

`StatOff.keep`: `StatOff` where memory agrees on the bytes it speaks of. `StatOff.along`: across a run of
the tail, or to one of its call leaves (`Frame`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.get_eq not_inRange_of_apart')
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunImageRegions)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (tab_obj ma_obj)
open ProverAsm.Commit.X64 (InRange.exists)
public section
variable [Host] {c : Ctx} {σ σ' : RtState} {lv ds : List Region} {tb : Option GPowHdr}
  {d d' : DataMem} {X : BitVec 64 → Prop} {p : BitVec 64}
omit [Host] in
/-- `StatOff` where memory agrees on the bytes it speaks of. -/
theorem StatOff.keep [Kraken.Labels] {c : Ctx} (h : StatOff c tb d)
    (h1 : ∀ q, InRegions segRunImageRegions q ∨ c.K.reads q ∨ InRange c.pl 8 q → d'.get? q = d.get? q)
    (h2 : ∀ q, c.E.reads (c.virt d) q → d'.get? q = d.get? q) : StatOff c tb d' where
  image := fun q hq ↦ ⟨(h.image q hq).1, (h1 q hq).trans (h.image q hq).2⟩
  writes := fun q hq hw ↦ h.writes q hq (c.E.writes_frame (c.virt d) (c.virt d') h2 q hw)
  noRead := fun q hq hr ↦ h.noRead q hq ((c.E.reads_frame (c.virt d) (c.virt d') h2 q).mp hr)
/-- A quiet byte across a frame of the tail's. -/
theorem Quiet.frame (h : Quiet c σ d ds p) (hx : ∀ q, X q → TailW c q)
    (hF : Frame c.rt σ σ' (fun p ↦ c.callStk p ∨ X p) (InRegions ds) (c.virt d) (c.virt d')) :
    d'.get? p = d.get? p :=
  Frame.get_eq hF h.1.1.1 (fun h' ↦ h'.elim
    (fun h' ↦ h.1.2 (scratchRet_of_scratch (c.call_scratch h'))) fun h' ↦ h.2.1 (hx p h')) h.2.2
    h.1.1.2
/-- What the pool's environment reads is quiet. -/
theorem Quiet.pool (hso : Sofar c σ lv tb d) (hd : ∀ x ∈ ds, x ∈ lv)
    (hq : c.E.reads (c.virt d) p) : Quiet c σ d ds p := by
  obtain ⟨h1, h2, h3⟩ := hso.reads p hq
  have hw : ¬ Wable c lv p := fun hw ↦ (hso.wOk p hw).2.2.1 hq
  exact ⟨⟨⟨h1, h3⟩, h2⟩, fun h ↦ hw (TailW.wable (me := { c.m0 with dmem := d }) hso h lv),
    fun ⟨b, hb, hin⟩ ↦ hw (.inr ⟨b, List.mem_append_right _ (hd b hb), hin⟩)⟩
/-- The plan's first word is quiet. -/
theorem Quiet.plan (hL : Layout c) (hso : Sofar c σ lv tb d) (hd : ∀ x ∈ ds, x ∈ lv)
    (hq : InRange c.pl 8 p) : Quiet c σ d ds p := by
  have h48 : InRange c.pl 48 p := Nat.lt_of_lt_of_le hq (by decide)
  have hr : InRegions [(c.pl, 48), (addrOf ProverAsm.Runtime.topologyLabel, 20)] p :=
    ⟨_, List.mem_cons_self, h48⟩
  obtain ⟨h1, h2, h3⟩ := hL.entry0 p hr
  have hstk : ¬ scratchRet c.m0 (c.S + segRunFrame) p := by
    obtain ⟨i, hi, rfl⟩ := InRange.exists hq
    exact hL.planHeadOff i hi
  have hpl : NoWrap c.pl 48 := hL.noWrap (c.pl, 48) (by simp [baseRegions])
  refine ⟨⟨⟨fun ho ↦ ?_, hso.kept p (fun h ↦ h.elim h1 h2) h3⟩, hstk⟩, fun h ↦ ?_, fun ⟨b, hb, hin⟩ ↦
    hso.lv_not_entry0 hL (hd b hb) hr hin⟩
  · rcases hso.own p ho with h | h | h
    · exact h1 h
    · exact isSome_isNone h3 h
    · exact h2 h
  · rcases TailW.cases hso h with h | h | h
    · exact hstk h
    · exact not_inRange_of_apart' (hL.objs_noWrap _ (ma_obj c)) hpl
        (hL.apart 3 2 (c.ma, 768) (c.pl, 48) (by decide) (by decide) rfl rfl) (tab_obj h) h48
    · exact not_inRange_of_apart' (hL.objs_noWrap (c.res, 104) List.mem_cons_self) hpl
        (hL.apart 1 2 (c.res, 104) (c.pl, 48) (by decide) (by decide) rfl rfl) h h48
/-- **`StatOff` along the tail.** -/
theorem StatOff.along (h : StatOff c tb d) (hpre : EntryPre c) (hL : Layout c)
    (hso : Sofar c σ lv tb d) (hd : ∀ x ∈ ds, x ∈ lv) (hx : ∀ q, X q → TailW c q)
    (hF : Frame c.rt σ σ' (fun p ↦ c.callStk p ∨ X p) (InRegions ds) (c.virt d) (c.virt d')) :
    StatOff c tb d' :=
  h.keep (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact (Quiet.static (me := { c.m0 with dmem := d }) hso hd
          (image_static0 hpre hq)).frame hx hF
      · exact (Quiet.static (me := { c.m0 with dmem := d }) hso hd (reads_static0 hpre hq)).frame hx hF
      · exact (Quiet.plan hL hso hd hq).frame hx hF)
    fun q hq ↦ (Quiet.pool hso hd hq).frame hx hF
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
