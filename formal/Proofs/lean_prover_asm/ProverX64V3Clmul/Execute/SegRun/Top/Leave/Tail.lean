module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowGPow
public import Elf.MemMono
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Cfg.NoNew
public import Elf.X64.Sym.Exec
public import Elf.X64.Sym.Run
public import Elf.X64.Sym.Slots
public import Elf.X64.Sym.Walk
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.FieldE.Batch
public import ProverAsm.FieldLanes.X4
public import ProverAsm.Heavy
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Hints.Equiv
public import ProverAsm.Model.Hints.Index
public import ProverAsm.Model.Segments.CountsSeen
public import ProverAsm.Model.Segments.DispatchRows
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.E2Links
public import ProverAsm.Model.Segments.E2b
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.FixupsOk
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.MemInv
public import ProverAsm.Model.Segments.Model
public import ProverAsm.Model.Segments.OverFrom
public import ProverAsm.Model.Segments.PassCounts
public import ProverAsm.Model.Segments.Preserve
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Segments.SerialKeep
public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.Hist
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Observe
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Segments.Simulate
public import ProverAsm.Model.Segments.UsedBound
public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Model.Trace.Trace
public import ProverAsm.Model.Witness.Tables.Entries
public import ProverAsm.Runtime.FinishSite
public import ProverAsm.Runtime.FixupsTable
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.Sites.FillEqTableSite
public import ProverAsm.Runtime.TraceAppendSite
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.ExecOnce.ImageTail
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Held
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Blocks
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Calls
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Fail
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Fp
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.FreesW
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Head
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Model
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Next
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Pool
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.PreOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Ret
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Run
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Stat
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Step
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopA
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB
public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Prep
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt
public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Moved
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Room
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Regions
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Extend.Ctx
public import ProverX64V3Clmul.Hints.Extend.Keep
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.FinishCall.CutTail
public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Runtime.DispKit.Pub
public import ProverX64V3Clmul.Runtime.Join
public import ProverX64V3Clmul.Runtime.Publish
public meta import ProverAsm.Heavy

/-!
# `segments::run`'s tail (x86-64), from 4693

`tail_run`: from `TailAt`, `continue 'loops` (`AgainAt` at 4753) with the merged state, or the epilogue
(`Ret`) with `Ok(false)` where the dispatch failed. Its callees are `free`, `memcpy` and `GPow`'s drop (`tail_of_contracts`: from
the runtime's contracts). The pool's state (`PoolAt`) stays.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Dispatch Loops RunSegs reach segmentCount execDriver segMachine)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt GPowDropSpec)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun (outBytes)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (body_of_ready)
open ProverAsm.Commit.X64 (InRange.exists)
public section
variable [Host] {c : Ctx} {s t yp w : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es es' es'' : List ProverAsm.Model.Trace.Emit} {bl own buf rest : List Region} {σ : RtState}
  {tb : Option GPowHdr} {st : MachineState} {hm : MemHdrs} {h : Hdrs}
/-- **From 4693 to BL's test**, whatever the outcome: `Q` from 4717, given what the rest of the tail
needs. -/
theorem tail_head (hp : Placed code c.k) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (hcpy : MemcpySpec c.rt (c.S + WalkMem.walkFrame))
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + WalkMem.walkFrame))
    (hT : TailAt c s t yp p n es' bl own buf σ tb st) (hA : h.At c yp.1.g st.data.dmem)
    (hown : ∀ b, b ∈ own ↔ b ∈ h.vecs ∨ b ∈ h.hg.blocks yp.1.g ∨ b ∈ buf)
    (hdj : Disjoint (bl ++ (h.vecs ++ (h.hg.blocks yp.1.g ++ buf))))
    (ho : HeldAt c σ tb st.data.dmem w es hm rest)
    (hbl : bl = hm.base w.1 ++ (hm.gh.blocks (GPow.new 0) ++ rest)) {Q : MachineState → Prop}
    (cont : ∀ st2 σ2,
      TSite c σ st.data (bl ++ own) tb (tailDs h (hm.gh.blocks (GPow.new 0)) ++ buf)
        (KeptB c (h.hg.blocks yp.1.g)) →
      st2.pc = Host.addrOf (c.k + 4717) →
      TRun c σ (X2 c) st.data ([(h.ob, outBytes * h.cap)] ++ hm.gh.blocks (GPow.new 0) ++
        h.hp.block 8) σ2 st2.data →
      (reg st2.data .rbx).setWidth 8 = (reg st.data .rbp).setWidth 8 →
      GPowAt st2.data.dmem (c.ma + 48#64) h.hg yp.1.g → Eventually (step1 Host.exe) Q st2) :
    Eventually (step1 Host.exe) Q st := by
  obtain ⟨it, hsl⟩ := hT.slots
  have hso := hT.base.sofar
  obtain ⟨hmem, hnd⟩ := blocks_split hso hbl hown hdj
  obtain ⟨S, hB⟩ := tail_site hp hL hfree hso hT.into.env hsl hmem hnd
  obtain ⟨np, hpg⟩ := hA.pages
  obtain ⟨-, -, -, -, -, -, hM, -⟩ := ho
  have hn0 : (hm.gh.blocks (GPow.new 0)).Nodup := by
    have h1 := (List.nodup_append.mp hnd).1
    simp only [tailDs, List.append_assoc] at h1
    exact (List.nodup_append.mp (List.nodup_append.mp h1).2.1).1
  refine head_run S hcpy hdrop rfl hT.base.at'.1 hT.base.at'.2 hT.base.df hA.cap.2
    hA.cap.1 hA.outs (gh := hm.gh) (t0 := GPow.new 0)
    (tl := [(h.bp, 8 * h.nb)] ++ h.hc.block 8 ++ h.hd.block 8 ++ h.ha.block 48 ++ buf)
    (by simp only [tailDs, List.append_assoc]) hA.table
    (fun b hb ↦ hB b (List.mem_append_right _ (List.mem_append_left _ hb))) hM.full.gpow Prep.new0_inv
    hn0
    hpg (fun _ ↦ Iff.rfl) fun st2 σ2 h1 h2 h3 h4 ↦ cont st2 σ2 S h1 h2 h3 h4
/-- The saved registers' words along the tail. -/
theorem saved_along (hL : Layout c) {lv ds : List Region} {σ' : RtState} {X : BitVec 64 → Prop}
    {me m : MachineData} (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    (D : TRun c σ X me ds σ' m) (h : Saved c me.dmem) : Saved c m.dmem :=
  ⟨fun i hi ↦ D.slot hL hso hd (o := 2392 + 8 * i) (n := 8)
      ((by decide : ∀ i < savedRegs.length, SlotOk (2392 + 8 * i) 8) i hi) (h.1 i hi),
    D.slot hL hso hd (o := 2440) (n := 8) (by decide) h.2⟩
/-- The loop's head's words along the tail. -/
theorem slots_along (hL : Layout c) {lv ds : List Region} {σ' : RtState} {X : BitVec 64 → Prop}
    {me m : MachineData} (hso : Sofar c σ lv tb me.dmem) (hd : ∀ x ∈ ds, x ∈ lv)
    (D : TRun c σ X me ds σ' m) {it : BitVec 64} (h : HeadSlots c it me.dmem) :
    HeadSlots c it m.dmem where
  ma := D.slot hL hso hd (o := 8) (by decide) h.ma
  ra := D.slot hL hso hd (o := 120) (by decide) h.ra
  la := D.slot hL hso hd (o := 272) (by decide) h.la
  res := D.slot hL hso hd (o := 320) (by decide) h.res
  pl := D.slot hL hso hd (o := 440) (by decide) h.pl
  plan8 := D.slot hL hso hd (o := 1016) (by decide) h.plan8
  plan16 := D.slot hL hso hd (o := 760) (by decide) h.plan16
  plan40 := D.slot hL hso hd (o := 752) (by decide) h.plan40
  plan32 := D.slot hL hso hd (o := 1008) (by decide) h.plan32
  links := D.slot hL hso hd (o := 976) (by decide) h.links
  g := D.slot hL hso hd (o := 656) (by decide) h.g
  prog := D.slot hL hso hd (o := 968) (by decide) h.prog
  counts := D.slot hL hso hd (o := 1000) (by decide) h.counts
  rows := D.slot hL hso hd (o := 992) (by decide) h.rows
  inTask := D.slot hL hso hd (o := 64) (by decide) h.inTask
  zero := D.slot hL hso hd (o := 744) (by decide) h.zero
  mask := D.slot hL hso hd (o := 984) (by decide) h.mask
  anon := D.slot hL hso hd (o := 432) (by decide) h.anon
/-- **`Sofar` at the tail's end**, for the blocks `lv'` left. -/
theorem sofar_end (hL : Layout c) {lv lv' ds : List Region} {σ' : RtState} {X : BitVec 64 → Prop}
    {me m : MachineData} (hso : Sofar c σ lv tb me.dmem) (henv : RunEnv c σ tb me.dmem)
    (hd : ∀ x ∈ ds, x ∈ lv) (D : TRun c σ X me ds σ' m) (hl : ∀ x, x ∈ lv' ↔ x ∈ lv ∧ x ∉ ds) :
    Sofar c σ' lv' tb m.dmem :=
  hso.freesW henv hd hl (fun p hp ↦ hp.elim (fun h ↦ .inl (c.call_scratch h))
    fun h ↦ (D.xw p h).wable hso []) D.frame D.live D.hole hL
/-- A failed dispatch, as the model has it. -/
theorem failed_dispatch (h : Failed c p n yp) :
    Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp none := by
  rcases h with h | ⟨s', gs, h, hm⟩
  · exact .failed h
  · have := Dispatch.ran h
    rw [hm] at this
    exact this
/-- **The tail**, from 4693. A pool's state at the tail (`PoolAt`) is there at `continue` and at the epilogue too. -/
theorem tail_run (hp : Placed code c.k) (hL : Layout c) (hpre : EntryPre c)
    (hfree : FreeSpec c.rt (c.S + WalkMem.walkFrame)) (hcpy : MemcpySpec c.rt (c.S + WalkMem.walkFrame))
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + WalkMem.walkFrame)) (hdc : DispatchCounts c)
    (hT : TailAt c s t yp p n es' bl own buf σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ w, Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp (some w) ∧
        ∃ i es' bl' buf σ' tb', AgainAt c i w es' bl' buf σ' tb' st' ∧
          (PoolAt c σ tb (bl ++ own) st.data.dmem → PoolAt c σ' tb' (bl' ++ buf) st'.data.dmem)) ∨
      Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp none ∧ ∃ σ' bl' eb tb', Ret c σ' bl' eb tb' st' ∧
        (PoolAt c σ tb (bl ++ own) st.data.dmem → PoolAt c σ' tb' (bl' ++ eb) st'.data.dmem)) st := by
  have hso := hT.base.sofar
  have henv := hT.into.env
  obtain ⟨it, hsl⟩ := hT.slots
  obtain ⟨v, hP, hy⟩ := hT.pass
  obtain ⟨h, hA, hown, hdj⟩ := hT.into.own
  simp only [List.not_mem_nil, or_false] at hown
  rw [List.append_nil] at hdj
  obtain ⟨nc, hcu⟩ := hA.cursors
  obtain ⟨nd, hst⟩ := hA.steps
  obtain ⟨na, har⟩ := hA.args
  rcases hT.out with ⟨hb0, hfl, w, es'', hobj⟩ | ⟨hb1, w, es'', hd, hobj, s', gs, rows, hr, hrw, rfl⟩
  · -- a failed dispatch
    obtain ⟨hm, rest, ho, hbl⟩ := held_at hobj
    obtain ⟨hmem, hnd⟩ := blocks_split hso hbl hown hdj
    refine tail_head hp hL hfree hcpy hdrop hT hA hown hdj ho hbl
      fun st2 σ2 S hpc2 D2 hb2 hg2 ↦ ?_
    obtain ⟨-, hB⟩ := tail_site hp hL hfree hso henv hsl hmem hnd
    refine fail_run S D2 hpc2 (hb2.trans hb0) (nb := 8 * h.nb) (by simp only [tailDs])
      hA.bounds hcu hst har hT.into.flag hg2
      (fun b hb ↦ hB b (List.mem_append_right _ (List.mem_append_left _ hb))) (fun _ ↦ Iff.rfl)
      fun st3 σ3 hpc3 D3 hf3 hg3 ↦ .done _ (.inr ?_)
    have hl3 : ∀ x, x ∈ (hm.base w.1 ++ (h.hg.blocks yp.1.g ++ rest)) ++ [] ↔
        x ∈ bl ++ own ∧ x ∉ tailDs h (hm.gh.blocks (GPow.new 0)) ++ buf := fun x ↦ by
      rw [List.append_nil]
      refine ⟨fun hx ↦ ⟨(hmem x).mpr (List.mem_append_right _ (List.mem_append_left _ hx)),
        (hB x hx).2⟩, fun ⟨hx, hn⟩ ↦ ?_⟩
      rcases List.mem_append.mp ((hmem x).mp hx) with h' | h'
      · exact absurd (List.mem_append_left _ h') hn
      · exact (List.mem_append.mp h').elim id fun h' ↦ absurd (List.mem_append_right _ h') hn
    have hs3 := sofar_end hL hso henv S.sub D3 hl3
    have hlB : ∀ x ∈ hm.base w.1 ++ rest, x ∈ hm.base w.1 ++ (h.hg.blocks yp.1.g ++ rest) :=
      fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun h' ↦
        List.mem_append_right _ (List.mem_append_right _ h')
    have hob := objs_end hpre hL hso henv S.sub D3 ho (fun x hx ↦ (hB x (hlB x hx)).1)
      (fun x hx ↦ (hB x (hlB x hx)).2) hg3 hT.into.go.inv
    have hn3 : ((hm.base w.1 ++ (h.hg.blocks yp.1.g ++ rest)) ++ []).Nodup := by
      rw [List.append_nil]
      exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
    refine ⟨failed_dispatch hfl, σ3, _, [], tb, ⟨⟨⟨⟨hpc3, D3.rsp⟩, D3.df, saved_along hL hso S.sub D3 hT.base.saved, hs3⟩,
      ⟨fun x hx ↦ (hs3.apart.2.2 x (hs3.live_of_lv hx)).2.1,
        pairwise_live hs3 (fun x hx ↦ hs3.live_of_lv hx) hn3⟩, .ok none, ?_, ?_⟩,
      D3.pool hL hso S.sub hs3 fun x hx ↦ ((hl3 x).mp hx).1⟩⟩
    · refine hP.cont _ (Loops.abort hP.walk (body_of_ready hP.prep (d := none) ?_))
      rw [← hy]
      exact failed_dispatch hfl
    · exact ⟨rfl, ⟨_, _, hob.1⟩, hf3.1, hf3.2⟩
  · -- a merged one
    obtain ⟨hm, rest, ho, hbl⟩ := held_at hobj
    obtain ⟨hmem, hnd⟩ := blocks_split hso hbl hown hdj
    refine tail_head hp hL hfree hcpy hdrop hT hA hown hdj ho hbl
      fun st2 σ2 S hpc2 D2 hb2 hg2 ↦ ?_
    obtain ⟨-, hB⟩ := tail_site hp hL hfree hso henv hsl hmem hnd
    refine next_run S D2 hpc2 (by rw [hb2, hb1]; decide) (nb := 8 * h.nb) (buf := buf)
      (by simp only [tailDs]) hA.bounds hcu hst har hg2 (fun _ ↦ Iff.rfl)
      fun st3 σ3 hpc3 D3 hg3 ↦ .done _ (.inl ⟨w, hd, 4753, es' ++ rows.map (·.emit),
        hm.base w.1 ++ (h.hg.blocks yp.1.g ++ rest), buf, σ3, tb, ?_⟩)
    have D3 : TRun c σ (X4 c) st.data (tailDs h (hm.gh.blocks (GPow.new 0))) σ3 st3.data := D3
    have hsub : ∀ x ∈ tailDs h (hm.gh.blocks (GPow.new 0)), x ∈ bl ++ own := fun x hx ↦
      S.sub x (List.mem_append_left _ hx)
    obtain ⟨-, n2, n3⟩ := List.nodup_append.mp hnd
    have hl3 : ∀ x, x ∈ (hm.base w.1 ++ (h.hg.blocks yp.1.g ++ rest)) ++ buf ↔
        x ∈ bl ++ own ∧ x ∉ tailDs h (hm.gh.blocks (GPow.new 0)) := fun x ↦
      ⟨fun hx ↦ ⟨(hmem x).mpr (List.mem_append_right _ hx), fun h' ↦ n3 x h' x hx rfl⟩,
        fun ⟨hx, hn⟩ ↦ (List.mem_append.mp ((hmem x).mp hx)).elim (fun h' ↦ absurd h' hn) id⟩
    have hs3 := sofar_end hL hso henv hsub D3 hl3
    have hlB : ∀ x ∈ hm.base w.1 ++ rest, x ∈ hm.base w.1 ++ (h.hg.blocks yp.1.g ++ rest) :=
      fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _) fun h' ↦
        List.mem_append_right _ (List.mem_append_right _ h')
    obtain ⟨o1, o2, o3, o4, o5⟩ := objs_end hpre hL hso henv hsub D3 ho
      (fun x hx ↦ (hB x (hlB x hx)).1)
      (fun x hx h' ↦ (hB x (hlB x hx)).2 (List.mem_append_left _ h')) hg3 hT.into.go.inv
    have hw : withG w yp.1.g = w := by
      unfold withG
      rw [← (dispatch_keep hd).1]
    rw [hw, List.append_assoc] at o1
    have hgo := hdc.go hP hy hT.into.go hr hd hrw
    rw [List.append_assoc] at hgo
    have hoff := hT.into.off.along hpre hL hso hsub D3.xw D3.frame
    have hdj3 : Disjoint ((hm.base w.1 ++ (h.hg.blocks yp.1.g ++ rest)) ++ buf) :=
      ⟨fun x hx ↦ (hs3.apart.2.2 x (hs3.live_of_lv hx)).2.1,
        pairwise_live hs3 (fun x hx ↦ hs3.live_of_lv hx) n2⟩
    have hra : WordAt st3.data.dmem (c.ra + 40#64) 8 c.plan.prog.size :=
      hT.into.len.of_agree fun i hi ↦ ((Quiet.runVec hL hso hsub (r := (c.ra, SegRun.runBytes))
        List.mem_cons_self (Hints.inRange_off (o := 40) (n := 288) (by omega))).eq D3).1
    refine ⟨
      { site := .inr rfl
        base := ⟨⟨hpc3, D3.rsp⟩, D3.df, saved_along hL hso hsub D3 hT.base.saved, hs3⟩
        pre := pre_of hpre hL hs3 hoff ⟨o1, hgo, o2, hra, dispatch_fp hP.prep hd, o3, o4, o5⟩
          (List.pairwise_append.mp hdj3.2).1
        off := hoff
        slots := ⟨it, slots_along hL hso hsub D3 hsl⟩
        cont := fun r hr' ↦ hP.cont r (Loops.cont hP.walk (body_of_ready hP.prep (d := some w)
          (by rw [← hy]; exact hd)) hr')
        contE := hT.passE.contE hd hr hrw
        flag := by
          obtain ⟨f, hf, hfb⟩ := hT.into.flag
          exact ⟨f, D3.slot hL hso hsub (o := 7) (by decide) hf, hfb.imp_right fun ⟨h0, b, hb, hq⟩ ↦
            ⟨h0, b, hb, D3.slot hL hso hsub (o := 48) (by decide) hq⟩⟩
        ptr := fun h ↦ absurd h (by decide)
        disj := hdj3 }, D3.pool hL hso hsub hs3 fun x hx ↦ ((hl3 x).mp hx).1⟩
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
