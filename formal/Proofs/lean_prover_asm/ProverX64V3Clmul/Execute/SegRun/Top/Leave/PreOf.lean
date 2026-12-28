module

public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.Run
public import ProverAsm.Model.Execute.Interp
public import ProverAsm.Model.Execute.Link
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Trace.Equiv
public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Runtime.TraceAppendSite
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.ErrConsts
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.ImageTail
public import ProverX64V3Clmul.Execute.ExecOnce.Image
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep
public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjsTail
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.PreKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Top.Step
public import ProverX64V3Clmul.Execute.SegRun.Worker.Pools
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Field.Inv.Contract
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `segments::run` (x86-64): its precondition at `continue`, from the entry's

`pre_of`: at a cut with `Sofar`, the objects at `w` in the blocks `bl` (`Going`) and the call's facts
off `TABLE` (`StatOff`), `segments::run`'s precondition for the next pass. As `Serial.SegRunPre.back`,
but from the entry rather than from the cut before a call: between the two a dispatch ran, whose
writes are the pool's too, so what is read-only is what still has the entry's value
(`StatOff.image`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr TableMem tableNew DlogTableAt OffTable ConstArea inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Commit.X64 (InRange.exists)
@[expose] public section
/-- **The objects and the model's facts at a loop's state** `w` with the steps `es`, the runtime at
`σ`, memory `d`, `TABLE` at `tb`: the objects' `ObjsAt` in `bl`; the model's `GoOk`; the plan's program
pointer in the `Mem`; as many bytecode counts as the program's ops; `fp` below `MAX_CELLS`; the links' static
empty group, apart from the call's stack, every live block, the objects and `TABLE`. -/
structure Going [Host] (c : Ctx) (w : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit)
    (bl : List Region) (σ : RtState) (tb : Option GPowHdr) (d : DataMem) : Prop where
  objs : WalkMem.ObjsAt c.K d c.ma c.ra c.la w es bl
  go : GoOk c w es
  prog : ∃ ph, c.K.Shared d c.pl c.plan c.prog ph ∧ WordAt d (c.ma + 728#64) 8 ph.program.toNat
  len : WordAt d (c.ra + 40#64) 8 c.plan.prog.size
  fp : w.2.1.fp < ProverAsm.Model.Execute.maxCells
  group : EmptyGroupOk σ d c.ma
    (((rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame), c.S + segRunFrame + 8) :: σ.live) ++
      objRegions c)
  groupTable : ∀ ctrl : BitVec 64, WordAt d (c.ma + 696#64) 8 ctrl.toNat →
    WordAt d (c.ma + 704#64) 8 0 → OffTable tb [(ctrl, 16)]
  aligned : ∀ rh, RowSetAt d (c.ra + 48#64) rh → RhAligned rh
end
public section
variable [Host] {c : Ctx} {σ : RtState} {bl ex lv : List Region} {tb : Option GPowHdr} {d : DataMem}
  {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {p : BitVec 64}
/-- **A byte of a live block is none the entry kept static**, unless the block was live then and none
of the objects'. -/
theorem Sofar.static_live (h : Sofar c σ lv tb d) (hs : Static c p)
    {b : Region} (hb : b ∈ σ.live) (hin : InRange b.1 b.2 p) : b ∈ c.σ0.live ∧ b ∉ c.bl0 :=
  h.swap.old hb hin hs.1.1 hs.1.2 fun ⟨r, hr, hq⟩ ↦ hs.2.2.1 ⟨r, List.mem_append_right _ hr, hq⟩
/-- **`segments::run`'s precondition for the next pass.** -/
theorem pre_of (hpre : EntryPre c) (hL : Layout c) (h : Sofar c σ (bl ++ ex) tb d)
    (off : StatOff c tb d) (g : Going c w es bl σ tb d) (hdj : bl.Pairwise fun a b ↦
      Apart a.1 a.2 b.1 b.2) :
    SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads w es bl tb (c.virt d) := by
  have hk := h.kept
  have ht := (h.table _ hpre.table.1).1
  have hlv : ∀ b ∈ bl, b ∈ σ.live := fun b hb ↦ h.live_of_lv (List.mem_append_left _ hb)
  have hI : SegRunImage d := (SegRunPre.image (d := c.m0.dmem) hpre.toSegRunPre).of_agree fun q hq ↦
    (off.image q (.inl hq)).2
  -- the image: static at the entry, so none of the runtime's now
  have img : ∀ {q}, InRegions segRunImageRegions q → Static c q := image_static0 hpre
  have iown : ∀ {q}, InRegions segRunImageRegions q → ¬ σ.own q := fun hq ↦
    (Sofar.static h (img hq)).1.1
  have itab : ∀ {q}, InRegions segRunImageRegions q → ¬ TableMem tb q := fun hq ↦
    (off.image _ (.inl hq)).1
  have iRo : ∀ {r}, r ∈ roData → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr)))
  have iCo : ∀ {r}, r ∈ constRegs → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hr)))
  have iEr : ∀ {r}, r ∈ errConstRegions → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have iRu : ∀ {r}, r ∈ ProverAsm.Statement.tableRegions runRoData → r ∈ segRunImageRegions :=
    fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have iPo : ∀ {r}, r ∈ SegWalk.segPoolRegions → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_right _ (List.mem_append_right _ hr)
  have area : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ segRunImageRegions →
      ConstArea c.σ0 c.m0 (c.S + segRunFrame) a n →
      ConstArea σ (c.virt d) (c.S + segRunFrame) a n := fun hr hA ↦
    ⟨hA.1, hA.2.1, fun i hi ↦ iown ⟨_, hr, inRange_off0 hi⟩⟩
  have offT : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunImageRegions) → (∀ r ∈ rs, 0 < r.2) →
      OffTable tb rs := fun hrs hpos r hr ↦
    ⟨apart_of_inRange (hpos r hr) (by decide) fun q h1 h2 ↦ itab ⟨r, hrs r hr, h1⟩ (.inl h2),
      fun g e b hb ↦ apart_of_inRange (hpos r hr)
        (h.apart.2.2 b (table_live ht e hb)).2.2.2.2.1 fun q h1 h2 ↦
          itab ⟨r, hrs r hr, h1⟩ (.inr ⟨g, e, b, hb, h2⟩)⟩
  have hW : ∀ {q}, WalkMem.WalkW (c.virt d) bl q → InRegions (objRegions c ++ (bl ++ ex)) q :=
    fun ⟨r, hr, hin⟩ ↦ ⟨r, by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ (List.mem_append_left _ hr), hin⟩
  have stW : ∀ {q}, Static c q → ¬ WalkMem.WalkW (c.virt d) bl q := fun hs hw ↦
    (Sofar.static h hs).2.2 (hW hw)
  have placed : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunRoRegions ++ SegWalk.segPoolRegions) →
      RoPlaced c.E c.S c.σ0 c.bl0 c.tb0 c.m0 rs → RoPlaced c.E c.S σ bl tb (c.virt d) rs :=
    fun hrs hR r hr ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hR r hr
      have hs := hrs r hr
      have hi' : r ∈ segRunImageRegions := List.mem_append_right _ hs
      refine ⟨fun i hi ↦ (Sofar.static h (img ⟨r, hi', inRange_off0 hi⟩)).1.2, h2, h3, fun i hi ↦ ?_⟩
      have hq : InRegions segRunImageRegions (r.1 + BitVec.ofNat 64 i) := ⟨r, hi', inRange_off0 hi⟩
      have hstat : InRegions statRegions (r.1 + BitVec.ofNat 64 i) :=
        ⟨r, List.mem_append_right _ hs, inRange_off0 hi⟩
      obtain ⟨-, -, -, -, -, -, k7⟩ := h4 i hi
      refine ⟨(img hq).2.1, iown hq, stW (img hq), itab hq, off.writes _ hstat,
        off.noRead _ ⟨r, hs, inRange_off0 hi⟩, fun b hb hin ↦ ?_⟩
      exact k7 b (Sofar.static_live h (img hq) hb hin).1 hin
  -- the objects are data memory: the call writes them
  have objM : ∀ {r : Region}, r ∈ objRegions c → ∀ {i : Nat}, i < r.2 →
      (d.get? (r.1 + BitVec.ofNat 64 i)).isSome := fun {_} hr {_} hi ↦
    (h.wOk _ (.inr ⟨_, List.mem_append_left _ hr, inRange_off0 hi⟩)).2.2.2.2
  have hobjs := hpre.disj
  exact {
    rt := h.rtPre
    df := hpre.df
    align := hpre.align
    shared := g.prog
    planWF := hpre.planWF
    ins := hpre.ins
    readsOk := fun q hq ↦
      have ⟨h1, h2, _⟩ := Sofar.static h (reads_static0 hpre hq)
      ⟨h1.2, h1.1, h2, (off.image q (.inr (.inl hq))).1⟩
    readsGot := hpre.readsGot
    counts := g.go.counts
    cnts := g.go.cnts
    empty := by
      refine ⟨fun ctrl h1 h2 ↦ ?_, g.groupTable⟩
      obtain ⟨a1, a2, a3, a4, a5⟩ := g.group ctrl h1 h2
      refine ⟨a1, a2, a3, a4, fun r hr ↦ ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact a5 _ (List.mem_append_right _ (by simp [objRegions, Ctx.res, Ctx.virt]))
        · exact a5 _ (List.mem_append_right _ (by simp [objRegions, Ctx.ma, Ctx.virt]))
        · exact a5 _ (List.mem_append_right _ (by simp [objRegions, Ctx.ra, Ctx.virt]))
        · exact a5 _ (List.mem_append_right _ (by simp [objRegions, Ctx.la, Ctx.virt]))
        · exact a5 _ (List.mem_append_left _ List.mem_cons_self)
      · exact a5 r (List.mem_append_left _ (List.mem_cons_of_mem _ (hlv r hr)))
    emptyLive := fun ctrl h1 h2 ↦ by
      obtain ⟨a1, a2, a3, a4, a5⟩ := g.group ctrl h1 h2
      exact ⟨a1, a2, a3, a4, fun r hr ↦ a5 r (List.mem_append_left _ (List.mem_cons_of_mem _ hr))⟩
    objs := g.objs
    live := fun b hb ↦
      ⟨hlv b hb, (h.apart.2.2 b (hlv b hb)).1, (h.apart.2.2 b (hlv b hb)).2.1⟩
    disj := by
      refine ⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨(List.pairwise_append.mp hobjs.2).1,
        hdj, fun a ha b hb ↦ h.objsLive a ha b (hlv b hb)⟩⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact hobjs.1 r (List.mem_append_left _ hr)
      · exact (h.apart.2.2 r (hlv r hr)).2.1
    res := fun i hi ↦ objM List.mem_cons_self hi
    jt := hI.jt
    wconsts := hI.wconsts
    roTable := offT (fun _ ↦ iRo) roData_pos
    constsTable := offT (fun _ ↦ iCo) constRegs_pos
    ro := fun r hr ↦
      have ⟨h1, h2, h3, _⟩ := hpre.ro r hr
      ⟨fun i hi ↦ (Sofar.static h (img ⟨r, iRo hr, inRange_off0 hi⟩)).1.2, h2, h3, fun i hi ↦ iown ⟨r, iRo hr, inRange_off0 hi⟩⟩
    objsMapped := ⟨fun i hi ↦ objM (List.mem_cons_of_mem _ List.mem_cons_self) hi,
      fun i hi ↦ objM (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hi,
      fun i hi ↦ objM (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))) hi⟩
    countsLen := g.len
    streamsLen := g.go.streams
    fpLt := g.fp
    pos := fun b hb ↦ (h.apart.2.2 b (hlv b hb)).2.2.2.2.1
    consts := ⟨⟨fun l hl ↦ ⟨(hI.lookups l hl).1, (hI.lookups l hl).2, area
          (iCo (List.mem_append_left _ (List.mem_map_of_mem hl))) (hpre.consts.1.1 l hl).2.2⟩,
        ⟨hI.frob, ⟨fun _ hi ↦ (Sofar.static h (img (errnoSlot_mem hi))).1.2,
          area (iCo (List.mem_append_right _ (.tail _ (.tail _ (.head _))))) hpre.consts.1.2.1.2.1.2⟩, hpre.consts.1.2.1.2.2⟩,
        area (iCo (List.mem_append_right _ List.mem_cons_self)) hpre.consts.1.2.2⟩,
      hI.vtable, area (iCo (List.mem_append_right _ (List.mem_cons_of_mem _
        List.mem_cons_self))) hpre.consts.2.2.1, hpre.consts.2.2.2⟩
    table := ⟨ht, hpre.table.2.1, fun g e b hb ↦ h.stackLive b (table_live ht e hb)⟩
    wOk := fun q hw ↦ by
      obtain ⟨w1, w2, -, -, -⟩ := h.wOk q (.inr (hW hw))
      have im : ∀ r ∈ segRunImageRegions, ¬ InRange r.1 r.2 q := fun r hr hin ↦
        stW (img ⟨r, hr, hin⟩) hw
      refine ⟨w1, ?_, fun hq ↦ stW (reads_static0 hpre hq) hw, fun b hb hbn hin ↦ ?_,
        w2, fun r hr ↦ im r (iRo hr),
        fun l hl ↦ im (addrOf l, 16) (iCo (List.mem_append_left _ (List.mem_map_of_mem hl))),
        im (addrOf Field.Inv.frobLabel, 6144) (iCo (List.mem_append_right _ List.mem_cons_self)),
        im (addrOf ProverX64V3Clmul.Hints.vtableLabel + 32#64, 8)
          (iCo (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))),
        im (ProverX64V3Clmul.Hints.errnoSlot, 8) (iCo (List.mem_append_right _ (.tail _ (.tail _ (.head _))))),
        fun r hr ↦ im r (iPo hr)⟩
      · obtain ⟨r, hr, hin⟩ := hw
        rcases List.mem_append.mp hr with hr | hr
        · exact (h.obj_safe hL hr hin).2
        · exact (h.live_safe (hlv r hr) hin).2
      · obtain ⟨r, hr, hin'⟩ := hw
        have hnb := (h.apart.2.2 b hb).2.1
        rcases List.mem_append.mp hr with hr | hr
        · exact not_inRange_both (h.objsLive r hr b hb) (hL.objs_noWrap r hr) hnb hin' hin
        · exact not_inRange_both (apart_of_ne h.apart.2.1 (hlv r hr) hb fun e ↦ hbn (e ▸ hr))
            (h.apart.2.2 r (hlv r hr)).2.1 hnb hin' hin
    wGot := fun l hl i hi hw ↦ (h.wOk _ (.inr (hW hw))).2.2.2.1 l hl i hi rfl
    errConsts := ⟨⟨hI.errBytes, fun r hr ↦ area (iEr hr) (hpre.errConsts.1.2 r hr)⟩,
      offT (fun _ ↦ iEr) errConstRegions_pos, fun q hq ↦
        have ⟨r, hr, hin⟩ := hq
        ⟨stW (img ⟨r, iEr hr, hin⟩), (hpre.errConsts.2.2 q hq).2⟩⟩
    roReads := hpre.roReads
    noPrint := hpre.noPrint
    marks := g.go.marks
    pool := h.pool
    poolReads := fun q hq ↦ ⟨fun hw ↦ (h.wOk q (.inr (hW hw))).2.2.1 hq, (h.reads q hq).2.1⟩
    poolNeeds := fun b hb ↦ (h.fresh b (List.mem_append_left _ hb)).2.1
    stackLive := h.stackLive
    planHead := fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hpre.planHead q hq
      refine ⟨fun ho ↦ ?_, fun ⟨b, hb, hin⟩ ↦
        h.lv_not_entry (List.mem_append_left _ hb) h1 h2 h3 hin, hk _ (fun h' ↦ h'.elim h1 h2) h3, h4⟩
      rcases h.own q ho with h' | h' | h'
      · exact h1 h'
      · exact isSome_isNone h3 h'
      · exact h2 h'
    runRo := ⟨fun t ht ↦ ⟨hI.runRo t ht, fun i hi ↦
        (Sofar.static h (img ⟨_, iRu (List.mem_map_of_mem ht), inRange_off0 hi⟩)).1.2,
        (hpre.runRo.1 t ht).2.2⟩,
      fun q ⟨r, hr, hin⟩ ↦ iown ⟨r, iRu hr, hin⟩, fun q hq ↦
        have ⟨r, hr, hin⟩ := hq
        ⟨stW (img ⟨r, iRu hr, hin⟩), itab ⟨r, iRu hr, hin⟩,
          off.writes q ⟨r, List.mem_append_left _ hr, hin⟩⟩⟩
    segRo := ⟨hI.segRo, placed (fun _ hr ↦ List.mem_append_left _ hr) hpre.segRo.2.1, hI.groupPool⟩
    segPools := ⟨hI.segPools, placed (fun _ hr ↦ List.mem_append_right _ hr) hpre.segPools.2⟩
    rowsAligned := g.aligned
    hole := hpre.hole.of_kept h.hole }
end
#guard_axioms pre_of
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
