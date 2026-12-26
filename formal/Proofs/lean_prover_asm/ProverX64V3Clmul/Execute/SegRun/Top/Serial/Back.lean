module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Step
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.PreKeep
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep
public import ProverAsm.Model.Segments.WalkEntries

/-!
# `segments::run` (x86-64): its precondition across a call that changes the objects

`walk::<Mem>` changes the objects and may build `TABLE`; the loop then goes on under the same
precondition at the new state. `Back`: what such a call leaves, beside `Sofar` before and after:
the runtime came to own bytes of the objects' old blocks `bl` only, memory changed only in what the
walk writes, `TABLE`'s memory and the stack, and each block of the new ones `nb` is an old one or was
handed out. `SegRunPre.back`: `segments::run`'s precondition after it.

The read-only facts of the precondition are about *static* bytes (`St`: data memory the runtime does
not own, off the stack, none the walk writes, none `TABLE`'s). `Back.static`: a static byte keeps
its value and is static after the call, and no block handed out holds it. The precondition's facts on
what the walk writes next (`wOk`) come back from `Sofar` and from the static bytes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt TableStep tableNew OffTable ConstArea
  inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-- **A static byte**: data memory the runtime does not own, off the call's stack, none the walk
writes, none `TABLE`'s. -/
def St [Host] (c : Ctx) (σ : RtState) (bl : List Region) (tb : Option GPowHdr) (d : DataMem)
    (p : BitVec 64) : Prop :=
  Good σ d p ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) p ∧ ¬ WalkMem.WalkW (c.virt d) bl p ∧
    ¬ TableMem tb p

/-- **What a call that may change the objects leaves**: the objects' blocks `bl` swapped for `nb`, the
function's own from `own` to `own'`, `TABLE` from `tb` to `tb'`, memory from `d` to `d'`. -/
structure Back [Host] (c : Ctx) (σ σ' : RtState) (bl own own' nb : List Region)
    (tb tb' : Option GPowHdr) (d d' : DataMem) : Prop where
  before : Sofar c σ (bl ++ own) tb d
  after : Sofar c σ' (own' ++ nb) tb' d'
  kept : Kept d d'
  thr : SameThreads σ σ'
  same : ∀ p, Good σ d p → ¬ scratchRet c.m0 (c.S + segRunFrame) p →
    ¬ WalkMem.WalkW (c.virt d) bl p → ¬ TableMem tb' p → d'.get? p = d.get? p
  gift : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone ∨ InRegions bl p
  step : TableStep tb tb'
  table : DlogTableAt σ' d' tb'
  src : ∀ b ∈ nb ++ tableNew tb tb', b ∈ bl ∨
    ∀ p, InRange b.1 b.2 p → σ.own p ∨ (d.get? p).isNone ∨ InRegions bl p
  /-- A block live after the call: an old one but the objects', one of the objects' new ones, or one that
  holds only bytes new memory comes from. -/
  live : ∀ b ∈ σ'.live, (b ∈ σ.live ∧ b ∉ bl) ∨ b ∈ nb ++ tableNew tb tb' ∨
    ∀ p, InRange b.1 b.2 p → σ.own p ∨ (d.get? p).isNone ∨ InRegions bl p
  disj : ProverAsm.Statement.TranscriptTier.Disjoint (nb ++ tableNew tb tb')

end

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own own' nb : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {p : BitVec 64}

/-- A block after the call that was not live before, or was the objects', holds no static byte. -/
theorem Back.not_new (hB : Back c σ σ' bl own own' nb tb tb' d d') (hp : St c σ bl tb d p) {b : Region}
    (hb : b ∈ nb ++ tableNew tb tb') : ¬ InRange b.1 b.2 p := fun hin ↦ by
  have hbl : ¬ InRegions bl p := fun ⟨r, hr, hin⟩ ↦
    hp.2.2.1 ⟨r, List.mem_append_right _ hr, hin⟩
  rcases hB.src b hb with h | h
  · exact hbl ⟨b, h, hin⟩
  · rcases h p hin with h | h | h
    · exact hp.1.1 h
    · exact isSome_isNone hp.1.2 h
    · exact hbl h

/-- **A static byte stays static**, with its value; a block live after the call that holds it was
live before and not the objects'. -/
theorem Back.static (hB : Back c σ σ' bl own own' nb tb tb' d d') (hp : St c σ bl tb d p) :
    d'.get? p = d.get? p ∧ St c σ' nb tb' d' p ∧
      ∀ b ∈ σ'.live, InRange b.1 b.2 p → b ∈ σ.live ∧ b ∉ bl := by
  have ht : ¬ TableMem tb' p := by
    rintro (h | ⟨g, e, y, hy, hin⟩)
    · exact hp.2.2.2 (.inl h)
    by_cases hs : tb.isSome
    · exact hp.2.2.2 (.inr ⟨g, (hB.step hs).symm.trans e, y, hy, hin⟩)
    · exact hB.not_new hp (List.mem_append_right _ (by
        rw [Option.not_isSome_iff_eq_none.mp hs, e]
        exact hy)) hin
  refine ⟨hB.same p hp.1 hp.2.1 hp.2.2.1 ht, ⟨⟨fun ho ↦ ?_, hB.kept p hp.1.2⟩, hp.2.1, ?_, ht⟩,
    fun b hb hin ↦ ?_⟩
  · rcases hB.gift p ho with h | h | ⟨r, hr, hin⟩
    · exact hp.1.1 h
    · exact isSome_isNone hp.1.2 h
    · exact hp.2.2.1 ⟨r, List.mem_append_right _ hr, hin⟩
  · rintro ⟨r, hr, hin⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hp.2.2.1 ⟨r, List.mem_append_left _ hr, hin⟩
    · exact hB.not_new hp (List.mem_append_left _ hr) hin
  · rcases hB.live b hb with h | h | h
    · exact h
    · exact absurd hin (hB.not_new hp h)
    · rcases h p hin with h | h | ⟨r, hr, hq⟩
      · exact absurd h hp.1.1
      · exact (isSome_isNone hp.1.2 h).elim
      · exact absurd ⟨r, List.mem_append_right _ hr, hq⟩ hp.2.2.1

/-- A byte of regions off `TABLE` is none of its memory. -/
theorem offTable_byte (ht : DlogTableAt σ d tb) (hla : LiveApart σ d) {rs : List Region}
    (h : OffTable tb rs) {r : Region} (hr : r ∈ rs) (hn : NoWrap r.1 r.2)
    (hp : InRange r.1 r.2 p) : ¬ TableMem tb p := by
  rintro (hq | ⟨g, e, y, hy, hq⟩)
  · exact not_inRange_both (h r hr).1 hn ht.2.1 hp hq
  · exact not_inRange_both ((h r hr).2 g e y hy) hn (hla.2.2 y (table_live ht e hy)).2.1 hp hq

/-- **The image's read-only data is static** at a cut that holds the precondition. -/
theorem image_static
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hp : InRegions segRunImageRegions p) : St c σ bl tb d p := by
  have hla : LiveApart σ d := h.rt.2.2.1
  have hsw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) :=
    noWrap_below h.rt.1.1 h.rt.1.2.1
  have tab : ∀ {rs : List Region}, OffTable tb rs → ∀ {r : Region}, r ∈ rs → NoWrap r.1 r.2 →
      InRange r.1 r.2 p → ¬ TableMem tb p := fun ho _ hr hn hq ↦
    offTable_byte h.table.1 hla ho hr hn hq
  have placed : ∀ {rs : List Region}, RoPlaced c.E c.S σ bl tb (c.virt d) rs → InRegions rs p →
      St c σ bl tb d p := fun hR hq ↦ by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hR.byte hq
    exact ⟨⟨h3, h1⟩, h2, h4, h5⟩
  obtain ⟨r, hr, hin⟩ := hp
  unfold segRunImageRegions at hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · rcases List.mem_append.mp hr with hr | hr
    · exact placed h.segRo.2.1 ⟨r, hr, hin⟩
    · exact placed h.segPools.2 ⟨r, hr, hin⟩
  rcases List.mem_append.mp hr with hr | hr
  swap
  · have hq : InRegions (ProverAsm.Statement.tableRegions runRoData) p := ⟨r, hr, hin⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have hb := (h.runRo.1 t ht).2
    have hw := h.runRo.2.2 p hq
    have hno := h.runRo.2.1 p hq
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    exact ⟨⟨hno, hb.1 i hi⟩,
      ProverAsm.Commit.X64.not_inRange_of_apart' hb.2.2 hb.2.1 hsw hin,
      hw.1, hw.2.1⟩
  rcases List.mem_append.mp hr with hr | hr
  swap
  · have hw := h.errConsts.2.2 p ⟨r, hr, hin⟩
    have ht := tab h.errConsts.2.1 hr (h.errConsts.1.2 r hr).1 hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    have hs := constArea_safe0 hsw (h.errConsts.1.2 r hr) hin
      (errBytesAt_mapped h.errConsts.1.1 hr i hi)
    exact ⟨hs.1, hs.2, hw.1, ht⟩
  rcases List.mem_append.mp hr with hr | hr
  · have ht := tab h.roTable hr (h.ro r hr).2.1 hin
    have hw : ¬ WalkMem.WalkW (c.virt d) bl p := fun hw ↦ (h.wOk p hw).2.2.2.2.2.1 r hr hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    have hs := constArea_safe0 hsw ⟨(h.ro r hr).2.1, (h.ro r hr).2.2.1, (h.ro r hr).2.2.2⟩ hin
      ((h.ro r hr).1 i hi)
    exact ⟨hs.1, hs.2, hw, ht⟩
  have key : ConstArea σ (c.virt d) (c.S + segRunFrame) r.1 r.2 → (d.get? p).isSome →
      ¬ WalkMem.WalkW (c.virt d) bl p → St c σ bl tb d p := fun hA hm hw ↦
    have hs := constArea_safe0 hsw hA hin hm
    ⟨hs.1, hs.2, hw, tab h.constsTable hr hA.1 hin⟩
  rcases List.mem_append.mp hr with hr' | hr'
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr'
    refine key (h.consts.1.1 l hl).2.2 ?_ fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.1 l hl hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    have e : d.get? (addrOf l + BitVec.ofNat 64 i) = _ :=
      (h.consts.1.1 l hl).1 i (by simpa [Field.Inv.spillBytes] using hi)
    rw [e]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · refine key h.consts.1.2.2 ?_ fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.2.1 hin
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact frob_mapped h.consts.1.2.1.1 hi
    · refine key h.consts.2.2.1 ?_ fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.2.2.1 hin
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact h.consts.2.1.1.1 i hi

/-- **The shared reads are static.** -/
theorem reads_static
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hp : c.K.reads p) : St c σ bl tb d p :=
  have ⟨h1, h2, h3, h4⟩ := h.readsOk p hp
  ⟨⟨h2, h1⟩, h3, fun hw ↦ (h.wOk p hw).2.2.1 hp, h4⟩

/-- **What the pool's environment reads is static.** -/
theorem pool_static (hso : Sofar c σ (bl ++ own) tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hp : c.E.reads σ (c.virt d) p) : St c σ bl tb d p :=
  ⟨⟨(hso.reads p hp).1, (hso.reads p hp).2.2⟩, (hso.reads p hp).2.1, (h.poolReads p hp).1,
    hso.tabReads p hp⟩

/-- **The links' static empty group is static.** -/
theorem group_static (hso : Sofar c σ (bl ++ own) tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    {ctrl : BitVec 64} (h1 : WordAt d (c.ma + 696#64) 8 ctrl.toNat)
    (h2 : WordAt d (c.ma + 704#64) 8 0) (hp : InRange ctrl 16 p) : St c σ bl tb d p := by
  obtain ⟨a1, a2, a3, -, a5⟩ := h.empty.1 ctrl h1 h2
  refine ⟨⟨a3 p ⟨_, List.mem_singleton_self _, hp⟩, ?_⟩,
    ProverAsm.Commit.X64.not_inRange_of_apart'
      (a5 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame), c.S + segRunFrame + 8)
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      a1 hso.stack_noWrap hp, fun ⟨r, hr, hin⟩ ↦ ?_,
    offTable_byte h.table.1 hso.apart (h.empty.2 ctrl h1 h2) (List.mem_singleton_self _) a1 hp⟩
  · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    show ((c.virt d).dmem.get? (ctrl + BitVec.ofNat 64 i)).isSome = true
    rw [a2 i (by simpa using hi)]
    rfl
  · refine not_inRange_both (a5 r ?_) a1 (h.disj.1 r hr) hp hin
    rcases List.mem_append.mp hr with hr | hr
    · refine List.mem_append_left _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    · exact List.mem_append_right _ hr

/-- **`segments::run`'s precondition after a call that changes the objects** (`Back`): the objects
at `y` with the steps `es'` (`objs`), the counts in range and the steps' (`counts`, `cnts`), an empty
links' table at the same static group (`links`), the program pointer kept (`prog`), the bytecode
counts as many as the program's ops (`len`), the streams' entries as before (`ents`), `fp` below
`MAX_CELLS` (`fpLt`). -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.back (hL : Layout c)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hB : Back c σ σ' bl own own' nb tb tb' d d') {y : WalkState GPow}
    {es' : List ProverAsm.Model.Trace.Emit} (objs : WalkMem.ObjsAt c.K d' c.ma c.ra c.la y es' nb)
    (counts : CountsOk y.1 y.2.1) (cnts : y.1.cnt = ProverAsm.Model.Trace.esCnt es' ∧
      y.2.1.bytecodeCount = ProverAsm.Model.Trace.esBc es')
    (links : WalkMem.LinksKept c.ma d d') (prog : ProgKept c.ma d d')
    (len : WordAt d' (c.ra + 40#64) 8 c.plan.prog.size)
    (ents : y.2.1.entries = x.2.1.entries) (fpLt : y.2.1.fp < ProverAsm.Model.Execute.maxCells) :
    SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads y es' nb tb' (c.virt d') := by
  have hso := hB.before
  have hso' := hB.after
  have hk := hB.kept
  have img : ∀ {q}, InRegions segRunImageRegions q → St c σ bl tb d q := image_static h
  -- the pool's environment
  have hE := (c.E.frame σ σ' (c.virt d) (c.virt d') c.threads h.pool hB.thr fun q hq ↦
    (hB.static (pool_static hso h hq)).1).1
  have hEw : ∀ q, c.E.writes σ' (c.virt d') q ↔ c.E.writes σ (c.virt d) q := fun q ↦ (hE q).2
  have hI : SegRunImage d' := h.image.of_agree hk fun q hq ↦ (hB.static (img hq)).1
  -- the image's parts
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
  have iSe : ∀ {r}, r ∈ segRunRoRegions → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_right _ (List.mem_append_left _ hr)
  have iPo : ∀ {r}, r ∈ SegWalk.segPoolRegions → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_right _ (List.mem_append_right _ hr)
  have area : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ segRunImageRegions →
      ConstArea σ (c.virt d) (c.S + segRunFrame) a n →
      ConstArea σ' (c.virt d') (c.S + segRunFrame) a n := fun hr hA ↦
    ⟨hA.1, hA.2.1, fun i hi ↦ (hB.static (img ⟨_, hr, inRange_off0 hi⟩)).2.1.1.1⟩
  have off : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunImageRegions) → (∀ r ∈ rs, 0 < r.2) →
      OffTable tb rs → OffTable tb' rs := fun hrs hpos ho r hr ↦
    ⟨(ho r hr).1, fun g e b hb ↦ apart_of_inRange (hpos r hr)
      (hso'.apart.2.2 b (table_live hB.table e hb)).2.2.2.2.1 fun q h1 h2 ↦
        (hB.static (img ⟨r, hrs r hr, h1⟩)).2.1.2.2.2 (.inr ⟨g, e, b, hb, h2⟩)⟩
  have placed : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunImageRegions) →
      RoPlaced c.E c.S σ bl tb (c.virt d) rs → RoPlaced c.E c.S σ' nb tb' (c.virt d') rs :=
    fun hrs hR r hr ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hR r hr
      refine ⟨fun i hi ↦ hk _ (h1 i hi), h2, h3, fun i hi ↦ ?_⟩
      obtain ⟨-, -, -, -, k5, k6⟩ := h4 i hi
      obtain ⟨-, ⟨⟨s1, -⟩, s2, s3, s4⟩, s5⟩ := hB.static (img ⟨r, hrs r hr, inRange_off0 hi⟩)
      exact ⟨s2, s1, s3, s4, fun hw ↦ k5 ((hEw _).mp hw),
        fun b hb hin ↦ k6 b (s5 b hb hin).1 hin⟩
  -- the new blocks
  have hlv : ∀ b ∈ nb, b ∈ σ'.live := fun b hb ↦ hso'.live_of_lv (List.mem_append_right _ hb)
  have hW : ∀ {q}, WalkMem.WalkW (c.virt d') nb q → Wable c (own' ++ nb) q := fun ⟨r, hr, hin⟩ ↦
    .inr ⟨r, by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ (List.mem_append_right _ hr), hin⟩
  -- the links' static group
  have group : ∀ {ctrl : BitVec 64}, WordAt d (c.ma + 696#64) 8 ctrl.toNat →
      WordAt d (c.ma + 704#64) 8 0 → ∀ {q}, InRange ctrl 16 q → St c σ bl tb d q :=
    fun h1 h2 _ hq ↦ group_static hso h h1 h2 hq
  have hobjs := h.disj
  exact {
    rt := hso'.rtPre
    df := h.df
    align := h.align
    shared := by
      obtain ⟨ph, h1, h2⟩ := h.shared
      exact ⟨ph, c.K.shared_frame _ _ _ _ _ _ h1 fun q hq ↦
        (hB.static (reads_static h hq)).1, prog _ h2⟩
    planWF := h.planWF
    ins := h.ins
    readsOk := fun q hq ↦ by
      obtain ⟨-, ⟨⟨s1, s0⟩, s2, -, s4⟩, -⟩ := hB.static (reads_static h hq)
      exact ⟨s0, s1, s2, s4⟩
    readsGot := h.readsGot
    counts := counts
    cnts := cnts
    empty := by
      refine ⟨fun ctrl h1 h2 ↦ ?_, fun ctrl h1 h2 r hr ↦ ?_⟩
      · obtain ⟨w1, w2⟩ := links ctrl h1 h2
        obtain ⟨a1, a2, -, a4, a5⟩ := h.empty.1 ctrl w1 w2
        refine ⟨a1, ProverX64V3Clmul.Hints.BytesAt.of_agree a2 fun i hi ↦
            (hB.static (group w1 w2 (inRange_off0 (by simpa using hi)))).1,
          fun q ⟨r, hr, hin⟩ ↦ ?_, a4, fun r hr ↦ ?_⟩
        · rw [List.mem_singleton] at hr
          subst hr
          exact (hB.static (group w1 w2 hin)).2.1.1.1
        · rcases List.mem_append.mp hr with hr | hr
          · exact a5 r (List.mem_append_left _ hr)
          · exact apart_of_inRange (by decide) (hso'.apart.2.2 r (hlv r hr)).2.2.2.2.1
              fun q q1 q2 ↦ hB.not_new (group w1 w2 q1) (List.mem_append_left _ hr) q2
      · obtain ⟨w1, w2⟩ := links ctrl h1 h2
        have ho := h.empty.2 ctrl w1 w2 r hr
        rw [List.mem_singleton] at hr
        subst hr
        exact ⟨ho.1, fun g e b hb ↦ apart_of_inRange (Nat.succ_pos _)
          (hso'.apart.2.2 b (table_live hB.table e hb)).2.2.2.2.1 fun q q1 q2 ↦
            (hB.static (group w1 w2 q1)).2.1.2.2.2 (.inr ⟨g, e, b, hb, q2⟩)⟩
    emptyLive := fun ctrl h1 h2 ↦ by
      obtain ⟨w1, w2⟩ := links ctrl h1 h2
      obtain ⟨a1, a2, -, a4, a5⟩ := h.emptyLive ctrl w1 w2
      refine ⟨a1, ProverX64V3Clmul.Hints.BytesAt.of_agree a2 fun i hi ↦
          (hB.static (group w1 w2 (inRange_off0 (by simpa using hi)))).1,
        fun q ⟨r, hr, hin⟩ ↦ ?_, a4, fun r hr ↦ ?_⟩
      · rw [List.mem_singleton] at hr
        subst hr
        exact (hB.static (group w1 w2 hin)).2.1.1.1
      · by_cases hl : r ∈ σ.live
        · exact a5 r hl
        · exact apart_of_inRange (by decide) (hso'.apart.2.2 r hr).2.2.2.2.1
            fun q q1 q2 ↦ hl ((hB.static (group w1 w2 q1)).2.2 r hr q2).1
    objs := objs
    live := fun b hb ↦
      ⟨hlv b hb, (hso'.apart.2.2 b (hlv b hb)).1, (hso'.apart.2.2 b (hlv b hb)).2.1⟩
    disj := by
      refine ⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨(List.pairwise_append.mp hobjs.2).1,
        (List.pairwise_append.mp hB.disj.2).1, fun a ha b hb ↦ hso'.objsLive a ha b (hlv b hb)⟩⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact hobjs.1 r (List.mem_append_left _ hr)
      · exact (hso'.apart.2.2 r (hlv r hr)).2.1
    res := fun i hi ↦ hk _ (h.res i hi)
    jt := hI.jt
    wconsts := hI.wconsts
    roTable := off (fun _ ↦ iRo) roData_pos h.roTable
    constsTable := off (fun _ ↦ iCo) constRegs_pos h.constsTable
    ro := fun r hr ↦
      have ⟨h1, h2, h3, _⟩ := h.ro r hr
      ⟨fun i hi ↦ hk _ (h1 i hi), h2, h3, fun i hi ↦
        (hB.static (img ⟨r, iRo hr, inRange_off0 hi⟩)).2.1.1.1⟩
    objsMapped := ⟨fun i hi ↦ hk _ (h.objsMapped.1 i hi), fun i hi ↦ hk _ (h.objsMapped.2.1 i hi),
      fun i hi ↦ hk _ (h.objsMapped.2.2 i hi)⟩
    countsLen := len
    streamsLen := by
      have hsz := congrArg Array.size ents
      simp only [ProverAsm.Model.Execute.Run.entries, Array.size_map] at hsz
      exact Nat.le_trans h.streamsLen (Nat.le_of_eq hsz.symm)
    fpLt := fpLt
    pos := fun b hb ↦ (hso'.apart.2.2 b (hlv b hb)).2.2.2.2.1
    consts := ⟨⟨fun l hl ↦ ⟨(hI.lookups l hl).1, (hI.lookups l hl).2, area
          (iCo (List.mem_append_left _ (List.mem_map_of_mem hl))) (h.consts.1.1 l hl).2.2⟩,
        ⟨hI.frob, h.consts.1.2.1.2.1.of_rsp hk rfl, h.consts.1.2.1.2.2⟩,
        area (iCo (List.mem_append_right _ List.mem_cons_self)) h.consts.1.2.2⟩,
      hI.vtable, area (iCo (List.mem_append_right _ (List.mem_cons_of_mem _
        List.mem_cons_self))) h.consts.2.2.1, h.consts.2.2.2⟩
    table := ⟨hB.table, h.table.2.1, fun g e b hb ↦ hso'.stackLive b (table_live hB.table e hb)⟩
    wOk := fun q hw ↦ by
      obtain ⟨w1, w2, -, -, -⟩ := hso'.wOk q (hW hw)
      have im : ∀ r ∈ segRunImageRegions, ¬ InRange r.1 r.2 q := fun r hr hin ↦
        (hB.static (img ⟨r, hr, hin⟩)).2.1.2.2.1 hw
      refine ⟨w1, ?_, fun hq ↦ (hB.static (reads_static h hq)).2.1.2.2.1 hw, fun b hb hbn hin ↦ ?_,
        w2, fun r hr ↦ im r (iRo hr),
        fun l hl ↦ im (addrOf l, 16) (iCo (List.mem_append_left _ (List.mem_map_of_mem hl))),
        im (addrOf Field.Inv.frobLabel, 6144) (iCo (List.mem_append_right _ List.mem_cons_self)),
        im (addrOf ProverX64V3Clmul.Hints.vtableLabel + 32#64, 8)
          (iCo (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))),
        fun r hr ↦ im r (iPo hr)⟩
      · obtain ⟨r, hr, hin⟩ := hw
        rcases List.mem_append.mp hr with hr | hr
        · exact (hso'.obj_safe hL hr hin).2
        · exact (hso'.live_safe (hlv r hr) hin).2
      · obtain ⟨r, hr, hin'⟩ := hw
        have hnb := (hso'.apart.2.2 b hb).2.1
        rcases List.mem_append.mp hr with hr | hr
        · exact not_inRange_both (hso'.objsLive r hr b hb) (hL.objs_noWrap r hr) hnb hin' hin
        · exact not_inRange_both (apart_of_ne hso'.apart.2.1 (hlv r hr) hb fun e ↦ hbn (e ▸ hr))
            (hso'.apart.2.2 r (hlv r hr)).2.1 hnb hin' hin
    wGot := fun l hl i hi hw ↦ (hso'.wOk _ (hW hw)).2.2.2.1 l hl i hi rfl
    errConsts := ⟨⟨hI.errBytes, fun r hr ↦ area (iEr hr) (h.errConsts.1.2 r hr)⟩,
      off (fun _ ↦ iEr) errConstRegions_pos h.errConsts.2.1, fun q hq ↦
        have ⟨r, hr, hin⟩ := hq
        ⟨(hB.static (img ⟨r, iEr hr, hin⟩)).2.1.2.2.1, (h.errConsts.2.2 q hq).2⟩⟩
    roReads := h.roReads
    noPrint := h.noPrint
    marks := fun pc l st hl hm ↦ by
      rw [ProverAsm.Model.Segments.streamLen_congr ents]
      exact h.marks pc l st hl hm
    pool := hso'.pool
    poolReads := fun q hq ↦ ⟨fun hw ↦ (hso'.wOk q (hW hw)).2.2.1 hq, (hso'.reads q hq).2.1⟩
    poolNeeds := fun b hb ↦ hso'.not_needs (List.mem_append_right _ hb)
    poolOff := ⟨fun q hq hw ↦ h.poolOff.1 q hq ((hEw q).mp hw), fun q hq ↦
      have ⟨h1, h2, _⟩ := h.poolOff.2 q ((hEw q).mp hq)
      ⟨h1, h2, hso'.tabWrites hB.table hq⟩⟩
    roVars := fun q hq hv ↦ h.roVars q hq ((PoolVars.congr (congrFun hB.thr.1 0)).mp hv)
    tabReads := hso'.tabReads
    stackLive := hso'.stackLive
    planHead := fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := h.planHead q hq
      refine ⟨fun ho ↦ ?_, fun ⟨b, hb, hin⟩ ↦ ?_, hk _ h3, h4⟩
      · rcases hB.gift q ho with h | h | h
        · exact h1 h
        · exact isSome_isNone h3 h
        · exact h2 h
      · rcases hB.src b (List.mem_append_left _ hb) with h | h
        · exact h2 ⟨b, h, hin⟩
        · rcases h q hin with h | h | h
          · exact h1 h
          · exact isSome_isNone h3 h
          · exact h2 h
    runRo := ⟨fun t ht ↦ ⟨hI.runRo t ht, fun i hi ↦ hk _ ((h.runRo.1 t ht).2.1 i hi),
        (h.runRo.1 t ht).2.2⟩,
      fun q ⟨r, hr, hin⟩ ↦ (hB.static (img ⟨r, iRu hr, hin⟩)).2.1.1.1, fun q hq ↦
        have ⟨r, hr, hin⟩ := hq
        have ⟨_, ⟨_, _, s3, s4⟩, _⟩ := hB.static (img ⟨r, iRu hr, hin⟩)
        ⟨s3, s4, fun hw ↦ (h.runRo.2.2 q hq).2.2 ((hEw q).mp hw)⟩⟩
    segRo := ⟨hI.segRo, placed (fun _ ↦ iSe) h.segRo.2.1, hI.groupPool⟩
    segPools := ⟨hI.segPools, placed (fun _ ↦ iPo) h.segPools.2⟩ }

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
