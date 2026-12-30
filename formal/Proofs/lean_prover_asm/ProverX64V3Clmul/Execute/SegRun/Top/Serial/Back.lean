module

public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Model.HashTable.Rehash
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.ContractTail
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Field.Inv.Contract
public import ProverX64V3Clmul.Hints.Contract
public import ProverAsm.Model.Segments.E3Facts
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Swap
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
handed out. `SegRunPre.back` (`Serial.PreBack`): `segments::run`'s precondition after it.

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
  kept : KeptOff (fun q ↦ σ.own q ∨ InRegions bl q) d d'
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
  refine ⟨hB.same p hp.1 hp.2.1 hp.2.2.1 ht, ⟨⟨fun ho ↦ ?_, hB.kept p (fun h ↦ h.elim hp.1.1 fun ⟨r, hr, hin⟩ ↦
      hp.2.2.1 ⟨r, List.mem_append_right _ hr, hin⟩) hp.1.2⟩, hp.2.1, ?_, ht⟩,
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
    rcases hr' with rfl | rfl | rfl
    · refine key h.consts.1.2.2 ?_ fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.2.1 hin
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact frob_mapped h.consts.1.2.1.1 hi
    · refine key h.consts.2.2.1 ?_ fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.2.2.1 hin
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact h.consts.2.1.1.1 i hi
    · refine key h.consts.1.2.1.2.1.2 ?_ fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.2.2.2.1 hin
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact h.consts.1.2.1.2.1.1 i hi

/-- **The shared reads are static.** -/
theorem reads_static
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hp : c.K.reads p) : St c σ bl tb d p :=
  have ⟨h1, h2, h3, h4⟩ := h.readsOk p hp
  ⟨⟨h2, h1⟩, h3, fun hw ↦ (h.wOk p hw).2.2.1 hp, h4⟩

/-- **What the pool's environment reads is static.** -/
theorem pool_static (hso : Sofar c σ (bl ++ own) tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    (hp : c.E.reads (c.virt d) p) : St c σ bl tb d p :=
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

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
