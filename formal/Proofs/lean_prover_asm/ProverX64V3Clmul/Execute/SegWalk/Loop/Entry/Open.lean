module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Shared
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Heap
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Witness
public import ProverX64V3Clmul.Execute.SegWalk.PreConsts
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.LoopEntry
public import ProverX64V3Clmul.Hints.DlogUnique

/-!
# `walk::<Segment>`'s prologue: what its precondition opens (x86-64)

At the walk's entry `m`, `SegWalkPre` keeps the objects, the plan and the g-power table abstract
(`WalkKit`). The heap's laws (`HeapLaws`) and the shared reads' (`SharedLaws`) open them
(`Opened`): the plan's layout `ph`, the g-power table's header `gh`, `TABLE`'s state `tb`, the run's
taken parts, the segment's tables `h`, the rows `rs` and the steps' blocks `lb`. `Opened.c` and
`Opened.s` are the loop's call and its state at the entry.

The bytes the loop's regions and reads occupy fall into kinds (`objByte`, `pageByte`, the shared
reads, the entry's stack): each kind's facts at the entry (`pre_obj_ok`, `pre_page_ok`,
`pre_reads_ok`, `pre_scratch_ok`) give every apartness the loop's invariant states (`LoopEntry.cross_sep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan WalkState PlanWF)
open ProverAsm.Model.Segments (SegOut Stop)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)
open ProverX64V3Clmul.Execute.WalkMem (PlanHdr PlanAt)

@[expose] public section

/-- **What `walk::<Segment>`'s precondition opens at the entry `m`**: the plan's layout `ph`
(`SharedLaws.shared_plan`), the g-power table's header `gh` (`shared_gpow`), `TABLE`'s state `tb`
(`SegWalkPre.table`'s), the run's taken streams `hs` (entries `es`, names `SegWalkPre.names`) and
counts `hc` (`pcs` of them) (`ObjsAt.run`), the segment's tables `h`, the rows `rs` and the steps'
blocks `lb` (`HeapLaws.heap_open`), with their facts. -/
structure Opened [Kraken.Labels] (K : WalkKit GPow) (LK : LoopKit) (S : Nat) (σ : RtState)
    (plan : Plan) (x : WalkState GPow × SegOut) (pg : Nat → BitVec 64) (pgt ga : BitVec 64)
    (n : Nat) (bl : List Region) (m : MachineData) where
  ph : PlanHdr
  gh : GPowHdr
  tb : Option GPowHdr
  hs : VecHdr
  es : Nat → BitVec 64 × Nat
  hc : VecHdr
  pcs : Nat
  h : SegHdrs
  rs : Nat → RowTable
  lb : List Region
  planAt : PlanAt LK.HintAt LK.OpAt m.dmem (reg m .rsi) ph plan
  planReads : ∀ c : Ctx, c.pl = reg m .rsi → c.ph = ph → c.plan = plan → c.lp = lpOf ph →
    ∀ q, PlanRange c q → NoWrap q.1 q.2 ∧ ∀ j < q.2, K.reads (q.1 + BitVec.ofNat 64 j)
  refs : RefsOk K.reads m.dmem (lpOf ph) plan
  gpow : GPowAt m.dmem ga gh x.1.1.g
  inv : x.1.1.g.Inv
  gBlocks : gh.blocks x.1.1.g = K.gBlocks m.dmem ga x.1.1.g
  gDisj : Disjoint (gpowRegions ga gh x.1.1.g)
  gPos : ∀ b ∈ gh.blocks x.1.1.g, 0 < b.2
  gReads : ∀ r ∈ gpowRegions ga gh x.1.1.g, ∀ p, InRange r.1 r.2 p → K.reads p
  table : DlogTableAt σ m.dmem tb ∧ TableOffStack m S ∧ TableBlocksOffStack tb m S ∧
    (∀ hb, tb = some hb → ∀ b ∈ hb.blocks babyTable, 0 < b.2) ∧
    OffTable tb [(addrOf emptyGroupLabel, 16)] ∧
    ∀ p, TableMem tb p → ¬ WalkT m bl x.2.2.1 pg pgt n p
  run : RunAt m.dmem (reg m .rcx) hs es hc pcs x.2.1
  entries : ∀ i (hi : i < x.2.1.streams.size), K.Entries m.dmem (es i) x.2.1.streams[i]
  names : ∀ i < x.2.1.streams.size,
    StreamNameIn K.reads m.dmem (hs.ptr + BitVec.ofNat 64 (40 * i))
  hsCap : hs.cap.toNat < 2 ^ 63
  seg : SegAt m.dmem (reg m .rdx) h.x x.2.2.1
  parts : HeapParts LK m.dmem (reg m .rcx) (reg m .rdx) (reg m .r8) x.2.2.1 x.2.2.2 h.x h rs lb
  rowsAl : ∀ t < 6, (rs t).Aligned
  hbl : bl = heapBlocks hs hc h rs lb
  planWF : PlanWF plan

section
variable [Kraken.Labels] {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : Stop} {pg : Nat → BitVec 64}
  {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}

/-- **The precondition opens.** -/
theorem Opened.exists_of (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m)
    (HL : HeapLaws K LK) (SL : SharedLaws K LK) :
    Nonempty (Opened K LK S σ plan x pg pgt ga n bl m) := by
  obtain ⟨ph, hPA, hPR, hRf⟩ := SL.shared_plan _ _ _ _ _ P.shared
  obtain ⟨gh, hG, hinv, hgb, hgd, hgp, hgr⟩ := SL.shared_gpow _ _ _ _ _ P.shared
  obtain ⟨tb, htab⟩ := P.table
  obtain ⟨hs, es, hc, pcs, hrun, hcap, hent⟩ := P.objs.run
  obtain ⟨hs', es', hc', pcs', xt, h, rs, lb, hrun', hseg, hparts, hbl⟩ :=
    HL.heap_open _ _ _ _ _ _ _ _ P.objs.heap
  have e1 : hs' = hs := vecHdr_unique hrun'.streams hrun.streams
  have e2 : hc' = hc := vecHdr_unique hrun'.counts hrun.counts
  rw [e1, e2] at hbl
  rw [← hparts.hx] at hseg
  have hparts' : HeapParts LK m.dmem (reg m .rcx) (reg m .rdx) (reg m .r8) x.2.2.1 x.2.2.2 h.x h rs lb := by
    rw [hparts.hx]; exact hparts
  exact ⟨{
      ph := ph
      gh := gh
      tb := tb
      hs := hs
      es := es
      hc := hc
      pcs := pcs
      h := h
      rs := rs
      lb := lb
      planAt := hPA
      planReads := hPR
      refs := hRf
      gpow := hG
      inv := hinv
      gBlocks := hgb
      gDisj := hgd
      gPos := hgp
      gReads := hgr
      table := htab
      run := hrun
      entries := hent
      names := P.names hs es hc pcs hrun
      hsCap := hcap
      seg := hseg
      parts := hparts'
      rowsAl := fun t ht ↦ by
        have R := hparts.rows t ht
        have hc : (rs t).chunks = [] := List.length_eq_zero_iff.1 (by rw [R.nChunks, hparts.counts t ht, P.fresh.1]; simp [chunkRows])
        have h8 := R.outer.2.1
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 48 + 32 * t + 8 = 56 + 32 * t by omega] at h8
        have hp : (rs t).outer.ptr.toNat = 8 := h8.2.symm.trans (P.rowsNew t ht).2
        exact ⟨⟨fun h0 ↦ absurd (hp.symm.trans (congrArg BitVec.toNat h0)) (by decide), by rw [hp]⟩, fun ch hch ↦ absurd (hc ▸ hch) List.not_mem_nil⟩
      hbl := hbl
      planWF := P.planWF }⟩

variable (E : Opened K LK S σ plan x pg pgt ga n bl m)

/-- **The loop's call at the entry.** -/
def Opened.c (rt : Runtime) (stop : ProverAsm.Model.Segments.Stop) : Ctx :=
  ⟨K, LK, rt, S, m, plan, E.ph, stop, pg, pgt, ga, n, E.gh, lpOf E.ph, E.planWF⟩

/-- **The loop's state at the entry**: the start's model, the opened headers. -/
def Opened.s : LS :=
  ⟨σ, ⟨x.1.1, x.2.2.1⟩, x.2.1, x.2.2.2, E.h, E.tb, E.hs, E.es, E.hc, E.pcs, E.rs, E.lb⟩

/-- A block of the start's is the segment's or the loop's, and back. -/
theorem Opened.mem_bl {b : Region} : b ∈ bl ↔ b ∈ E.h.blocks ∨ b ∈ E.s.blocks := by
  have e := E.hbl
  simp only [Opened.s, LS.blocks, List.mem_append]
  constructor
  · intro hb
    rw [e] at hb
    simp only [heapBlocks, List.mem_append] at hb
    tauto
  · intro hb
    rw [e]
    simp only [heapBlocks, List.mem_append]
    tauto

theorem Opened.h_bl {b : Region} (hb : b ∈ E.h.blocks) : b ∈ bl := E.mem_bl.2 (.inl hb)

theorem Opened.s_bl {b : Region} (hb : b ∈ E.s.blocks) : b ∈ bl := E.mem_bl.2 (.inr hb)

end

/-! ## The bytes by kind -/

/-- A byte of the walk's objects (the result, the segment, the run, the steps' header) or of the
start's blocks. -/
def objByte (m : MachineData) (bl : List Region) (p : BitVec 64) : Prop :=
  InRegions ([(reg m .rdi, walkResBytes), (reg m .rdx, segBytes), (reg m .rcx, runBytes),
    (reg m .r8, 24)] ++ bl) p

/-- A byte of the page pointers or the pages. -/
def pageByte (pg : Nat → BitVec 64) (pgt : BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  InRange pgt (8 * n) p ∨ ∃ i < n, InRange (pg i) (cellBytes * pageCells) p

/-- A byte of a runtime function's GOT slot. -/
def gotByte [Kraken.Labels] (p : BitVec 64) : Prop :=
  ∃ l ∈ runtimeSyms, ∃ i < 8, p = gotAddr l + BitVec.ofNat 64 i

theorem gotApart_of [Kraken.Labels] {a : BitVec 64} {k : Nat}
    (h : ∀ q, InRange a k q → ¬ gotByte q) : GotApart a k :=
  fun l hl i hi hq ↦ h _ hq ⟨l, hl, i, hi, rfl⟩

section
variable [Kraken.Labels] {K : WalkKit GPow} {rt : Runtime} {S : Nat} {σ : RtState}
  {plan : Plan} {x : WalkState GPow × SegOut} {stop : Stop} {pg : Nat → BitVec 64}
  {pgt ga : BitVec 64} {n : Nat} {bl : List Region} {m : MachineData}
  (P : SegWalkPre K rt S σ plan x stop pg pgt ga n bl m)
include P

theorem pre_stackN : S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 :=
  ⟨P.rt.1.1, P.rt.1.2.1⟩

/-- **A byte of the objects or the start's blocks**: none of the runtime's, the stack's, the shared
reads', the pages', a GOT slot's or `TABLE`'s. -/
theorem pre_obj_ok {p : BitVec 64} (hp : objByte m bl p) :
    ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ K.reads p ∧ ¬ pageByte pg pgt n p ∧ ¬ gotByte p ∧
      ∀ tb, (∀ q, TableMem tb q → ¬ WalkT m bl x.2.2.1 pg pgt n q) → ¬ TableMem tb p := by
  have hw : WalkW m bl x.2.2.1 pg n p := .inl hp
  obtain ⟨hown, hsc, hrd, -⟩ := P.wOk p hw
  refine ⟨hown, hsc, hrd, fun hpg ↦ (P.pages.2.2.2.2.2 p hpg).2.2.2.2.1 hp, ?_,
    fun tb ht htm ↦ ht p htm (.inl hw)⟩
  rintro ⟨l, hl, i, hi, rfl⟩
  exact P.wGot l hl i hi hw

/-- **A byte of the page pointers or the pages**: data memory, none of the runtime's, the stack's,
the shared reads', the objects', a GOT slot's or `TABLE`'s. -/
theorem pre_page_ok {p : BitVec 64} (hp : pageByte pg pgt n p) :
    (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ K.reads p ∧ ¬ objByte m bl p ∧
      ¬ gotByte p ∧
      ∀ tb, (∀ q, TableMem tb q → ¬ WalkT m bl x.2.2.1 pg pgt n q) → ¬ TableMem tb p := by
  obtain ⟨hmap, hown, hsc, hrd, hobj, hgot⟩ := P.pages.2.2.2.2.2 p hp
  refine ⟨hmap, hown, hsc, hrd, hobj, ?_, fun tb ht htm ↦ ht p htm (.inr hp)⟩
  rintro ⟨l, hl, i, hi, rfl⟩
  exact hgot l hl i hi rfl

/-- **A shared read**: data memory, none of the runtime's, the stack's, a GOT slot's or `TABLE`'s
in any state. -/
theorem pre_reads_ok {p : BitVec 64} (hp : K.reads p) :
    (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ gotByte p ∧
      ∀ tb, DlogTableAt σ m.dmem tb → ¬ TableMem tb p := by
  obtain ⟨hmap, hown, hsc, hgot, htb⟩ := P.readsOk p hp
  refine ⟨hmap, hown, hsc, ?_, htb⟩
  rintro ⟨l, hl, i, hi, rfl⟩
  exact hgot l hl i hi rfl

/-- **A byte of the entry's stack**: data memory, none of the runtime's or a GOT slot's. -/
theorem pre_scratch_ok {p : BitVec 64} (hp : scratchRet m S p) :
    (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ gotByte p := by
  refine ⟨?_, P.rt.2.2.2.1 p hp, ?_⟩
  · have := P.rt.1.2.2 _ (show (p - (rspOf m - BitVec.ofNat 64 S)).toNat < S + 8 from hp)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · rintro ⟨l, hl, i, hi, rfl⟩
    exact P.rt.2.2.2.2.2 l hl i hi hp

/-- **`TABLE`'s bytes are off the entry's stack.** -/
theorem pre_table_scratch {tb : Option GPowHdr} (htd : DlogTableAt σ m.dmem tb)
    (hts : TableOffStack m S) (htb : TableBlocksOffStack tb m S) {p : BitVec 64}
    (hp : TableMem tb p) : ¬ scratchRet m S p := by
  have hN := (pre_stackN P)
  rcases hp with hp | ⟨hb, rfl, b, hbm, hin⟩
  · exact LoopEntry.not_scratch hts htd.2.1 hN.1 hN.2 hp
  · have hbuilt := htd.2.2.2.2
    exact LoopEntry.not_scratch (htb hb rfl b hbm) (hbuilt.2.2.2.1 b hbm).2.2 hN.1 hN.2 hin

/-- **A constant area is off the entry's stack.** -/
theorem pre_const_scratch {a : BitVec 64} {k : Nat} (hc : ConstArea σ m S a k)
    {p : BitVec 64} (hp : InRange a k p) : ¬ scratchRet m S p :=
  LoopEntry.not_scratch hc.2.1 hc.1 (pre_stackN P).1 (pre_stackN P).2 hp

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
