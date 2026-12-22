module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
public import ProverAsm.Model.Hints.Equiv
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt

/-!
# Code on a segment's machine after a step (x86-64)

`SegOn.of_step`: code on the segment's machine (`SegOn`, `Execute/SegWalk/Held.lean`) that has run
a step (`SegStep`, `Execute/SegWalk/Step.lean`: a call on the segment, its own writes, or several),
at the same RSP, is again on the machine the step left, with the same stack: a second call on the
segment gets its `SegCallPre` from the first's `SegCallPost`.

What the step did not write is kept; the read-only data the calls read (`RoByte`: the module's
constants, `TABLE`'s closure's vtable word, `over`'s and `link`'s pools) must lie outside the
step's own writes `W` and the table built before it. A new block (the segment's or `TABLE`'s) was
handed out off the call's stack; an empty table's static group is an old one (`SegStep.empty`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- A byte of the read-only data the segment's calls read: the module's constants (`ConstByte`),
`TABLE`'s closure's vtable word, `over`'s and `link`'s pools (`poolRegions`), the cache insert's
(`cachePools`). -/
def RoByte [Kraken.Labels] (p : BitVec 64) : Prop :=
  ConstByte p ∨ InRange (addrOf vtableLabel + 32#64) 8 p ∨ InRegions poolRegions p ∨
    InRegions (HashTable.poolRegions cachePools) p

/-- **The blocks of the baby table are not empty**: the strides' (capacity not zero) and the two
indices' (a power of two of slots). -/
theorem tableBlocks_pos {d : DataMem} {a : BitVec 64} {x : GPowHdr}
    (hG : GPowAt d a x babyTable) : ∀ b ∈ x.blocks babyTable, 0 < b.2 := by
  have hinv := (ProverAsm.Model.Hints.GPow.dense_spec (upto := 2 ^ 17 - 1)
    (by rw [ProverAsm.Model.Hints.maxIndex_eq]; omega)).1
  rw [← ProverAsm.Model.Hints.babyTable_def] at hinv
  obtain ⟨e1, -, hs1⟩ := hinv.index_wf.pow
  obtain ⟨e2, -, hs2⟩ := hinv.coarse_wf.pow
  have hcap : x.cap.toNat ≠ 0 := fun h0 ↦ hG.2.1 (BitVec.eq_of_toNat_eq (by simp [h0]))
  have p1 := Nat.two_pow_pos e1
  have p2 := Nat.two_pow_pos e2
  intro b hb
  simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.mem_cons,
    List.nil_append, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m0 m1 : MachineData}
  {d : DataMem}

/-- A byte of a page cell is a byte of a page. -/
theorem ownCells_page (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    {g : ProverAsm.Model.Segments.Segment}
    {p : BitVec 64} (hp : OwnCells g pg n p) :
    ∃ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, InRange r.1 r.2 p := by
  obtain ⟨kc, hkc, -, hin⟩ := hp
  have hj : kc / pageCells < n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hkc
  have hpm : (pg (kc / pageCells), cellBytes * pageCells) ∈
      segRegions sa ga pgt n pg h gh s.mem.g :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)))))
  refine ⟨_, hpm, inRange_of_off (H.disj.1 _ hpm)
    (o := cellBytes * (kc % pageCells)) (k := cellBytes) (by
      have := Nat.mod_lt kc (show 0 < pageCells by decide)
      simp only [cellBytes] at *; omega) hin⟩

/-- **A read-only byte's region**: data memory, a constant area of the call, apart from the
machine's regions. -/
theorem SegOn.ro (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0) {p : BitVec 64} (hp : RoByte p) :
    ∃ x : Region, InRange x.1 x.2 p ∧ Mapped m0.dmem x.1 x.2 ∧ ConstArea σ m0 S x.1 x.2 ∧
      ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart x.1 x.2 r.1 r.2 := by
  have H := O.held
  obtain ⟨hl, hfr, hfa⟩ := O.consts
  rcases hp with (⟨l, hlm, hin⟩ | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩
  · obtain ⟨hb, -, hca⟩ := hl l hlm
    exact ⟨(addrOf l, 16), hin, fun i hi ↦ by
        rw [hb i (by simpa [Field.Inv.spillBytes] using hi)]; rfl,
      hca, fun r hr ↦ H.lookups l hlm r hr⟩
  · exact ⟨(addrOf Field.Inv.frobLabel, 6144), hin, frob_mapped hfr, hfa,
      fun r hr ↦ (H.consts r hr).1⟩
  · exact ⟨(addrOf vtableLabel + 32#64, 8), hin, O.vtable.1.1.1, O.vtable.2,
      fun r hr ↦ (H.consts r hr).2⟩
  · obtain ⟨hpl, hu, hua, hur⟩ := O.pools
    simp only [poolRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · obtain ⟨hb, -, hca, hr⟩ := hpl overPoolLabel (by simp)
      exact ⟨(addrOf overPoolLabel, 16), hin,
        fun i hi ↦ by rw [hb i (by simpa [poolBytes] using hi)]; rfl, hca, hr⟩
    · obtain ⟨hb, -, hca, hr⟩ := hpl linkPoolLabel (by simp)
      exact ⟨(addrOf linkPoolLabel, 16), hin,
        fun i hi ↦ by rw [hb i (by simpa [poolBytes] using hi)]; rfl, hca, hr⟩
    · exact ⟨(addrOf unwrittenLabel, 32), hin, fun i hi ↦ by rw [hu i (by simpa using hi)]; rfl,
        hua, hur⟩
  · obtain ⟨hpa, -, hcp⟩ := O.cachePools
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hca, hr⟩ := hcp _ hx
    exact ⟨_, hin, fun i hi ↦ by rw [(hpa q hq).1 i hi]; rfl, hca, hr⟩

/-- **A step keeps the read-only data**: none of it the runtime's after, its bytes the same. -/
theorem SegOn.ro_step (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0)
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m0 m1)
    (hW : ∀ p, W p → ¬ RoByte p) (hT : ∀ p, RoByte p → ¬ TableMem tb p) {p : BitVec 64}
    (hp : RoByte p) : ¬ σ'.own p ∧ m1.dmem.get? p = m0.dmem.get? p := by
  have H := O.held
  obtain ⟨x, hin, hm, ⟨hnw, -, hown⟩, hap⟩ := O.ro hp
  have hno : ¬ σ.own p := by
    have := hown _ (show (p - x.1).toNat < x.2 from hin)
    rwa [base_off] at this
  have hsome : (m0.dmem.get? p).isSome := mapped_byte hm hin
  have hnotR : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, ¬ InRange r.1 r.2 p := fun r hr ↦
    not_inRange_of_apart' hnw (H.disj.1 r hr) (hap r hr) hin
  have hnotB : ¬ InRegions h.blocks p := fun ⟨b, hb, hpb⟩ ↦ hnotR b (mem_segRegions hb) hpb
  -- A byte of a table built in the step was handed: the runtime's, unmapped or the old blocks'.
  have hnotT : ¬ TableMem tb' p := by
    intro ht
    cases htb : tb with
    | some y =>
      have := hs.table (by rw [htb]; rfl)
      rw [this] at ht
      exact hT p hp ht
    | none =>
      rcases ht with ht | ⟨y, hy, hpy⟩
      · exact hT p hp (by rw [htb]; exact .inl ht)
      · obtain ⟨b, hb, hpb⟩ := hpy
        have hbn : b ∈ tableNew tb tb' := by rw [htb, hy]; exact hb
        rcases (handed_byte (hs.tableHanded b hbn) hpb).1 with h1 | h1 | h1
        · exact hno h1
        · exact not_isNone_of_isSome hsome h1
        · exact hnotB h1
  refine ⟨fun ho ↦ ?_, hs.frame.2.2.2.1 p fun hh ↦ ?_⟩
  · rcases hs.own ho with h1 | h1 | h1
    · exact hno h1
    · exact not_isNone_of_isSome hsome h1
    · exact hnotB h1
  · rcases hh with h1 | (h1 | h1 | h1) | h1 | h1
    · exact hno h1
    · rcases h1 with h2 | h2 | h2
      · exact hnotR _ List.mem_cons_self h2
      · exact hnotB h2
      · obtain ⟨r, hr, hpr⟩ := ownCells_page H h2
        exact hnotR r hr hpr
    · exact hnotT h1
    · exact hW p h1 hp
    · exact hnotB h1
    · exact not_isNone_of_isSome hsome h1

omit [Kraken.Labels] in
/-- A region whose every byte is not on the call's stack, not wrapping and not empty, is apart
from it. -/
theorem apart_stack_of_bytes {m : MachineData} {b : Region} (hst : StackOk m S)
    (hnw : NoWrap b.1 b.2) (hpos : 0 < b.2) (hb : ∀ p, InRange b.1 b.2 p → ¬ scratchRet m S p) :
    Apart b.1 b.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) :=
  apart_of_bytes (b := (rspOf m - BitVec.ofNat 64 S, S + 8)) hnw (stack_noWrap hst) hpos
    (by omega) fun p hp hq ↦ hb p hp hq

/-- **A read-only region stays apart from the machine's regions after a step**: not wrapping, not
empty, data memory, none the runtime's and apart from the old regions, it is apart from the old
blocks a step keeps and from the new ones it hands out. -/
theorem SegStep.apart_regions (H : SegHeld σ m0.dmem sa h s pg pgt ga n gh tb)
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m0 m1) {x : Region}
    (hxnw : NoWrap x.1 x.2) (hxpos : 0 < x.2) (hm : Mapped m0.dmem x.1 x.2)
    (hown : ∀ i < x.2, ¬ σ.own (x.1 + BitVec.ofNat 64 i))
    (hold : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart x.1 x.2 r.1 r.2) :
    ∀ r ∈ segRegions sa ga pgt n pg h' gh s'.mem.g, Apart x.1 x.2 r.1 r.2 := by
  intro r hr
  have H' := hs.held
  rw [hs.g] at hr
  by_cases hb' : r ∈ h'.blocks
  · rcases hs.handed r hb' with hold' | hd
    · exact hold r (mem_segRegions hold')
    · refine apart_of_bytes hxnw hd.2.1 hxpos (H'.pos r hb') fun p hpx hpr ↦ ?_
      rcases (handed_byte hd hpr).1 with h1 | h1 | ⟨b, hb, hpb⟩
      · have := hown _ (show (p - x.1).toNat < x.2 from hpx)
        rw [base_off] at this
        exact this h1
      · exact not_isNone_of_isSome (mapped_byte hm hpx) h1
      · exact not_inRange_of_apart' hxnw (H.disj.1 b (mem_segRegions hb))
          (hold b (mem_segRegions hb)) hpx hpb
  · have : r ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append] at hr ⊢
      tauto
    exact hold r this

/-- **Code on the machine after a step**, at the step's start's RSP: the same stack, the machine
the step left. The read-only data lies outside the step's own writes `W` and the table built
before it. -/
theorem SegOn.of_step (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0)
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m0 m1)
    (hr : rspOf m1 = rspOf m0) (hdf : m1.df = false)
    (hW : ∀ p, W p → ¬ RoByte p) (hT : ∀ p, RoByte p → ¬ TableMem tb p) :
    SegOn rt S σ' sa h' s' pg pgt ga n gh tb' m1 := by
  have H := O.held
  have H' := hs.held
  have hst := O.rt.1
  have hstN := stack_noWrap hst
  have hwin : (rspOf m1 - BitVec.ofNat 64 S) = rspOf m0 - BitVec.ofNat 64 S := by rw [hr]
  -- Bytes of the old regions, of the blocks handed out, are off the stack.
  have offR : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, ∀ p, InRange r.1 r.2 p →
      ¬ scratchRet m0 S p := fun r hr p hp ↦
    not_inRange_of_apart' (H.disj.1 r hr) hstN (O.stack r hr) hp
  have hG : ∀ p, InRegions h.blocks p → ¬ scratchRet m0 (S + 0) p := fun p ⟨b, hb, hpb⟩ ↦
    offR b (mem_segRegions hb) p hpb
  have hrt : RtPre rt S σ' m1 :=
    ProverX64V3Clmul.KeccakGkr.RtPre.at_frame (j := 0) O.rt hs.frame hG (by
      rw [hr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero])
  have hro := fun p hp ↦ O.ro_step hs hW hT (p := p) hp
  -- A region apart from the stack at the start is apart from it now.
  have stk : ∀ {a : BitVec 64} {k : Nat}, Apart a k (rspOf m0 - BitVec.ofNat 64 S) (S + 8) →
      Apart a k (rspOf m1 - BitVec.ofNat 64 S) (S + 8) := fun h ↦ by rw [hwin]; exact h
  have hca : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ m0 S a k →
      (∀ i < k, RoByte (a + BitVec.ofNat 64 i)) →
      ConstArea σ' m1 S a k := fun hc hr' ↦
    ⟨hc.1, stk hc.2.1, fun i hi ↦ (hro _ (hr' i hi)).1⟩
  have hbytes : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m0.dmem a bs →
      (∀ i < bs.length, RoByte (a + BitVec.ofNat 64 i)) → BytesAt m1.dmem a bs :=
      fun hb hr' i hi ↦ by
    rw [(hro _ (hr' i hi)).2]; exact hb i hi
  -- The constants.
  obtain ⟨hl, hfr, hfa⟩ := O.consts
  have rLk : ∀ l ∈ lookupLabels, ∀ i < 16, RoByte (addrOf l + BitVec.ofNat 64 i) := fun l hl i hi ↦
    .inl (.inl ⟨l, hl, inRange_off0 hi⟩)
  have rFr : ∀ i < 6144, RoByte (addrOf Field.Inv.frobLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (.inr (inRange_off0 hi))
  have rVt : ∀ i < 8, RoByte (addrOf vtableLabel + 32#64 + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_off0 hi))
  have rPl : ∀ x ∈ poolRegions, ∀ i < x.2, RoByte (x.1 + BitVec.ofNat 64 i) := fun x hx i hi ↦
    .inr (.inr (.inl ⟨x, hx, inRange_off0 hi⟩))
  have consts : HintsConsts σ' m1 S := by
    refine ⟨fun l hlm ↦ ?_, fun j hj i hi ↦ ?_, hca hfa rFr⟩
    · obtain ⟨hb, hal, hc⟩ := hl l hlm
      exact ⟨hbytes hb (fun i hi ↦ rLk l hlm i (by simpa [Field.Inv.spillBytes] using hi)), hal,
        hca hc (rLk l hlm)⟩
    · refine kword_of_agree (hfr j hj i hi) fun t ht ↦ (hro _ (.inl (.inr ?_))).2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega)
  -- `TABLE`'s blocks, old or handed out off the stack.
  have tblk : TableBlocksOffStack tb' m1 S := by
    intro x hx b hb
    cases htb : tb with
    | some y =>
      have := hs.table (by rw [htb]; rfl)
      rw [this, htb] at hx
      exact stk (O.tableOff.2 x (by rw [htb, hx]) b hb)
    | none =>
      have hbn : b ∈ tableNew tb tb' := by rw [htb, hx]; exact hb
      have hd := hs.tableHanded b hbn
      have hTB := H'.table
      rw [hx] at hTB
      exact stk (apart_stack_of_bytes hst hd.2.1 (tableBlocks_pos hTB.2.2.2.2.2.1 b hb)
        fun p hp ↦ (handed_byte hd hp).2.2)
  refine ⟨hrt, hdf, H', consts,
    ⟨⟨⟨fun i hi ↦ ?_, ?_⟩, O.vtable.1.2⟩, hca O.vtable.2 rVt⟩, O.constsOff,
    ⟨stk O.tableOff.1, tblk⟩, fun r hr ↦ ?_, fun c hc ↦ stk (O.emptyStack c (hs.empty c hc)),
    ?_, ?_⟩
  · rw [(hro _ (rVt i hi)).2]; exact O.vtable.1.1.1 i hi
  · obtain ⟨hm, hw⟩ := O.vtable.1.1
    rw [← hw]
    unfold wordOf
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [(hro _ (rVt i (List.mem_range.1 hi))).2]
  · -- The machine's regions: old ones, or new blocks handed out off the stack.
    have hg : s'.mem.g = s.mem.g := hs.g
    rw [hg] at hr
    by_cases hb' : r ∈ h'.blocks
    · rcases hs.handed r hb' with hold | hd
      · exact stk (O.stack r (mem_segRegions hold))
      · exact stk (apart_stack_of_bytes hst hd.2.1 (H'.pos r hb')
          fun p hp ↦ (handed_byte hd hp).2.2)
    · have : r ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
        simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append] at hr ⊢
        tauto
      exact stk (O.stack r this)
  · -- The pools.
    obtain ⟨hpl, hu, hua, hur⟩ := O.pools
    have hapR : ∀ x ∈ poolRegions, ∀ r ∈ segRegions sa ga pgt n pg h' gh s'.mem.g,
        Apart x.1 x.2 r.1 r.2 := by
      intro x hx
      obtain ⟨hxnw, hm, hown, hold⟩ : NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧
          (∀ i < x.2, ¬ σ.own (x.1 + BitVec.ofNat 64 i)) ∧
          ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart x.1 x.2 r.1 r.2 := by
        simp only [poolRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · obtain ⟨hb, -, hc, hr'⟩ := hpl overPoolLabel (by simp)
          exact ⟨hc.1, fun i hi ↦ by rw [hb i (by simpa [poolBytes] using hi)]; rfl, hc.2.2, hr'⟩
        · obtain ⟨hb, -, hc, hr'⟩ := hpl linkPoolLabel (by simp)
          exact ⟨hc.1, fun i hi ↦ by rw [hb i (by simpa [poolBytes] using hi)]; rfl, hc.2.2, hr'⟩
        · exact ⟨hua.1, fun i hi ↦ by rw [hu i (by simpa using hi)]; rfl, hua.2.2, hur⟩
      have hxpos : 0 < x.2 := by
        simp only [poolRegions, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact Nat.succ_pos _
      exact hs.apart_regions H hxnw hxpos hm hown hold
    have hU : (addrOf unwrittenLabel, 32) ∈ poolRegions := by simp [poolRegions]
    refine ⟨fun l hlm ↦ ?_, hbytes hu (fun i hi ↦ rPl _ hU i (by simpa using hi)),
      hca hua (rPl _ hU), hapR _ hU⟩
    obtain ⟨hb, hal, hc, -⟩ := hpl l hlm
    have hx : (addrOf l, 16) ∈ poolRegions := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlm
      rcases hlm with rfl | rfl <;> simp [poolRegions]
    exact ⟨hbytes hb (fun i hi ↦ rPl _ hx i (by simpa [poolBytes] using hi)), hal,
      hca hc (rPl _ hx), hapR _ hx⟩
  · -- The cache insert's pools.
    obtain ⟨hpa, hpd, hcp⟩ := O.cachePools
    have rC : ∀ x ∈ HashTable.poolRegions SegWalk.cachePools, ∀ i < x.2,
        RoByte (x.1 + BitVec.ofNat 64 i) :=
      fun x hx i hi ↦ .inr (.inr (.inr ⟨x, hx, inRange_off0 hi⟩))
    refine ⟨fun q hq ↦ ?_, hpd, fun x hx ↦ ⟨hca (hcp x hx).1 (rC x hx), ?_⟩⟩
    · have hx : ((Kraken.label! q.1).toBitVec, q.2.length) ∈
          HashTable.poolRegions SegWalk.cachePools := List.mem_map.2 ⟨q, hq, rfl⟩
      exact ⟨hbytes (hpa q hq).1 (rC _ hx), (hpa q hq).2⟩
    · obtain ⟨⟨hxnw, -, hown⟩, hold⟩ := hcp x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have hxpos : 0 < q.2.length := by
        simp only [SegWalk.cachePools, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp
      exact hs.apart_regions H hxnw hxpos (fun i hi ↦ by rw [(hpa q hq).1 i hi]; rfl) hown hold

end

end

end ProverX64V3Clmul.Execute.SegWalk
