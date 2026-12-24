module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Hints.Dlog.Ends

/-!
# The `Mem`'s regions around a call on its g-power table (x86-64)

A call on the `Mem`'s g-power table (`GPow::log_miss`, `GPow::extend`, `heap_base::<Mem>`) changes
the table's 648 bytes at `ma + 48` and its blocks. What the bridges (`E2/Callee/Bridge.lean`) need
of the other regions:

- `MemHdrs.base`: the `Mem`'s blocks but the table's, so that `hm.blocks x = hm.base x ++ hm.gh.blocks x.g`;
- `handed_apart`: a block a call handed out is apart from a region of bytes it could not take;
- `Moved.apart`, `offTable_step`: the table's new blocks, and `TABLE`'s, apart from such a region;
- `MemHeld.gpow_off`: the bytes of the `Mem`'s other regions are not the table's.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_off not_both_off)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- A `Mem`'s blocks but its g-power table's. -/
def _root_.ProverX64V3Clmul.Execute.WalkMem.MemHdrs.base (h : MemHdrs) (x : Mem GPow) :
    List Region :=
  h.pt.block 8 ++ pageRegs h.pg x.pages ++ ProverAsm.Runtime.HashTable.block 32 h.ctrl h.t.mask ++
    h.lv ++ h.rd.block 4

/-- The g-power table's 648 bytes in the `Mem` at `ma`. -/
abbrev gpowReg (ma : BitVec 64) : Region := (ma + 48#64, gpowBytes)

end

public section

theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHdrs.blocks_eq (h : MemHdrs) (x : Mem GPow) :
    h.blocks x = h.base x ++ h.gh.blocks x.g := rfl

/-- A region apart from itself is empty. -/
theorem not_apart_self {b : Region} (hb : 0 < b.2) (h : Apart b.1 b.2 b.1 b.2) : False := by
  unfold Apart at h; omega

/-- The byte at offset `i < n` of a range. -/
theorem inRange_add_ofNat {a : BitVec 64} {n i : Nat} (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  show (a + BitVec.ofNat 64 i - a).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- **Two nonempty ranges without a common byte are apart.** -/
theorem apart_of_bytes {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (hn : 0 < n) (hk : 0 < k) (h : ∀ p, InRange a n p → ¬ InRange b k p) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · exact h b (by rw [ProverX64V3Clmul.Runtime.inRange_iff ha]; omega) (by rw [ProverX64V3Clmul.Runtime.inRange_iff hb]; omega)
  · exact h a (by rw [ProverX64V3Clmul.Runtime.inRange_iff ha]; omega) (by rw [ProverX64V3Clmul.Runtime.inRange_iff hb]; omega)

section
variable {n : Nat} {σ σ' : RtState} {m m' : MachineData}

/-- **A handed-out block is apart from bytes it could not take**: bytes the runtime did not own,
mapped, not in `G`. -/
theorem handed_apart {G : BitVec 64 → Prop} {b : Region} (hh : Handed n σ σ' G m m' b.1 b.2)
    (hb : 0 < b.2) {a : BitVec 64} {k : Nat} (ha : NoWrap a k) (hk : 0 < k)
    (hok : ∀ p, InRange a k p → ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ G p) :
    Apart b.1 b.2 a k :=
  apart_of_bytes hh.2.1 ha hb hk fun p hp hpa ↦ by
    obtain ⟨h1, h2, h3⟩ := hok p hpa
    have hq := (hh.2.2 _ hp).1
    rw [add_sub_toNat'] at hq
    rcases hq with h | h | h
    · exact h1 h
    · exact not_isNone_of_isSome h2 h
    · exact h3 h

/-- A handed-out block widens to a larger gift. -/
theorem _root_.ProverAsm.Runtime.Handed.mono {G G' : BitVec 64 → Prop} {a : BitVec 64} {k : Nat}
    (hh : Handed n σ σ' G m m' a k) (hG : ∀ p, G p → G' p) : Handed n σ σ' G' m m' a k :=
  ⟨hh.1, hh.2.1, fun i hi ↦ ⟨(hh.2.2 i hi).1.imp_right (Or.imp_right (hG _)), (hh.2.2 i hi).2⟩⟩

/-- **A moved block is apart from bytes it could not take**: bytes apart from the old blocks, the
runtime's in none, mapped. -/
theorem _root_.ProverAsm.Statement.TranscriptTier.Moved.apart {old new : List Region} (hmv : Moved n σ σ' m m' old new) {b : Region}
    (hb : b ∈ new) (hbp : 0 < b.2) {a : BitVec 64} {k : Nat} (ha : NoWrap a k) (hk : 0 < k)
    (hold : ∀ b0 ∈ old, Apart b0.1 b0.2 a k) (hnw : ∀ b0 ∈ old, NoWrap b0.1 b0.2)
    (hok : ∀ p, InRange a k p → ¬ σ.own p ∧ (m.dmem.get? p).isSome) : Apart b.1 b.2 a k := by
  rcases hmv with he | hall
  · exact hold b (he ▸ hb)
  · refine handed_apart (hall b hb) hbp ha hk fun p hp ↦ ⟨(hok p hp).1, (hok p hp).2, ?_⟩
    rintro ⟨b0, hb0, hp0⟩
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (hnw b0 hb0) ha (hold b0 hb0) hp0 hp

/-- **A byte off `TABLE`'s memory stays off it** across a call that may build the table: a byte
the runtime did not own, mapped, is in no block the call handed out. -/
theorem tableMem_step [Kraken.Labels] {tb tb' : Option GPowHdr} (hstep : TableStep tb tb')
    (hhand : HandedAll n σ σ' m m' (tableNew tb tb')) {p : BitVec 64} (hown : ¬ σ.own p)
    (hmap : (m.dmem.get? p).isSome) (hold : ¬ TableMem tb p) : ¬ TableMem tb' p := by
  rintro (h | ⟨g, hg, b, hbm, hbin⟩)
  · exact hold (.inl h)
  · subst hg
    cases tb with
    | some g0 =>
      have e := Option.some.inj (hstep rfl)
      subst e
      exact hold (.inr ⟨_, rfl, b, hbm, hbin⟩)
    | none =>
      have hq := ((hhand b hbm).2.2 _ hbin).1
      rw [add_sub_toNat'] at hq
      rcases hq with h | h | h
      · exact hown h
      · exact not_isNone_of_isSome hmap h
      · exact h

/-- **`TABLE` and its blocks after a call that may build them**, apart from a region of bytes the
runtime did not own and mapped, which was apart from them before. -/
theorem offTable_step [Kraken.Labels] {tb tb' : Option GPowHdr} {d' : DataMem}
    (hstep : TableStep tb tb') (hhand : HandedAll n σ σ' m m' (tableNew tb tb'))
    (htab : DlogTableAt σ' d' tb') {a : BitVec 64} {k : Nat} (ha : NoWrap a k) (hk : 0 < k)
    (hok : ∀ p, InRange a k p → ¬ σ.own p ∧ (m.dmem.get? p).isSome) (hold : OffTable tb [(a, k)]) :
    OffTable tb' [(a, k)] := by
  intro r hr
  rw [List.mem_singleton] at hr
  subst hr
  obtain ⟨hT, hB⟩ := hold _ List.mem_cons_self
  refine ⟨hT, fun g hg b hb ↦ ?_⟩
  cases tb with
  | some g0 =>
    have e : tb' = some g0 := hstep rfl
    rw [e] at hg
    have e' := Option.some.inj hg
    subst e'
    exact hB _ rfl b hb
  | none =>
    subst hg
    have hbuilt : TableBuilt σ' d' g := htab.2.2.2.2.2
    exact (handed_apart (hhand b hb) (hbuilt.blocks_pos hb) ha hk fun p hp ↦
      ⟨(hok p hp).1, (hok p hp).2, id⟩).symm

end

/-! ## The `Mem`'s regions but the table -/

section
variable [Kraken.Labels] {σ : RtState} {d : DataMem} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr}

omit [Kraken.Labels] in
theorem mem_blocks_base {r : Region} (hr : r ∈ hm.base x) : r ∈ hm.blocks x :=
  List.mem_append_left _ hr

/-- The table's 648 bytes lie in the `Mem`'s. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.gpow_sub (H : MemHeld σ d ma hm x tb) {p : BitVec 64}
    (hp : InRange (ma + 48#64) gpowBytes p) : InRange ma memBytes p :=
  inRange_of_off (o := 48) (k := gpowBytes) ((show NoWrap ma memBytes from H.disj.1 _ List.mem_cons_self)) (by decide) hp

/-- A region apart from the `Mem`'s bytes is apart from the table's. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.gpow_apart (H : MemHeld σ d ma hm x tb) {a : BitVec 64} {k : Nat}
    (h : Apart ma memBytes a k) : Apart (ma + 48#64) gpowBytes a k :=
  E3.sub_apart (o := 48) (n := gpowBytes) ((show NoWrap ma memBytes from H.disj.1 _ List.mem_cons_self)) (by decide) (by decide) h

/-- The `Mem`'s regions are apart from the table's blocks, but those blocks. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.base_gh (H : MemHeld σ d ma hm x tb) {r : Region}
    (hr : r ∈ (ma, memBytes) :: hm.base x) : ∀ b ∈ hm.gh.blocks x.g, Apart b.1 b.2 r.1 r.2 := by
  intro b hb
  have hD := H.disj.2
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ((List.pairwise_cons.1 hD).1 b (mem_blocks_gh hb)).symm
  · have hP : (hm.base x ++ hm.gh.blocks x.g).Pairwise fun a b : Region ↦ Apart a.1 a.2 b.1 b.2 :=
      (List.pairwise_cons.1 hD).2
    exact ((List.pairwise_append.1 hP).2.2 r hr b hb).symm

/-- A block of the `Mem` but the table's is not one of the table's. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.base_not_gh (H : MemHeld σ d ma hm x tb) {r : Region} (hr : r ∈ hm.base x) :
    r ∉ hm.gh.blocks x.g := fun hg ↦
  not_apart_self (H.pos r (mem_blocks_base hr)) (H.base_gh (List.mem_cons_of_mem _ hr) r hg)

/-- **A byte of a region apart from the `Mem`'s and from the table's blocks** is not the table's. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.gpow_off (H : MemHeld σ d ma hm x tb) {a : BitVec 64} {k : Nat} (ha : NoWrap a k)
    (hM : Apart ma memBytes a k) (hB : ∀ b ∈ hm.gh.blocks x.g, Apart b.1 b.2 a k) {p : BitVec 64}
    (hp : InRange a k p) : ¬ InRange (ma + 48#64) gpowBytes p ∧
      ¬ InRegions (hm.gh.blocks x.g) p := by
  have hnwM : NoWrap ma memBytes := (show NoWrap ma memBytes from H.disj.1 _ List.mem_cons_self)
  refine ⟨fun hg ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwM ha hM (H.gpow_sub hg) hp,
    fun ⟨b, hb, hpb⟩ ↦ ?_⟩
  exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart'
    (H.disj.1 b (List.mem_cons_of_mem _ (mem_blocks_gh hb))) ha (hB b hb) hpb hp

/-- A byte of the `Mem`'s bytes off the table's 648 (below `48` or from `696`) is not the table's. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.struct_off (H : MemHeld σ d ma hm x tb) {i : Nat} (hi : i < memBytes)
    (hio : i < 48 ∨ 696 ≤ i) : ¬ InRange (ma + 48#64) gpowBytes (ma + BitVec.ofNat 64 i) ∧
      ¬ InRegions (hm.gh.blocks x.g) (ma + BitVec.ofNat 64 i) := by
  have hnwM : NoWrap ma memBytes := (show NoWrap ma memBytes from H.disj.1 _ List.mem_cons_self)
  have hin : InRange ma memBytes (ma + BitVec.ofNat 64 i) := inRange_add_ofNat hi
  refine ⟨not_both_off (o := i) (k := 1) (o' := 48) (k' := gpowBytes) hnwM (by omega)
    (by decide) (by unfold gpowBytes; omega) (by simp [InRange]), fun ⟨b, hb, hpb⟩ ↦ ?_⟩
  exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart'
    (H.disj.1 b (List.mem_cons_of_mem _ (mem_blocks_gh hb))) hnwM
    (H.base_gh List.mem_cons_self b hb) hpb hin

/-- **A byte of the `Mem`'s representation is not in `TABLE`'s memory.** -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.foot_offTable (H : MemHeld σ d ma hm x tb) {p : BitVec 64}
    (hp : memFoot ma hm x p) : ¬ TableMem tb p := by
  have ht := H.table
  have offT : ∀ {a : BitVec 64} {k : Nat}, NoWrap a k → InRange a k p → OffTable tb [(a, k)] →
      ¬ TableMem tb p := fun hnw hp' hoff ↦ by
    obtain ⟨hT, hB⟩ := hoff _ List.mem_cons_self
    rintro (hpr | ⟨g, rfl, b, hb, hpb⟩)
    · exact not_in_of_apart hnw ht.2.1 hT hp' hpr
    · exact not_in_of_apart hnw (ht.2.2.2.2.2.2.2.1 b hb).2.2 (hB g rfl b hb) hp' hpb
  rcases hp with ⟨r, hr, hpr⟩ | ⟨h0, hpr⟩
  · exact offT (H.disj.1 r hr) hpr fun r' hr' ↦ by
      rw [List.mem_singleton] at hr'
      subst hr'
      exact H.offTable r hr
  · obtain ⟨hw1, hw2⟩ := links_words H.full
    obtain ⟨hnwc, -⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
    exact offT hnwc hpr (H.empty.2 h0)

end

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
