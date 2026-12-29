module

public import ProverX64V3Clmul.Execute.WalkMem.MemCallDef
public import ProverX64V3Clmul.Execute.WalkMem.Callee.HeldPart
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.RegionsDef
public import ProverX64V3Clmul.Field.Inv.Call
public import ProverX64V3Clmul.Runtime.HoleCalls
import ProverAsm.Heavy

/-!
# Facts for a call that swaps some of the `Mem`'s blocks (x86-64)

What `Callee/Swap.lean` and `Callee/ReadsGrow.lean` take: ranges that are apart, the bytes of the module's constants and
of `bounded_dlog`'s table, the `Mem`'s blocks, and a block erased from a list of apart blocks.
-/

/-! ## The module's constants and `bounded_dlog`'s table -/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr

public section

/-- `babyTable` is sound. -/
theorem DlogProof.babyTable_inv : babyTable.Inv := by
  rw [babyTable_def]
  exact (GPow.dense_spec (by decide)).1

/-- The blocks of the table built hold bytes. -/
theorem TableBuilt.blocks_pos [Kraken.Labels] {σ : RtState}
    {d : DataMem} {g : GPowHdr} (h : TableBuilt σ d g) {b : Region} (hb : b ∈ g.blocks babyTable) :
    0 < b.2 :=
  h.1.blocks_pos DlogProof.babyTable_inv hb

namespace LogMissProof

/-- A byte of a range apart from another is not the other's. -/
theorem not_in_of_apart {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hp : InRange b m p) : ¬ InRange a n p := fun h ↦ not_inRange_of_apart' ha hb hap h hp

/-- A byte of a range is its start plus an offset below its size. -/
theorem inRange_elim {a q : BitVec 64} {n : Nat} (hq : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, hq, (Execute.WalkMem.add_sub_toNat' a q).symm⟩

/-- `FROBENIUS`' 6144 bytes are mapped. -/
theorem FrobeniusAt.mapped {d : DataMem} {a q : BitVec 64} (h : Field.Inv.FrobeniusAt d a)
    (hq : InRange a 6144 q) : (d.get? q).isSome := Runtime.mapped_byte (Field.Inv.frob_mapped h) hq

section
variable [Kraken.Labels]

/-- **A byte of the constants**: mapped, not the runtime's, off the call's stack. -/
theorem HintsConsts.solid {σ : RtState} {m : MachineData} {S : Nat} (h : HintsConsts σ m S)
    (hsnw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8)) {q : BitVec 64} (hq : ConstByte q) :
    ¬ σ.own q ∧ (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q := by
  obtain ⟨hl, hf, hfa⟩ := h
  rcases hq with ⟨l, hlm, hin⟩ | hin | hin
  · obtain ⟨hb, -, hnw, hap, hown⟩ := hl l hlm
    obtain ⟨i, hi, rfl⟩ := inRange_elim hin
    exact ⟨hown i hi, by rw [hb i (by simp [Field.Inv.spillBytes]; omega)]; rfl,
      fun hs ↦ not_in_of_apart hap hnw hsnw hs (inRange_off0 hi)⟩
  · obtain ⟨hnw, hap, hown⟩ := hfa
    obtain ⟨i, hi, he⟩ := inRange_elim hin
    exact ⟨he ▸ hown i hi, FrobeniusAt.mapped hf.1 hin, fun hs ↦ not_in_of_apart hap hnw hsnw hs hin⟩
  · obtain ⟨hm, hnw, hap, hown⟩ := hf.2.1
    obtain ⟨i, hi, rfl⟩ := inRange_elim hin
    exact ⟨hown i hi, hm i hi, fun hs ↦ not_in_of_apart hap hnw hsnw hs hin⟩

/-- The constants' bytes are none of a region `ConstsOff` names. -/
theorem ConstsOff.not_in {σ : RtState} {m : MachineData} {S : Nat} (hc : HintsConsts σ m S)
    {rs : List Region} (ho : ConstsOff rs) {r : Region} (hr : r ∈ rs) (hnw : NoWrap r.1 r.2)
    {q : BitVec 64} (hq : ConstByte q) : ¬ InRange r.1 r.2 q := by
  obtain ⟨hl, hf, hfa⟩ := hc
  rcases hq with ⟨l, hlm, hin⟩ | hin | hin
  · exact not_in_of_apart ((ho r hr).1 l hlm).symm hnw (hl l hlm).2.2.1 hin
  · exact not_in_of_apart (ho r hr).2.1.symm hnw hfa.1 hin
  · exact not_in_of_apart (ho r hr).2.2.symm hnw hf.2.1.2.1 hin

/-- `bounded_dlog`'s table, once built. -/
theorem DlogTableAt.built {σ : RtState} {d : DataMem} {tb : Option GPowHdr} (h : DlogTableAt σ d tb)
    {g : GPowHdr} (hg : tb = some g) : TableBuilt σ d g := by
  subst hg
  exact h.2.2.2.2.2

end

end LogMissProof

end

end ProverX64V3Clmul.Hints

/-! ## Ranges -/

namespace ProverX64V3Clmul.Execute.Grow

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

/-- Three groups of regions, each not wrapping, pairwise apart. -/
theorem disjoint_cons2 {x y : Region} {bs : List Region} (hx : NoWrap x.1 x.2) (hy : NoWrap y.1 y.2)
    (hbs : ∀ b ∈ bs, NoWrap b.1 b.2) (hxy : Apart x.1 x.2 y.1 y.2)
    (hxb : ∀ b ∈ bs, Apart x.1 x.2 b.1 b.2) (hyb : ∀ b ∈ bs, Apart y.1 y.2 b.1 b.2)
    (hbb : bs.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) : Disjoint (x :: y :: bs) := by
  refine ⟨fun r hr ↦ ?_, List.Pairwise.cons (fun r hr ↦ ?_) (List.Pairwise.cons hyb hbb)⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact hx
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hy
    · exact hbs r hr
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact hxy
    · exact hxb r hr

end

end ProverX64V3Clmul.Execute.Grow

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)

@[expose] public section

/-- The `Mem`'s blocks but the unwritten reads'. -/
def noRd (h : MemHdrs) (x : ProverAsm.Model.Execute.Mem GPow) : List Region :=
  h.pt.block 8 ++ pageRegs h.pg x.pages ++ ProverAsm.Runtime.HashTable.block 32 h.ctrl h.t.mask ++
    h.lv ++ h.gh.blocks x.g

end

public section

namespace E3

variable {b : BitVec 64} {N o n : Nat}

/-- A sub-range's base, in numbers. -/
theorem sub_toNat (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) :
    (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
  unfold NoWrap at hnw; exact toNat_add_of_lt (by omega)

theorem sub_noWrap (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) :
    NoWrap (b + BitVec.ofNat 64 o) n := by
  have := sub_toNat hnw hle hn
  unfold NoWrap at hnw ⊢; omega

theorem sub_apart (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) {a : BitVec 64} {k : Nat}
    (hap : Apart b N a k) : Apart (b + BitVec.ofNat 64 o) n a k := by
  have := sub_toNat hnw hle hn
  unfold Apart at hap ⊢; omega

end E3

namespace E2.Callee

/-- A region apart from itself is empty. -/
theorem not_apart_self {b : Region} (hb : 0 < b.2) (h : Apart b.1 b.2 b.1 b.2) : False := by
  unfold Apart at h; omega

/-- **Two nonempty ranges without a common byte are apart.** -/
theorem apart_of_bytes {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (hn : 0 < n) (hk : 0 < k) (h : ∀ p, InRange a n p → ¬ InRange b k p) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · exact h b (by rw [ProverX64V3Clmul.Runtime.inRange_iff ha]; omega) (by rw [ProverX64V3Clmul.Runtime.inRange_iff hb]; omega)
  · exact h a (by rw [ProverX64V3Clmul.Runtime.inRange_iff ha]; omega) (by rw [ProverX64V3Clmul.Runtime.inRange_iff hb]; omega)

variable [Kraken.Labels] {rt : Runtime} {n : Nat} {σ σ' : RtState} {m m' : MachineData}

/-- `RtPostRel` with more given to the runtime, and more that it may release. -/
theorem rtPost_mono {G G' R R' : BitVec 64 → Prop} (h : RtPostRel rt n σ σ' G R m m')
    (hG : ∀ p, G p → G' p) (hR : ∀ p, R p → R' p) : RtPostRel rt n σ σ' G' R' m m' := by
  obtain ⟨⟨hs, hk⟩, hinv, hla, hso, ho, hgs⟩ := h
  refine ⟨⟨hs, fun p hp ↦ hk p fun h ↦ hp (h.imp_right (hR p))⟩, hinv, hla, fun p hp ↦ hso p fun h ↦ hp ?_,
    fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (hG p h)))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))

end E2.Callee

/-- A byte of a range apart from another is not in the other. -/
theorem not_in_of_apart {a b p : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (h : Apart a n b n') (hp : InRange a n p) : ¬ InRange b n' p :=
  not_inRange_of_apart' ha hb h hp

/-- A byte of a mapped range is mapped. -/
theorem isSome_of_mapped' {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hp : InRange a n p) : (d.get? p).isSome := by
  have := h _ hp
  rwa [add_sub_toNat'] at this

theorem tableNew_self (tb : Option GPowHdr) : tableNew tb tb = [] := by
  cases tb <;> rfl

/-! ## The `Mem`'s blocks -/

/-- A block of the unwritten reads is one of the `Mem`'s. -/
theorem mem_blocks_rd {hm : MemHdrs} {x : Mem GPow} {r : Region} (hr : r ∈ hm.rd.block 4) : r ∈ hm.blocks x := by
  simp [MemHdrs.blocks, hr]

/-- The `Mem`'s blocks, the unwritten reads' first. -/
theorem blocks_perm_rd (h : MemHdrs) (x : ProverAsm.Model.Execute.Mem GPow) :
    List.Perm (h.blocks x) (h.rd.block 4 ++ noRd h x) := by
  unfold MemHdrs.blocks noRd
  rw [List.perm_iff_count]
  intro r
  simp only [List.count_append]
  omega

/-- **Erasing a block from a list of apart blocks** removes it, the block not empty. -/
theorem mem_erase_apart {l : List (BitVec 64 × Nat)} {a b : BitVec 64 × Nat}
    (hl : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) (ha : 0 < a.2) :
    b ∈ l.erase a ↔ b ∈ l ∧ b ≠ a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.pairwise_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head]
      constructor
      · intro hb
        refine ⟨List.mem_cons_of_mem _ hb, fun hbx ↦ ?_⟩
        subst hbx
        have := hl.1 b hb
        unfold Apart at this
        omega
      · rintro ⟨hb, hne⟩
        rcases List.mem_cons.1 hb with h | h
        · exact absurd h hne
        · exact h
    · have e : (x :: t).erase a = x :: t.erase a := by simp [hx]
      rw [e, List.mem_cons, List.mem_cons, ih hl.2]
      constructor
      · rintro (rfl | ⟨hb, hne⟩)
        · exact ⟨.inl rfl, hx⟩
        · exact ⟨.inr hb, hne⟩
      · rintro ⟨rfl | hb, hne⟩
        · exact .inl rfl
        · exact .inr ⟨hb, hne⟩

/-- Erasing a `Vec`'s block (none or one, not empty) from a list of apart blocks. -/
theorem mem_foldl_erase_block {l : List (BitVec 64 × Nat)} {h : VecHdr} {size : Nat} (hs : 0 < size)
    (hl : l.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) {b : BitVec 64 × Nat} :
    b ∈ (h.block size).foldl List.erase l ↔ b ∈ l ∧ b ∉ h.block size := by
  unfold VecHdr.block
  split_ifs with h0
  · simp
  · have hpos : 0 < size * h.cap.toNat := Nat.mul_pos hs (by
      have : h.cap.toNat ≠ 0 := fun e ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using e))
      omega)
    simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
    exact mem_erase_apart hl hpos

end

end ProverX64V3Clmul.Execute.WalkMem
