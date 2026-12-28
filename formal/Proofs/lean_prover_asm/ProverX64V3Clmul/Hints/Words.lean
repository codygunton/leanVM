module

public import ProverX64V3Clmul.Hints.Contract
public import NativeRustcX64.KeccakF.Bytes
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Runtime.OnceSlot

/-!
# Words, ranges and live blocks for `cpu::hints`' machine proofs

The contracts (`Contract.lean`) state words as the runtime's `WordAt d a n v` (a number in `n`
bytes); the symbolic executor's proofs read them as `KeccakF.WordAt d a w` (a 64-bit value's eight
bytes). This module converts between them and gives what several proofs of the module need:

- `kword_of_wordAt`, `wordAt_of_kword`: the two word forms.
- `gotAt_of_rt`: a GOT slot as `GotAt` has it, from the runtime's precondition (`GotSlots`,
  `GotOffStack`) and an area apart from the runtime's GOT slots.
- `apart_symm`, `apart_of_notIn`: ranges apart.
- `mem_erase_iff`: an erased live block, the live blocks pairwise apart, is no longer live and the
  others stay.
- `mapped_of_agree`: data memory stays data memory where memory agrees.
- `IndexAt.of_agree`, `GPowAt.of_agree`, `DlogTableAt.of_agree`: a table stays where memory agrees
  on its structure and its blocks.
- `frame_shift`: a `Frame`'s gifts moved to its writes.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints

public section

/-- Byte `i` of a little-endian word `v` of `n` bytes is digit `i` of `v`. -/
theorem get?_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {i : Nat}
    (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := by
  induction n generalizing a v i with
  | zero => omega
  | succ n ih =>
    obtain ⟨hmap, hv⟩ := h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hmap 0 (by omega))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb
    have hw : wordOf d a (n + 1) = b.toNat + 256 * wordOf d (a + 1#64) n := by
      unfold wordOf
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
        ← List.sum_map_mul_left]
      simp only [BitVec.add_zero, hb, Option.getD_some, pow_zero, mul_one]
      congr 2
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j, pow_succ]
      ring
    have hmap' : Mapped d (a + 1#64) n := fun j hj ↦ by
      have := hmap (j + 1) (by omega)
      rwa [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    cases i with
    | zero =>
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb, ← hv, hw, pow_zero,
        Nat.div_one]
      congr 1
      apply UInt8.toNat.inj
      simp
    | succ i =>
      have := ih ⟨hmap', rfl⟩ (i := i) (by omega)
      rw [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm], this, ← hv, hw, pow_succ',
        ← Nat.div_div_eq_div_mul]
      congr 3
      have := b.toNat_lt
      omega

theorem byteOf_eq' (v : BitVec 64) (i : Nat) : byteOf v i = UInt8.ofNat (v.toNat / 256 ^ i) := by
  rw [byteOf, Nat.pow_mul]

/-- **A word in the executor's form**, from the runtime's. -/
theorem kword_of_wordAt {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) :
    KeccakF.WordAt d a v := by
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [get?_of_wordAt h hi]
  simp only [List.getElem_map, List.getElem_range, byteOf_eq']

/-- **A word in the runtime's form**, from the executor's. -/
theorem wordAt_of_kword {d : DataMem} {a v : BitVec 64} (h : KeccakF.WordAt d a v) :
    WordAt d a 8 v.toNat :=
  wordAt_of_digits (by have := v.isLt; simpa using this) fun i hi ↦ by
    rw [h i (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range, byteOf_eq']

/-- A GOT slot's bytes, as `GotAt` states them, from its word. -/
theorem bytesAt_of_word {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) :
    BytesAt d a (Int.toBytes 8 v.toInt) := fun i hi ↦ by
  have hi' : i < 8 := by simpa only [Int.toBytes_length] using hi
  have hv := Sym.toBytes_setWidth v 8 i hi'
  simp only [BitVec.setWidth_eq] at hv
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hv
  rw [hv, get?_of_wordAt h hi', byteOf_eq']

theorem apart_symm {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := h.symm

/-- Ranges that do not wrap are apart when no byte of the second lies in the first. -/
theorem apart_of_notIn {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (ha : NoWrap a n) (h : ∀ i < n', ¬ InRange a n (b + BitVec.ofNat 64 i)) :
    Apart a n b n' := by
  have := b.isLt
  unfold NoWrap at ha
  unfold Apart
  by_contra hc
  rcases Nat.lt_or_ge b.toNat a.toNat with hab | hab
  · apply h (a.toNat - b.toNat) (by omega)
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega
  · apply h 0 hn'
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega

/-- **A runtime GOT slot as `GotAt` has it**, for a call with `n` bytes of stack and an area apart
from the runtime's GOT slots. -/
theorem gotAt_of_rt [Kraken.Labels] {rt : Runtime} {n : Nat} {σ : RtState} {m : MachineData}
    (h : RtPre rt n σ m) {a : BitVec 64} {len : Nat} (hlen : 0 < len) (hnw : NoWrap a len)
    (hga : GotApart a len) {l : Label} (hl : l ∈ runtimeSyms) : GotAt m n [(a, len)] [l] := by
  refine ⟨fun l' hl' ↦ ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton.mp hl']
  obtain ⟨hw, hnw', -⟩ := h.2.2.2.2.1.1 l hl
  obtain ⟨hS, htop, -⟩ := h.1
  have hsnw : NoWrap (rspOf m - BitVec.ofNat 64 n) (n + 8) := by
    unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS]
    omega
  refine ⟨bytesAt_of_word hw, hnw', apart_symm (apart_of_notIn (by omega) (by decide) hsnw
    fun i hi ↦ h.2.2.2.2.2 l hl i hi), fun a' ha' ↦ ?_⟩
  rw [List.mem_singleton.mp ha']
  exact apart_symm (apart_of_notIn hlen (by decide) hnw fun i hi ↦ hga l hl i hi)

/-- An element of a list pairwise related by `R`, `x` not related to itself: erasing `x` removes
it and keeps the rest. -/
theorem mem_erase_iff {α : Type} [DecidableEq α] {R : α → α → Prop} {l : List α} {x b : α}
    (hl : l.Pairwise R) (hx : ¬ R x x) : b ∈ l.erase x ↔ b ∈ l ∧ b ≠ x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hy : y = x
    · subst hy
      rw [List.erase_cons_head]
      have hn : y ∉ l := fun h ↦ hx (hl.1 y h)
      constructor
      · intro hb; exact ⟨List.mem_cons_of_mem _ hb, fun e ↦ hn (e ▸ hb)⟩
      · rintro ⟨hb, hne⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact absurd rfl hne
        · exact hb
    · rw [List.erase_cons_tail (by simp only [beq_iff_eq]; exact hy), List.mem_cons, List.mem_cons,
        ih hl.2]
      constructor
      · rintro (rfl | ⟨hb, hne⟩)
        · exact ⟨.inl rfl, hy⟩
        · exact ⟨.inr hb, hne⟩
      · rintro ⟨rfl | hb, hne⟩
        · exact .inl rfl
        · exact .inr ⟨hb, hne⟩

/-- Byte `o + i` of a range from `b` of more than `o + i` bytes is in it. -/
theorem inRange_off {b : BitVec 64} {n o i : Nat} (h : o + i < n) :
    InRange b n (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm b, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

theorem inRange_off0 {b : BitVec 64} {n i : Nat} (h : i < n) :
    InRange b n (b + BitVec.ofNat 64 i) := by
  have := inRange_off (b := b) (n := n) (o := 0) (i := i) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- A word inside a range where memory agrees. -/
theorem WordAt.of_agreeIn {d d' : DataMem} {b : BitVec 64} {N o n v : Nat} (h : WordAt d (b + BitVec.ofNat 64 o) n v)
    (hon : o + n ≤ N) (hag : ∀ p, InRange b N p → d'.get? p = d.get? p) :
    WordAt d' (b + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ hag _ (inRange_off (by omega))

/-- A `Vec` header where memory agrees on its 24 bytes. -/
theorem VecHdrAt.of_agree {d d' : DataMem} {a : BitVec 64} {v : VecHdr} {len : Nat}
    (h : VecHdrAt d a v len) (hag : ∀ p, InRange a 24 p → d'.get? p = d.get? p) :
    VecHdrAt d' a v len := by
  obtain ⟨h0, h8, h16, hl⟩ := h
  have e0 : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  refine ⟨?_, WordAt.of_agreeIn (o := 8) h8 (by decide) hag,
    WordAt.of_agreeIn (o := 16) h16 (by decide) hag, hl⟩
  rw [e0] at h0 ⊢
  exact WordAt.of_agreeIn h0 (by decide) hag

/-- A byte of a range inside a larger one. -/
theorem inRange_sub {a p : BitVec 64} {o N M : Nat} (h : o + N ≤ M)
    (hp : InRange (a + BitVec.ofNat 64 o) N p) : InRange a M p := by
  have := inRange_off (b := a) (n := M) (o := o) (i := (p - (a + BitVec.ofNat 64 o)).toNat)
    (by unfold InRange at hp; omega)
  rwa [show a + BitVec.ofNat 64 o + BitVec.ofNat 64 (p - (a + BitVec.ofNat 64 o)).toNat = p by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega] at this

theorem InRegions.of_mem {rs : List Region} {r : Region} (hr : r ∈ rs) {p : BitVec 64}
    (h : InRange r.1 r.2 p) : InRegions rs p := ⟨r, hr, h⟩

/-- **An `Index` stays** where memory agrees on its 56 bytes and its blocks. -/
theorem IndexAt.of_agree {d d' : DataMem} {a : BitVec 64} {hd : IndexHdr} {t : Index}
    (h : IndexAt d a hd t)
    (hag : ∀ p, InRange a indexBytes p ∨ InRegions (hd.blocks t.slots.size) p →
      d'.get? p = d.get? p) : IndexAt d' a hd t := by
  obtain ⟨hs, ht, hl, hsl, hts, htb⟩ := h
  have hA : ∀ p, InRange a indexBytes p → d'.get? p = d.get? p := fun p hp ↦ hag p (.inl hp)
  refine ⟨VecHdrAt.of_agree hs fun p hp ↦ hA p ?_, ?_, WordAt.of_agreeIn (o := 48) hl (by decide) hA,
    fun i hi ↦ ?_, hts, fun i hi ↦ ?_⟩
  · unfold InRange at hp ⊢; simp only [indexBytes]; omega
  · exact VecHdrAt.of_agree ht fun p hp ↦ hA p (inRange_sub (o := 24) (by decide) hp)
  · obtain ⟨h1, h2⟩ := hsl i hi
    have hreg : ∀ j, j < 12 → InRegions (hd.blocks t.slots.size)
        (hd.slots + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) := fun j hj ↦
      InRegions.of_mem (r := (hd.slots, 16 * t.slots.size)) (by simp [IndexHdr.blocks])
        (inRange_off (by omega))
    refine ⟨h1.of_agree fun j hj ↦ hag _ (.inr (hreg j (by omega))),
      h2.of_agree fun j hj ↦ ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ (.inr (hreg (8 + j) (by omega)))
  · simp only [Array.length_toList] at hi
    rw [← htb i (by simpa using hi)]
    exact hag _ (.inr (InRegions.of_mem (r := (hd.tags, t.slots.size)) (by simp [IndexHdr.blocks])
      (inRange_off0 (by omega))))

/-- **A `GPow` stays** where memory agrees on its 648 bytes and its blocks. -/
theorem GPowAt.of_agree {d d' : DataMem} {a : BitVec 64} {hd : GPowHdr} {t : GPow}
    (h : GPowAt d a hd t)
    (hag : ∀ p, InRange a gpowBytes p ∨ InRegions (hd.blocks t) p → d'.get? p = d.get? p) :
    GPowAt d' a hd t := by
  obtain ⟨hv, hc, hs, hi, hco, hf, hfw⟩ := h
  have hA : ∀ p, InRange a gpowBytes p → d'.get? p = d.get? p := fun p hp ↦ hag p (.inl hp)
  have hsub : ∀ (o : Nat) (p : BitVec 64) (N : Nat), o + N ≤ gpowBytes →
      InRange (a + BitVec.ofNat 64 o) N p → InRange a gpowBytes p := fun o p N hN hp ↦
    inRange_sub hN hp
  refine ⟨VecHdrAt.of_agree hv fun p hp ↦ hA p (by unfold InRange at hp ⊢; simp only [gpowBytes]; omega), hc, fun j hj ↦ ?_,
    IndexAt.of_agree hi fun p hp ↦ ?_, IndexAt.of_agree hco fun p hp ↦ ?_, hf, fun i hi ↦ ?_⟩
  · have hlc := hv.2.2.2
    simp only at hlc
    exact (hs j hj).of_agree fun i hi ↦ hag _ (.inr (InRegions.of_mem
      (r := (hd.strides, 8 * hd.cap.toNat)) (by simp [GPowHdr.blocks]) (inRange_off (by omega))))
  · rcases hp with hp | hp
    · exact hA p (hsub indexOff p indexBytes (by decide) hp)
    · exact hag p (.inr (by
        obtain ⟨r, hr, h⟩ := hp
        exact ⟨r, by simp [GPowHdr.blocks, hr], h⟩))
  · rcases hp with hp | hp
    · exact hA p (hsub coarseOff p indexBytes (by decide) hp)
    · exact hag p (.inr (by
        obtain ⟨r, hr, h⟩ := hp
        exact ⟨r, by simp [GPowHdr.blocks, hr], h⟩))
  · have hi' : i < 64 := hf ▸ hi
    exact WordAt.of_agreeIn (hfw i hi) (by simp only [gpowBytes, firstOff]; omega) hA

/-- An executor's word where memory agrees on its 8 bytes. -/
theorem kword_of_agree {d d' : DataMem} {a w : BitVec 64} (h : KeccakF.WordAt d a w)
    (hag : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    KeccakF.WordAt d' a w := fun i hi ↦ by
  rw [hag i (by simpa using hi)]; exact h i hi

theorem BytesAt.of_agree {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hag : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi ↦ by rw [hag i hi]; exact h i hi

/-- A constant area stays apart from a stack inside the one it was apart from. -/
theorem ConstArea.of_stack [Kraken.Labels] {σ : RtState} {m m' : MachineData} {n n' : Nat}
    {a : BitVec 64} {len : Nat} (h : ConstArea σ m n a len) (hn : n ≤ (rspOf m).toNat)
    (hn' : n' ≤ (rspOf m').toNat) (h1 : (rspOf m).toNat - n ≤ (rspOf m').toNat - n')
    (h2 : (rspOf m').toNat ≤ (rspOf m).toNat) : ConstArea σ m' n' a len := by
  obtain ⟨hnw, hap, hown⟩ := h
  refine ⟨hnw, ?_, hown⟩
  unfold Apart at *
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hn] at hap
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hn']
  omega

/-- A byte of the module's constants. -/
@[expose] def ConstByte [Kraken.Labels] (p : BitVec 64) : Prop :=
  (∃ l ∈ lookupLabels, InRange (addrOf l) 16 p) ∨ InRange (addrOf Field.Inv.frobLabel) 6144 p ∨ InRange errnoSlot 8 p

/-- `n` bytes stay data memory where memory agrees on them. -/
theorem mapped_of_agree {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hag : ∀ p, InRange a n p → d'.get? p = d.get? p) : Mapped d' a n :=
  fun i hi ↦ by rw [hag _ (inRange_off0 hi)]; exact h i hi

/-- **The constants stay** where memory agrees on them, for a stack inside the one they were apart from. -/
theorem HintsConsts.of_agree [Kraken.Labels] {σ : RtState} {m m' : MachineData} {n n' : Nat}
    (h : HintsConsts σ m n) (hag : ∀ p, ConstByte p → m'.dmem.get? p = m.dmem.get? p)
    (hn : n ≤ (rspOf m).toNat) (hn' : n' ≤ (rspOf m').toNat)
    (h1 : (rspOf m).toNat - n ≤ (rspOf m').toNat - n') (h2 : (rspOf m').toNat ≤ (rspOf m).toNat) :
    HintsConsts σ m' n' := by
  obtain ⟨hl, ⟨hf, he, het⟩, hfa⟩ := h
  refine ⟨fun l hlm ↦ ?_, ⟨fun j hj i hi ↦ ?_, ⟨mapped_of_agree he.1 fun p hp ↦ hag p (.inr (.inr hp)),
    he.2.of_stack hn hn' h1 h2⟩, het⟩, hfa.of_stack hn hn' h1 h2⟩
  · obtain ⟨hb, hal, hca⟩ := hl l hlm
    exact ⟨BytesAt.of_agree hb fun i hi ↦ hag _ (.inl ⟨l, hlm, inRange_off0 (by simpa [Field.Inv.spillBytes] using hi)⟩),
      hal, hca.of_stack hn hn' h1 h2⟩
  · refine kword_of_agree (hf j hj i hi) fun t ht ↦ hag _ (.inr (.inl ?_))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (by omega)

/-- **`bounded_dlog`'s table stays** where memory agrees on `TABLE` and its blocks. -/
theorem DlogTableAt.of_agree [Kraken.Labels] {σ : RtState} {d d' : DataMem} {tb : Option GPowHdr}
    (h : DlogTableAt σ d tb) (hag : ∀ p, TableMem tb p → d'.get? p = d.get? p) :
    DlogTableAt σ d' tb := by
  obtain ⟨hmap, hnw, hown, hgot, hw⟩ := h
  have hT : ∀ p, InRange (addrOf tableLabel) tableBytes p → d'.get? p = d.get? p :=
    fun p hp ↦ hag p (.inl hp)
  refine ⟨mapped_of_agree hmap hT, hnw, hown, hgot, ?_⟩
  cases tb with
  | none => exact WordAt.of_agreeIn hw (by decide) hT
  | some g =>
    obtain ⟨hw0, hg, hgi, hbl, hdj⟩ := hw
    refine ⟨WordAt.of_agreeIn hw0 (by decide) hT, hg.of_agree fun p hp ↦ ?_,
      WordAt.of_agreeIn hgi (by decide) hT,
      fun b hb ↦ ⟨(hbl b hb).1, mapped_of_agree (hbl b hb).2.1 fun p hp ↦ hag p (.inr ⟨g, rfl, b, hb, hp⟩),
        (hbl b hb).2.2⟩, hdj⟩
    rcases hp with hp | hp
    · exact hT p (by unfold InRange at hp ⊢; simp only [gpowBytes, tableBytes] at hp ⊢; omega)
    · exact hag p (.inr ⟨g, rfl, hp⟩)

/-- A `Frame` whose gifts move to the writes `W'` (bytes the runtime does not own after it, still mapped:
the `Frame` lets a gift go) or to the gifts `G'`. -/
theorem frame_shift [Kraken.Labels] {rt : Runtime} {σ σ' : RtState}
    {W G W' G' : BitVec 64 → Prop} {m m' : MachineData} (h : KeccakGkr.Frame rt σ σ' W G m m')
    (hW : ∀ p, W p → W' p) (hG : ∀ p, G p → (¬ σ'.own p ∧ W' p ∧ ((m.dmem.get? p).isSome → (m'.dmem.get? p).isSome)) ∨ G' p) :
    KeccakGkr.Frame rt σ σ' W' G' m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨fun p hp hm ↦ ?_, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · by_cases hg : G p
    · rcases hG p hg with ⟨-, -, h⟩ | h
      · exact h hm
      · exact absurd (.inr h) hp
    · exact hk p (fun h ↦ h.elim (fun h ↦ hp (.inl h)) hg) hm
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (hW p h))
    · rcases hG p h with ⟨-, h, -⟩ | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases hG p h with ⟨h', -⟩ | h
      · exact absurd hp h'
      · exact .inr (.inr h)

/-- The blocks of a sound `GPow` hold bytes: the strides' capacity is not zero, and both indices'
slot counts are powers of two. -/
theorem GPowAt.blocks_pos {d : DataMem} {a : BitVec 64} {h : GPowHdr} {t : GPow}
    (hg : GPowAt d a h t) (hinv : t.Inv) {b : Region} (hb : b ∈ h.blocks t) : 0 < b.2 := by
  obtain ⟨e, -, hn⟩ := hinv.index_wf.pow
  obtain ⟨e', -, hn'⟩ := hinv.coarse_wf.pow
  have p1 : 0 < 2 ^ e := Nat.two_pow_pos e
  have p2 : 0 < 2 ^ e' := Nat.two_pow_pos e'
  have hc : h.cap.toNat ≠ 0 := fun h0 ↦ hg.2.1 (BitVec.eq_of_toNat_eq (by simpa using h0))
  simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp only [hn, hn'] <;> omega

end

end ProverX64V3Clmul.Hints
