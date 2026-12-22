module

public import ProverX64V3Clmul.PlanNew.Job
public import ProverAsm.Runtime.Bytes

/-!
# `Plan::new`'s job: facts on parts in memory (x86-64)

- `PartAt.congr`: a part in memory reads only the slot's first 49 bytes, its two buffers and its
  names' strings (`PartReads`); memory that agrees there holds it too.
- `PartAt.part_eq`: a slot holds at most one part.
- `hdrAt_eq`: a `Vec`'s header in memory reads back.
- `copyRegions`: memory `d` with the regions `rs` copied from `src` (`get?_copyRegions_in`,
  `get?_copyRegions_out`), the witness of a claim's effect.
- `mem_planHeap`: the job's heap is the written slots' buffers.
-/

namespace ProverX64V3Clmul.PlanNew

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Model.Execute

public section

/-! ## Addresses -/

/-- The byte at offset `o + i` of the `n` bytes from `a`. -/
theorem inRange_add_add {a : BitVec 64} {o i n : Nat} (h : o + i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_assoc, BitVec.add_sub_cancel_left, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- The byte at offset `i` of the `n` bytes from `a`. -/
theorem inRange_add {a : BitVec 64} {i n : Nat} (h : i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  have := inRange_add_add (a := a) (o := 0) (i := i) (by omega) hn
  rwa [BitVec.ofNat_zero, BitVec.add_zero] at this

/-- A `BitVec` is the `ofNat` of its value. -/
theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `p` is `a` plus its offset from `a`. -/
theorem eq_add_sub (a p : BitVec 64) : p = a + BitVec.ofNat 64 (p - a).toNat := by
  rw [ofNat_toNat', BitVec.add_comm, BitVec.sub_add_cancel]

/-! ## A `Vec`'s header -/

/-- A `Vec`'s header in memory reads back as itself. -/
theorem hdrAt_eq {d : DataMem} {a : BitVec 64} {h : VecHdr} {len : Nat} (hv : VecHdrAt d a h len) :
    TEnv.hdrAt d a = h := by
  unfold TEnv.hdrAt
  rw [hv.1.2, hv.2.1.2, ofNat_toNat', ofNat_toNat']

/-- Two headers in memory at the same address are the same. -/
theorem vecHdr_eq {d : DataMem} {a : BitVec 64} {h h' : VecHdr} {len len' : Nat}
    (hv : VecHdrAt d a h len) (hv' : VecHdrAt d a h' len') : h = h' ∧ len = len' := by
  refine ⟨by rw [← hdrAt_eq hv, ← hdrAt_eq hv'], ?_⟩
  rw [← hv.2.2.1.2, ← hv'.2.2.1.2]

/-! ## The bytes a part reads -/

/-- The bytes `PartAt d a hn hi np p` reads: the slot's first 49, the two buffers and the names'
strings. -/
def PartReads (a : BitVec 64) (hn hi : VecHdr) (np : Nat → BitVec 64)
    (p : List (String × Nat) × List Nat × Bool) (q : BitVec 64) : Prop :=
  InRange a 49 q ∨ InRegions (partBlocks hn hi) q ∨
    ∃ i, ∃ hk : i < p.1.length, ∃ b < (nameBytes p.1[i].1).length, q = np i + BitVec.ofNat 64 b

/-- A byte of the slot's header words. -/
private theorem reads_hdr {a : BitVec 64} {hn hi : VecHdr} {np : Nat → BitVec 64}
    {p : List (String × Nat) × List Nat × Bool} {o j : Nat} (h : o + j < 49) :
    PartReads a hn hi np p (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
  .inl (inRange_add_add h (by decide))

/-- A byte of element `i` (of `size` bytes, at offset `o + j` in it) of a buffer of `len ≤ cap`
elements. -/
private theorem inRegions_block {h : VecHdr} {size len i o j : Nat} (hl : len ≤ h.cap.toNat)
    (hi : i < len) (hoj : o + j < size) (hnw : ∀ b ∈ h.block size, NoWrap b.1 b.2) :
    InRegions (h.block size) (h.ptr + BitVec.ofNat 64 (size * i + o) + BitVec.ofNat 64 j) := by
  have hc : h.cap ≠ 0 := fun hc ↦ by rw [hc] at hl; simp at hl; omega
  have hb : h.block size = [(h.ptr, size * h.cap.toNat)] := by simp [VecHdr.block, hc]
  rw [hb] at hnw ⊢
  have hnw' := hnw _ (List.mem_singleton_self _)
  unfold NoWrap at hnw'
  refine ⟨_, List.mem_singleton_self _, inRange_add_add ?_ (by omega)⟩
  have : size * i + size ≤ size * h.cap.toNat := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- **A part reads only `PartReads`**: memory that agrees with `d` there holds the same part. -/
theorem PartAt.congr {d d' : DataMem} {a : BitVec 64} {hn hi : VecHdr} {np : Nat → BitVec 64}
    {p : List (String × Nat) × List Nat × Bool} (h : PartAt d a hn hi np p)
    (hnw : ∀ b ∈ partBlocks hn hi, NoWrap b.1 b.2)
    (he : ∀ q, PartReads a hn hi np p q → d'.get? q = d.get? q) : PartAt d' a hn hi np p := by
  have hnwN : ∀ b ∈ hn.block 24, NoWrap b.1 b.2 := fun b hb ↦ hnw b (List.mem_append_left _ hb)
  have hnwI : ∀ b ∈ hi.block 4, NoWrap b.1 b.2 := fun b hb ↦ hnw b (List.mem_append_right _ hb)
  -- A word of the slot's header, at offset `o`.
  have hw : ∀ o v, o + 8 ≤ 49 → WordAt d (a + BitVec.ofNat 64 o) 8 v →
      WordAt d' (a + BitVec.ofNat 64 o) 8 v := fun o v ho hv ↦
    hv.of_agree fun j hj ↦ he _ (reads_hdr (by omega))
  obtain ⟨⟨⟨hc, hp, hl, hle⟩, hstr⟩, ⟨ic, ip, il, ile⟩, hid, hpr⟩ := h
  have hc' : WordAt d (a + BitVec.ofNat 64 0) 8 hn.cap.toNat := by
    rwa [BitVec.ofNat_zero, BitVec.add_zero]
  refine ⟨⟨⟨?_, hw 8 _ (by decide) hp, hw 16 _ (by decide) hl, hle⟩, fun i hk ↦ ?_⟩,
    ⟨?_, ?_, ?_, ile⟩, fun k hk ↦ ?_, ?_⟩
  · have := hw 0 _ (by decide) hc'
    rwa [BitVec.ofNat_zero, BitVec.add_zero] at this
  · obtain ⟨h0, h8, h16, hb⟩ := hstr i hk
    have hl' : (p.1).length ≤ hn.cap.toNat := hle
    have hent : ∀ o v, o + 8 ≤ 24 → WordAt d (hn.ptr + BitVec.ofNat 64 (24 * i + o)) 8 v →
        WordAt d' (hn.ptr + BitVec.ofNat 64 (24 * i + o)) 8 v := fun o v ho hv ↦
      hv.of_agree fun j hj ↦ he _ (.inr (by
        obtain ⟨r, hr, hq⟩ := inRegions_block (size := 24) hl' hk (by omega) hnwN
        exact ⟨r, List.mem_append_left _ hr, hq⟩))
    refine ⟨?_, hent 8 _ (by decide) h8, hent 16 _ (by decide) h16, fun b hb' ↦ ?_⟩
    · have := hent 0 _ (by decide) (by rwa [Nat.add_zero])
      rwa [Nat.add_zero] at this
    · rw [he _ (.inr (.inr ⟨i, hk, b, hb', rfl⟩))]; exact hb b hb'
  · exact ic.of_agree fun j hj ↦ he _ (reads_hdr (o := 24) (by omega))
  · have : a + 24#64 + 8#64 = a + BitVec.ofNat 64 32 := by rw [BitVec.add_assoc]; rfl
    rw [this] at ip ⊢
    exact ip.of_agree fun j hj ↦ he _ (reads_hdr (o := 32) (by omega))
  · have : a + 24#64 + 16#64 = a + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
    rw [this] at il ⊢
    exact il.of_agree fun j hj ↦ he _ (reads_hdr (o := 40) (by omega))
  · have hk' := hid k hk
    have : hi.ptr + BitVec.ofNat 64 (4 * k) = hi.ptr + BitVec.ofNat 64 (4 * k + 0) := by
      rw [Nat.add_zero]
    rw [this] at hk' ⊢
    exact hk'.of_agree fun j hj ↦ he _ (.inr (by
      obtain ⟨r, hr, hq⟩ := inRegions_block (size := 4) ile hk (by omega) hnwI
      exact ⟨r, List.mem_append_right _ hr, hq⟩))
  · have : a + 48#64 = a + BitVec.ofNat 64 48 + BitVec.ofNat 64 0 := by
      rw [BitVec.ofNat_zero, BitVec.add_zero]; rfl
    rw [this] at hpr ⊢
    rw [he _ (reads_hdr (by decide))]; exact hpr

/-! ## A slot holds one part -/

/-- A name's bytes determine it. -/
theorem nameBytes_inj {s t : String} (h : nameBytes s = nameBytes t) : s = t := by
  apply String.toByteArray_inj.1
  apply ByteArray.ext
  apply Array.toList_inj.1
  simpa [nameBytes] using h

/-- Two words at one address hold one value. -/
theorem WordAt.val_eq {d : DataMem} {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v)
    (h' : WordAt d a n v') : v = v' := h.2.symm.trans h'.2

/-- Two byte lists of one length at one address are the same. -/
theorem BytesAt.eq {d : DataMem} {a : BitVec 64} {bs bs' : List UInt8} (h : BytesAt d a bs)
    (h' : BytesAt d a bs') (hl : bs.length = bs'.length) : bs = bs' :=
  List.ext_getElem hl fun i h1 h2 ↦ Option.some.inj ((h i h1).symm.trans (h' i h2))

/-- **A slot holds at most one part.** -/
theorem PartAt.part_eq {d : DataMem} {a : BitVec 64} {hn hi hn' hi' : VecHdr}
    {np np' : Nat → BitVec 64} {p p' : List (String × Nat) × List Nat × Bool}
    (h : PartAt d a hn hi np p) (h' : PartAt d a hn' hi' np' p') : p = p' := by
  obtain ⟨hnh, hnl⟩ := vecHdr_eq h.names.hdr h'.names.hdr
  obtain ⟨hih, hil⟩ := vecHdr_eq h.ids h'.ids
  subst hnh hih
  obtain ⟨n, ids, pr⟩ := p
  obtain ⟨n', ids', pr'⟩ := p'
  simp only at hnl hil
  have hnames : n = n' := by
    refine List.ext_getElem hnl fun i h1 h2 ↦ ?_
    obtain ⟨e0, e8, e16, eb⟩ := h.names.str i h1
    obtain ⟨e0', e8', e16', eb'⟩ := h'.names.str i h2
    have hnp : np i = np' i := BitVec.eq_of_toNat_eq (e0.val_eq e0')
    have hlen := e8.val_eq e8'
    rw [hnp] at eb
    exact Prod.ext (nameBytes_inj (eb.eq eb' hlen)) (e16.val_eq e16')
  have hids : ids = ids' :=
    List.ext_getElem hil fun k h1 h2 ↦ (h.id k h1).val_eq (h'.id k h2)
  have hpr : pr = pr' := by
    have := h.printing.symm.trans h'.printing
    cases pr <;> cases pr' <;> simp_all
  rw [hnames, hids, hpr]

/-! ## Copied regions -/

/-- Memory `d` with each region of `rs` copied from `src`. -/
def copyRegions (d src : DataMem) : List Region → DataMem
  | [] => d
  | r :: rs => writeBytes (copyRegions d src rs) r.1 (fun i ↦ (src.get? (r.1 + BitVec.ofNat 64 i)).getD 0) r.2

/-- A byte in a copied region is `src`'s. -/
theorem get?_copyRegions_in {d src : DataMem} (rs : List Region) (hnw : ∀ r ∈ rs, NoWrap r.1 r.2)
    (hm : ∀ r ∈ rs, Mapped src r.1 r.2) {q : BitVec 64} (hq : InRegions rs q) :
    (copyRegions d src rs).get? q = src.get? q := by
  induction rs with
  | nil => obtain ⟨_, h, _⟩ := hq; exact nomatch h
  | cons r rs ih =>
    have hn : r.2 ≤ 2 ^ 64 := by have := hnw r (List.mem_cons_self ..); unfold NoWrap at this; omega
    simp only [copyRegions]
    rw [get?_writeBytes _ _ _ _ _ hn]
    by_cases hr : (q - r.1).toNat < r.2
    · rw [if_pos hr, ← eq_add_sub r.1 q]
      have hs := hm r (List.mem_cons_self ..) _ hr
      rw [← eq_add_sub r.1 q] at hs
      cases hg : src.get? q with
      | none => rw [hg] at hs; simp at hs
      | some v => rfl
    · rw [if_neg hr]
      obtain ⟨r', hr', hq'⟩ := hq
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact absurd hq' hr
      · exact ih (fun r h ↦ hnw r (List.mem_cons_of_mem _ h))
          (fun r h ↦ hm r (List.mem_cons_of_mem _ h)) ⟨r', hr', hq'⟩

/-- A byte in no copied region is `d`'s. -/
theorem get?_copyRegions_out {d src : DataMem} (rs : List Region) (hnw : ∀ r ∈ rs, NoWrap r.1 r.2)
    {q : BitVec 64} (hq : ¬ InRegions rs q) : (copyRegions d src rs).get? q = d.get? q := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hn : r.2 ≤ 2 ^ 64 := by have := hnw r (List.mem_cons_self ..); unfold NoWrap at this; omega
    simp only [copyRegions]
    rw [get?_writeBytes _ _ _ _ _ hn, if_neg fun h ↦ hq ⟨r, List.mem_cons_self .., h⟩]
    exact ih (fun r h ↦ hnw r (List.mem_cons_of_mem _ h))
      fun ⟨r', hr', h⟩ ↦ hq ⟨r', List.mem_cons_of_mem _ hr', h⟩

/-! ## The slots -/

namespace TEnv

variable {E : TEnv}

theorem slot_add (t i : Nat) : E.slot t + BitVec.ofNat 64 i = E.out + BitVec.ofNat 64 (56 * t + i) := by
  rw [slot, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem slot_zero : E.slot 0 = E.out := by simp [slot]

/-- A slot's byte is data memory, when the slots are. -/
theorem slot_mapped {d : DataMem} (hm : Mapped d E.out (56 * E.tasks)) {t i : Nat} (ht : t < E.tasks)
    (hi : i < 56) : (d.get? (E.slot t + BitVec.ofNat 64 i)).isSome := by
  rw [slot_add]; exact hm _ (by omega)

/-- A slot's first `n ≤ 56` bytes do not wrap around. -/
theorem slot_noWrap (hnw : NoWrap E.out (56 * E.tasks)) {t n : Nat} (ht : t < E.tasks) (hn : n ≤ 56) :
    NoWrap (E.slot t) n := by
  simp only [NoWrap, slot] at *
  bv_omega

/-- A byte of a slot is one of the slots'. -/
theorem slots_of_slot (hnw : NoWrap E.out (56 * E.tasks)) {t n : Nat} (ht : t < E.tasks) (hn : n ≤ 56)
    {q : BitVec 64} (h : InRange (E.slot t) n q) : E.Slots 0 E.tasks q := by
  simp only [Slots, InRange, slot, NoWrap] at *
  bv_omega

/-- A byte of the slots of `[start, stop)` is one of all the slots'. -/
theorem slots_of_slots (hnw : NoWrap E.out (56 * E.tasks)) {start stop : Nat} (hs : stop ≤ E.tasks)
    {q : BitVec 64} (h : E.Slots start stop q) : E.Slots 0 E.tasks q := by
  simp only [Slots, InRange, slot, NoWrap] at *
  bv_omega

/-- A byte the claim writes is one of its slots'. -/
theorem slots_of_written (hnw : NoWrap E.out (56 * E.tasks)) {start stop : Nat} (hs : stop ≤ E.tasks)
    {q : BitVec 64} (h : E.Written start stop q) : E.Slots start stop q := by
  obtain ⟨t, h1, h2, h⟩ := h
  simp only [Slots, InRange, slot, NoWrap] at *
  bv_omega

/-- Two slots that hold one byte are one. -/
theorem slot_eq (hnw : NoWrap E.out (56 * E.tasks)) {t t' n n' : Nat} (ht : t < E.tasks)
    (ht' : t' < E.tasks) (hn : n ≤ 56) (hn' : n' ≤ 56) {q : BitVec 64} (h : InRange (E.slot t) n q)
    (h' : InRange (E.slot t') n' q) : t = t' := by
  simp only [InRange, slot, NoWrap] at *
  bv_omega

/-- A byte the claim writes is one of the slots' first 49 bytes. -/
theorem slotW_of_written {start stop : Nat} (hs : stop ≤ E.tasks) {q : BitVec 64}
    (h : E.Written start stop q) : E.SlotW q :=
  let ⟨t, _, ht, h⟩ := h; ⟨t, by omega, h⟩

/-- A byte the claim writes in slot `t`'s 56 bytes makes `t` one of the claim's tasks. -/
theorem mem_of_written (hnw : NoWrap E.out (56 * E.tasks)) {start stop t : Nat} (hs : stop ≤ E.tasks)
    (ht : t < E.tasks) {q : BitVec 64} (hw : E.Written start stop q) (h : InRange (E.slot t) 56 q) :
    start ≤ t ∧ t < stop := by
  obtain ⟨t', h1, h2, h'⟩ := hw
  have := slot_eq hnw ht (by omega) (le_refl _) (by decide) h h'
  omega

/-! ## Agreeing slots -/

/-- Slot `t`'s 56 bytes agree in `a` and `b`. -/
def SlotAgree (E : TEnv) (a b : DataMem) (t : Nat) : Prop :=
  ∀ i < 56, a.get? (E.slot t + BitVec.ofNat 64 i) = b.get? (E.slot t + BitVec.ofNat 64 i)

/-- A `Vec` header's 16 bytes agree: the header reads the same. -/
theorem hdrAt_congr {a b : DataMem} {x : BitVec 64}
    (h : ∀ i < 16, a.get? (x + BitVec.ofNat 64 i) = b.get? (x + BitVec.ofNat 64 i)) :
    hdrAt a x = hdrAt b x := by
  unfold hdrAt
  rw [wordOf_congr (fun i hi ↦ h i (by omega)),
    wordOf_congr (a := x + 8#64) (n := 8) fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h (8 + i) (by omega)]

theorem slotBlocks_congr {a b : DataMem} {t : Nat} (h : E.SlotAgree a b t) :
    E.slotBlocks a t = E.slotBlocks b t := by
  unfold slotBlocks
  rw [hdrAt_congr (fun i hi ↦ h i (by omega)),
    hdrAt_congr (x := E.slot t + 24#64) fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h (24 + i) (by omega)]

theorem done_congr [Kraken.Labels] {data : BitVec 64} {d0 a b : DataMem} {t : Nat}
    (h : E.SlotAgree a b t) : E.Done data d0 a t ↔ E.Done data d0 b t := by
  unfold Done
  rw [slotBlocks_congr h]
  exact and_congr ⟨fun ⟨i, hi, hne⟩ ↦ ⟨i, hi, by rwa [← h i hi]⟩,
    fun ⟨i, hi, hne⟩ ↦ ⟨i, hi, by rwa [h i hi]⟩⟩ Iff.rfl

/-- **Slot `t` holds the same parts** in memories that agree on its bytes, its buffers and the
hints. -/
theorem partIn_congr {a b : DataMem} {t : Nat} {p : List (String × Nat) × List Nat × Bool}
    (hs : E.SlotAgree a b t) (hnw : ∀ r ∈ E.slotBlocks a t, NoWrap r.1 r.2)
    (hblk : ∀ q, InRegions (E.slotBlocks a t) q → a.get? q = b.get? q)
    (hhint : ∀ q, E.HintMem q → a.get? q = b.get? q) : E.PartIn a t p ↔ E.PartIn b t p := by
  have key : ∀ x y : DataMem, E.SlotAgree x y t → E.slotBlocks x t = E.slotBlocks a t →
      (∀ q, InRegions (E.slotBlocks a t) q → x.get? q = y.get? q) →
      (∀ q, E.HintMem q → x.get? q = y.get? q) → E.PartIn x t p → E.PartIn y t p := by
    rintro x y hxy hbx hxb hxh ⟨hn, hi, np, h, hm⟩
    have hb : partBlocks hn hi = E.slotBlocks a t := by
      rw [← hbx]; unfold slotBlocks; rw [hdrAt_eq h.names.hdr, hdrAt_eq h.ids]
    refine ⟨hn, hi, np, h.congr (by rw [hb]; exact hnw) fun q hq ↦ ?_, hm⟩
    rcases hq with hq | hq | ⟨i, hk, c, hc, rfl⟩
    · rw [eq_add_sub (E.slot t) q]; exact (hxy _ (by unfold InRange at hq; omega)).symm
    · rw [hb] at hq; exact (hxb q hq).symm
    · exact (hxh _ (hm i hk c hc)).symm
  exact ⟨key a b hs rfl hblk hhint, key b a (fun i hi ↦ (hs i hi).symm) (slotBlocks_congr hs).symm
    (fun q h ↦ (hblk q h).symm) (fun q h ↦ (hhint q h).symm)⟩

end TEnv

/-! ## The job's heap -/

/-- **The job's heap** is the written slots' buffers. -/
theorem mem_planHeap [Kraken.Labels] {E : TEnv} {data : BitVec 64} {d0 d : DataMem} {b : Region} :
    b ∈ E.planHeap data d0 d ↔ ∃ t < E.tasks, E.Done data d0 d t ∧ b ∈ E.slotBlocks d t := by
  classical
  unfold TEnv.planHeap
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨t, ht, hb⟩
    by_cases hd : E.Done data d0 d t
    · rw [if_pos hd] at hb; exact ⟨t, ht, hd, hb⟩
    · rw [if_neg hd] at hb; exact nomatch hb
  · rintro ⟨t, ht, hd, hb⟩
    exact ⟨t, ht, by rw [if_pos hd]; exact hb⟩

end

end ProverX64V3Clmul.PlanNew
