module

public import ProverX64V3Clmul.Shim.StartK.Frames

/-!
# A hint and the hint map in other memory

As `Shim/StartK/Frames.lean`, for the hint map's values:

- `RHintAt.frame`: a hint, its 40 bytes and its blocks (`rhintBlocks`);
- `MapHolds.frame`: the hint map, its header, its blocks and the static group of the empty table.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Model.End
open ProverAsm.Model.End.Repr ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At)

@[expose] public section

section
variable {d d' : DataMem}

/-! The blocks of an `RHint` by its tag, by `split` on `rhintBlocks`' match. A proof by `rfl` on
the match at a concrete tag ran the kernel past 5 GB. -/

theorem rhintBlocks_alloc {e : BitVec 64} (h0 : u32At d e 0 = 4) :
    ProverAsm.Model.End.rhintBlocks d e = vecBlock 4 (fieldOf d e 2) (fieldOf d e 3) := by
  rw [u32_zero] at h0
  unfold ProverAsm.Model.End.rhintBlocks
  split <;> simp_all

theorem rhintBlocks_name {e : BitVec 64} (h0 : u32At d e 0 = 6 ∨ u32At d e 0 = 7) :
    ProverAsm.Model.End.rhintBlocks d e = vecBlock 1 (fieldOf d e 2) (fieldOf d e 3) := by
  rw [u32_zero] at h0
  unfold ProverAsm.Model.End.rhintBlocks
  rcases h0 with h0 | h0 <;> split <;> simp_all

theorem rhintBlocks_print {e : BitVec 64} (h0 : u32At d e 0 = 15) :
    ProverAsm.Model.End.rhintBlocks d e = vecBlock 1 (fieldOf d e 1) (fieldOf d e 2) := by
  rw [u32_zero] at h0
  unfold ProverAsm.Model.End.rhintBlocks
  split <;> simp_all

/-- **An `isa::RHint`** in memory that agrees on its 40 bytes and its blocks (`rhintBlocks`). -/
theorem RHintAt.frame {e : BitVec 64} {h : RHint} (hag : AgreeAt d d' e 40)
    (hbl : ∀ b ∈ ProverAsm.Model.End.rhintBlocks d e, AgreeAt d d' b.1 b.2)
    (hr : RHintAt d e h) : RHintAt d' e h := by
  have e4 : ∀ o, o + 4 ≤ 40 → u32At d' e o = u32At d e o := fun o ho ↦ hag.u32 ho
  have e8 : ∀ o, o + 8 ≤ 40 → u64At d' e o = u64At d e o := fun o ho ↦ hag.u64 ho
  -- A `Vec` field at `16` (the sizes, a witness's name): its buffer is the hint's block.
  have hvec : ∀ {α : Type} {size : Nat} {elem elem' : BitVec 64 → α → Prop} {xs : List α},
      ProverAsm.Model.End.rhintBlocks d e = vecBlock size (fieldOf d e 2) (fieldOf d e 3) →
      (∀ j (hj : j < xs.length), AgreeAt d d' (elemAddr (u64At d e 24) size j) size →
        elem (elemAddr (u64At d e 24) size j) xs[j] →
        elem' (elemAddr (u64At d e 24) size j) xs[j]) →
      VecIn d e 16 size size elem xs → VecIn d' e 16 size size elem' xs := by
    intro α size elem elem' xs hblk helem hv
    refine VecIn.frame hv (hag.shift (by omega)) (fun h0 ↦ ?_) helem
    have hb := hbl (BitVec.ofNat 64 (fieldOf d e 3), size * fieldOf d e 2) (by
      rw [hblk]; simp [vecBlock, show fieldOf d e 2 ≠ 0 from h0])
    exact hb
  cases h with
  | allocArm ptr sel sizes =>
    obtain ⟨h0, h1, h2, hv⟩ := hr
    have htag : ProverAsm.Model.End.rhintBlocks d e = vecBlock 4 (fieldOf d e 2) (fieldOf d e 3) :=
      rhintBlocks_alloc h0
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      hvec htag (fun j _ hae hs ↦ (hae.u32 (by omega)).trans hs) hv⟩
  | witnessStack name base len =>
    obtain ⟨h0, h1, h2, hv⟩ := hr
    have htag : ProverAsm.Model.End.rhintBlocks d e = vecBlock 1 (fieldOf d e 2) (fieldOf d e 3) :=
      rhintBlocks_name (.inl h0)
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      hvec htag (fun j _ hae hs ↦ by rw [show elemAddr (u64At d e 24) 1 j =
        elemAddr (u64At d e 24) 1 j + BitVec.ofNat 64 0 by simp, hae 0 (by omega)]; simpa using hs) hv⟩
  | witnessHeap name ptr lo len =>
    obtain ⟨h0, h1, h2, h3, hv⟩ := hr
    have htag : ProverAsm.Model.End.rhintBlocks d e = vecBlock 1 (fieldOf d e 2) (fieldOf d e 3) :=
      rhintBlocks_name (.inr h0)
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3,
      hvec htag (fun j _ hae hs ↦ by rw [show elemAddr (u64At d e 24) 1 j =
        elemAddr (u64At d e 24) 1 j + BitVec.ofNat 64 0 by simp, hae 0 (by omega)]; simpa using hs) hv⟩
  | print cell =>
    obtain ⟨h0, h1, hm8, hle, hlt, hnz, hm⟩ := hr
    have htag : ProverAsm.Model.End.rhintBlocks d e = vecBlock 1 (fieldOf d e 1) (fieldOf d e 2) :=
      rhintBlocks_print h0
    rw [← e8 24 (by omega), ← e8 8 (by omega)] at hle
    rw [← e8 8 (by omega)] at hlt
    rw [← e8 16 (by omega)] at hnz
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (hag.shift (by omega)).mapped hm8,
      hle, hlt, hnz, ?_⟩
    rw [e8 16 (by omega), e8 24 (by omega)]
    by_cases hc : u64At d e 8 = 0
    · have : u64At d e 24 = 0 := by rw [e8 24 (by omega), e8 8 (by omega)] at hle; omega
      rw [this]; intro i hi; omega
    · have hb := hbl (BitVec.ofNat 64 (fieldOf d e 2), 1 * fieldOf d e 1) (by
        rw [htag]; simp [vecBlock, show fieldOf d e 1 ≠ 0 from hc])
      have hle' : u64At d e 24 ≤ u64At d e 8 := by rw [e8 24 (by omega), e8 8 (by omega)] at hle; exact hle
      exact (hb.mono (show u64At d e 24 ≤ 1 * fieldOf d e 1 by
        rw [Nat.one_mul]; exact hle')).mapped hm
  | log2Ceil bits dst nbits floor =>
    obtain ⟨h0, h1, h2, h3, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, DestAt.frame ((hag.mono (by omega))) hd⟩
  | bitDecompose value bits nbits =>
    obtain ⟨h0, h1, h2, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      DestAt.frame (hag.mono (by omega)) hd⟩
  | bitDecomposeExp value bits nbits =>
    obtain ⟨h0, h1, h2, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      DestAt.frame (hag.mono (by omega)) hd⟩
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    obtain ⟨h0, h1, h2, h3, h4, h5, hd, ho⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, (e4 16 (by omega)).trans h4, (e4 20 (by omega)).trans h5,
      DestAt.frame (hag.mono (by omega)) hd, OptAt.frame (hag.mono (by omega)) ho⟩
  | windowsExp value dest pos start width count =>
    obtain ⟨h0, h1, h2, h3, h4, h5, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, (e4 16 (by omega)).trans h4, (e4 20 (by omega)).trans h5,
      DestAt.frame (hag.mono (by omega)) hd⟩
  | allocFrames ptr size stop si tail =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, (e4 16 (by omega)).trans h4, (e8 24 (by omega)).trans h5⟩
  | _ =>
    simp (disch := omega) only [RHintAt, e4] at hr ⊢
    exact hr

/-! ## The hint map -/

open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy)

theorem AgreeAt.wordAt {a : BitVec 64} {n o v : Nat} (h : AgreeAt d d' a n) (ho : o + 8 ≤ n)
    (hw : WordAt d (a + BitVec.ofNat 64 o) 8 v) : WordAt d' (a + BitVec.ofNat 64 o) 8 v :=
  ⟨(h.shift ho).mapped hw.1, (h.wordOf ho).trans hw.2⟩

/-- A field `k + 1` of a value is field `k` of the value `8` bytes on. -/
theorem fieldOf_succ (d : DataMem) (b : BitVec 64) (k : Nat) :
    fieldOf d (b + 8#64) k = fieldOf d b (k + 1) := by
  unfold fieldOf
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr2, show 8 + 8 * k = 8 * (k + 1) by omega]

/-- **The hint map** in memory that agrees on its 48 bytes, its blocks (`ProverAsm.Model.End.hintsBlocks`), and for the
empty singleton the static group its control bytes point to. -/
theorem MapHolds.frame {c : SC} {a : BitVec 64} {byPc : List (Nat × List RHint)}
    (h : MapHolds c d a byPc) (hhdr : AgreeAt d d' a 48)
    (hstat : fieldOf d a 1 = 0 → AgreeAt d d' (BitVec.ofNat 64 (fieldOf d a 0)) 16)
    (hbl : Agree d d' (ProverAsm.Model.End.hintsBlocks d a)) :
    MapHolds c d' a byPc ∧ ProverAsm.Model.End.hintsBlocks d' a = ProverAsm.Model.End.hintsBlocks d a := by
  obtain ⟨ctrl, t, mp, hraw, hrep, hok, hitems, hnd, hlt, hfull⟩ := h
  have hf : ∀ k, 8 * k + 8 ≤ 48 → fieldOf d' a k = fieldOf d a k := fun k hk ↦ hhdr.field hk
  obtain ⟨hbeq, hok'⟩ := hints_congr hbl (fun _ hx ↦ hx) (fun k hk ↦ hf k (by omega)) hok
  refine ⟨⟨ctrl, t, mp, ?_, by rw [hf 4 (by omega), hf 5 (by omega)]; exact hrep, hok', hitems, hnd,
    hlt, ?_⟩, hbeq⟩
  all_goals
    have hc0 : fieldOf d a 0 = ctrl.toNat := by
      have := hraw.ptr.2; rw [← this]; unfold fieldOf; simp
    have hc1 : fieldOf d a 1 = t.mask := hraw.mask.2
    have hc3 : fieldOf d a 3 = t.items := hraw.items.2
    have hctrl : BitVec.ofNat 64 (fieldOf d a 0) = ctrl := by rw [hc0]; simp
  -- A full bucket's table is not the empty singleton.
  all_goals
    have hne : ∀ i ≤ t.mask, t.Full i → t.mask ≠ 0 := fun i hi hfi hm ↦ by
      have := (hrep.empty hm).2.2 i (by omega)
      unfold RawTable.Full at hfi
      rw [this] at hfi
      exact absurd hfi (by decide)
  -- The table's block, when the table is not the empty singleton.
  all_goals
    have hT : t.mask ≠ 0 → AgreeAt d d' (ctrl - BitVec.ofNat 64 (32 * (t.mask + 1)))
        (33 * (t.mask + 1) + 16) := fun hm ↦ by
      have hmem : (ctrl - BitVec.ofNat 64 (32 * (t.mask + 1)), 33 * (t.mask + 1) + 16) ∈
          ProverAsm.Model.End.hintsBlocks d a := by
        unfold ProverAsm.Model.End.hintsBlocks
        rw [hc1, hctrl]
        simp only [hm, ↓reduceIte]
        exact List.mem_append_right _ List.mem_cons_self
      exact fun j hj ↦ hbl _ hmem j hj
  · have hp0 := hhdr.wordAt (o := 0) (by omega) (by simpa using hraw.ptr)
    simp only [BitVec.add_zero] at hp0
    refine ⟨hp0, hhdr.wordAt (by omega) hraw.mask,
      hhdr.wordAt (by omega) hraw.growth, hhdr.wordAt (by omega) hraw.items, hraw.align,
      fun j hj ↦ ?_, fun i hi hfi ↦ ?_⟩
    · by_cases hm : t.mask = 0
      · have hs := hstat (hc1.trans hm)
        rw [hctrl] at hs
        unfold ProverAsm.Runtime.HashTable.ctrlLen at hj
        rw [hs j (by omega)]
        exact hraw.ctrlBytes j hj
      · unfold ProverAsm.Runtime.HashTable.ctrlLen at hj
        rw [ctrl_addr ctrl t.mask j, hT hm _ (by omega), ← ctrl_addr]
        exact hraw.ctrlBytes j hj
    · have hm := hne i hi hfi
      have hb : AgreeAt d d' (ProverAsm.Runtime.HashTable.bucketAt ctrl 32 i) 32 := by
        unfold ProverAsm.Runtime.HashTable.bucketAt
        rw [bucket_addr ctrl hi]
        exact (hT hm).shift (by
          have := Nat.mul_le_mul_left 32 (show i + 1 ≤ t.mask + 1 by omega)
          omega)
      obtain ⟨h0, h1, h2, h3⟩ := hraw.elems i hi hfi
      refine ⟨(hb.u32 (by omega)).trans h0, ?_, ?_, ?_⟩
      · rw [fieldOf_succ, hb.field (by omega), ← fieldOf_succ]; exact h1
      · rw [fieldOf_succ, hb.field (by omega), ← fieldOf_succ]; exact h2
      · rw [fieldOf_succ, hb.field (by omega), ← fieldOf_succ]; exact h3
  · intro i hi hfi
    obtain ⟨e, he, hk, hl, hv⟩ := hfull i hi hfi
    refine ⟨e, he, hk, hl, ?_⟩
    have hm := hne i hi hfi
    obtain ⟨-, h1, h2, h3⟩ := hraw.elems i hi hfi
    -- The bucket is one of the drop's full buckets, its blocks the map's.
    have hmem : i ∈ fullBuckets d ctrl t.mask t.items := by
      have hcnt := (hok (hc1 ▸ hm)).2.2.1
      rw [hc1, hctrl, hc3] at hcnt
      unfold fullBuckets
      rw [List.take_of_length_le (by omega)]
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
      unfold bucketFull
      rw [hraw.ctrlBytes i (by unfold ProverAsm.Runtime.HashTable.ctrlLen; omega)]
      exact decide_eq_true hfi
    have hsubB : ProverAsm.Model.End.bucketBlocks d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) ⊆ ProverAsm.Model.End.hintsBlocks d a := by
      intro x hx
      unfold ProverAsm.Model.End.hintsBlocks
      rw [hc1, hctrl, hc3]
      simp only [hm, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hmem, hx⟩)
    have hbk : ∀ k, fieldOf d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) (k + 1) =
        fieldOf d (ProverAsm.Runtime.HashTable.bucketAt ctrl 32 i + 8#64) k := fun k ↦ by
      rw [fieldOf_succ]; rfl
    refine VecBody.frame hv (fun hc ↦ ?_) fun j hj hae hr ↦ RHintAt.frame hae (fun b hb ↦ ?_) hr
    · have hmem : (BitVec.ofNat 64 (t.val i).2.1, 40 * (t.val i).1) ∈
          ProverAsm.Model.End.bucketBlocks d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) := by
        unfold ProverAsm.Model.End.bucketBlocks
        refine List.mem_append_right _ ?_
        rw [hbk 0, hbk 1, h1, h2]
        simp [vecBlock, hc]
      exact fun j hj ↦ hbl _ (hsubB hmem) j hj
    · have hmem : b ∈ ProverAsm.Model.End.bucketBlocks d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) := by
        unfold ProverAsm.Model.End.bucketBlocks
        refine List.mem_append_left _ ?_
        rw [hbk 1, hbk 2, h2, h3]
        exact mem_arrayBlocks (by rw [hl]; exact hj) hb
      exact fun j hj ↦ hbl _ (hsubB hmem) j hj

end

end

end ProverX64V3Clmul.Shim.StartK
