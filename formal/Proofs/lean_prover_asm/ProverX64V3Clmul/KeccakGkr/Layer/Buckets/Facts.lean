module

public import ProverX64V3Clmul.KeccakGkr.Skip.EffectWrite
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# Byte facts for a claim's effect (x86-64)

The generic facts `Skip.Effect` proves for its slot, stated again here without its run's imports:
ranges apart, mapped bytes, the GOT, a thread's scratch, the runtime's ownership, a word's bytes.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome eq_add_of_inRange)
open ProverX64V3Clmul.KeccakGkr.Skip (inRange_iff' inRange_off)

public section

theorem not_inRange_of_apart' {a b p : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (h : Apart a n b n') (hp : InRange a n p) : ¬ InRange b n' p := by
  rw [inRange_iff' ha] at hp
  rw [inRange_iff' hb]
  unfold Apart at h
  omega

theorem mapped_of_inRange {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hp : InRange a n p) : (d.get? p).isSome := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  exact h j hj

theorem apart_symm {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := by
  unfold Apart at *
  omega

/-- Two ranges with no byte in common, both not wrapping around, are apart. -/
theorem apart_of_disjoint {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (hn : 0 < n) (hn' : 0 < n') (h : ∀ p, InRange a n p → ¬ InRange b n' p) : Apart a n b n' := by
  unfold Apart
  unfold NoWrap at ha hb
  by_contra hc
  by_cases hab : a.toNat ≤ b.toNat
  · have h1 := h b (by rw [inRange_iff' ha]; omega)
    rw [inRange_iff' hb] at h1
    omega
  · have h1 := h a (by rw [inRange_iff' ha]; omega)
    rw [inRange_iff' hb] at h1
    omega

theorem gotApart_of_mem [Kraken.Labels] {a p : BitVec 64} {n : Nat} (h : GotApart a n)
    (hp : InRange a n p) : GotApart p 1 := fun l hl i hi h1 ↦ by
  have he : gotAddr l + BitVec.ofNat 64 i = p := by
    unfold InRange at h1
    bv_omega
  exact h l hl i hi (he ▸ hp)

/-- **A thread's scratch in a memory that agrees on its cell** and keeps mapped memory mapped. -/
theorem ScratchAt.congr {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat}
    (h : ScratchAt d cell line) (hk : Kept d d')
    (he : ∀ p, InRange cell scratchCellBytes p → d'.get? p = d.get? p) : ScratchAt d' cell line := by
  obtain ⟨h0, h8, h16, ⟨len, hl, hle⟩, ⟨s, hs, hs01⟩, hal, hN, hM, hcM⟩ := h
  have hw : ∀ (o : Nat) {n v}, o + n ≤ 40 → WordAt d (cell + BitVec.ofNat 64 o) n v →
      WordAt d' (cell + BitVec.ofNat 64 o) n v := fun o _ _ hon hw ↦
    hw.of_agree fun x hx ↦ he _ (inRange_off (by unfold scratchCellBytes; omega) (by decide))
  refine ⟨?_, hw 8 (by decide) h8, hw 16 (by decide) h16, ⟨len, hw 24 (by decide) hl, hle⟩,
    ⟨s, hw 32 (by decide) hs, hs01⟩, hal, hN, fun i hi ↦ hk _ (hM i hi),
    fun i hi ↦ hk _ (hcM i hi)⟩
  have := hw 0 (n := 8) (v := 0) (by decide) (by simpa using h0)
  simpa using this

/-- A runtime state that owns no new mapped byte keeps a mapped byte off it. -/
theorem OffRt.of_own [Kraken.Labels] {σ σ' : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem} {p : BitVec 64} (h : OffRt σ T tbs off lines p)
    (hm : (d.get? p).isSome) (ho : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone) :
    OffRt σ' T tbs off lines p :=
  ⟨fun hq ↦ (ho p hq).elim h.1 (not_isNone_of_isSome hm), h.2.1, h.2.2⟩

/-- Two memories holding one word agree on its bytes. -/
theorem bytes_of_word {d d' : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v)
    (h' : WordAt d' a 8 v) {x : Nat} (hx : x < 8) :
    d'.get? (a + BitVec.ofNat 64 x) = d.get? (a + BitVec.ofNat 64 x) := by
  rw [h.byte hx, h'.byte hx]

/-- The bytes of a block a predicate keeps off its bytes `j < n`. -/
theorem not_of_block {J : BitVec 64 → Prop} {a p : BitVec 64} {n : Nat}
    (h : ∀ j < n, ¬ J (a + BitVec.ofNat 64 j)) (hp : InRange a n p) : ¬ J p := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  exact h j hj

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
