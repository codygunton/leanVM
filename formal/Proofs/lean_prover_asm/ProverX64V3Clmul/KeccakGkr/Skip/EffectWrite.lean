module

public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverAsm.Runtime.Bytes

/-!
# A slot written, and a slot read (x86-64)

The contract's effect writes the worker's slot at a placement (`writeSlot`) and reads every slot's
state (`slotAbs`). On a placement whose blocks and the slot's line are apart and do not wrap
around (`PlaceOk`):

- `get?_putWords`: a read of written words, as an interval of addresses.
- `writeSlot_get_of`: `writeSlot` keeps every byte off the slot's line and the placement's blocks.
- `slotAbs_writeSlot`: the slot written reads back as its state.
- `slot_congr`: two memories that agree on a slot's line and, when it is full, on its blocks, give
  it the same fullness, placement and state.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **A placement fit for slot `i`'s writes**: the slot's line and the blocks do not wrap around,
and are pairwise apart. -/
structure PlaceOk (E : SkipEnv) (i : Nat) (pl : Place) : Prop where
  sN : NoWrap (slotAddr E i) 32
  bN : ∀ b ∈ pl.blocks, NoWrap b.1 b.2
  apart : pl.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
  sApart : ∀ b ∈ pl.blocks, Apart (slotAddr E i) 32 b.1 b.2

end

public section

/-! ## Words -/

theorem wordOf_lt8 (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  have h : ∀ n, wordOf d a n < 256 ^ n := by
    intro n
    induction n with
    | zero => simp [wordOf]
    | succ n ih =>
      have hb := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
      rw [wordOf, List.range_succ, List.map_append, List.sum_append, ← wordOf]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [Nat.pow_succ]
      have : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
        Nat.mul_le_mul_right _ (by omega)
      generalize 256 ^ n = X at *
      omega
  exact h 8

/-- A word the memory holds is `wordAt`'s. -/
theorem wordAt_eq {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) : wordAt d a = v := by
  unfold wordAt
  rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `wordAt` of mapped bytes is the word they hold. -/
theorem wordAt_of_mapped {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    WordAt d a 8 (wordAt d a).toNat :=
  ⟨h, by unfold wordAt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt8 d a)]⟩

theorem toNat_add_nat {a : BitVec 64} {o : Nat} (h : a.toNat + o < 2 ^ 64) :
    (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64),
    Nat.mod_eq_of_lt h]

/-- `InRange` of a range that does not wrap around, as an interval. -/
theorem inRange_iff' {a p : BitVec 64} {n : Nat} (h : NoWrap a n) :
    InRange a n p ↔ a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n :=
  ProverX64V3Clmul.Runtime.inRange_iff h

/-- **A read of a written word.** -/
theorem get?_putWord (d : DataMem) (a v p : BitVec 64) (h : NoWrap a 8) :
    (putWord d a v).get? p = if a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + 8 then
      some (UInt8.ofNat (v.toNat / 256 ^ (p.toNat - a.toNat))) else d.get? p := by
  unfold putWord
  rw [get?_writeBytes _ _ _ _ _ (by decide)]
  by_cases hin : a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + 8
  · have hs : (p - a).toNat = p.toNat - a.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hin.1)
    rw [ite_eq_left (by rw [hs]; omega), ite_eq_left hin, hs]
  · have := (inRange_iff' (p := p) h).not.mpr hin
    unfold InRange at this
    rw [ite_eq_right this, ite_eq_right hin]

theorem putWords_succ (d : DataMem) (a : BitVec 64) (n : Nat) (f : ℕ → BitVec 64) :
    putWords d a (n + 1) f = putWord (putWords d a n f) (a + BitVec.ofNat 64 (8 * n)) (f n) := by
  unfold putWords
  rw [List.range_succ, List.foldl_append]
  rfl

/-- **A read of written words**: inside the `8 n` bytes from `a`, the word's byte at its offset;
outside, the memory's. -/
theorem get?_putWords (d : DataMem) (a p : BitVec 64) (f : ℕ → BitVec 64) :
    ∀ n, NoWrap a (8 * n) → (putWords d a n f).get? p =
      if a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + 8 * n then
        some (UInt8.ofNat ((f ((p.toNat - a.toNat) / 8)).toNat / 256 ^ ((p.toNat - a.toNat) % 8)))
      else d.get? p
  | 0, _ => by
    rw [ite_eq_right (by omega)]
    rfl
  | n + 1, h => by
    unfold NoWrap at h
    have hb : (a + BitVec.ofNat 64 (8 * n)).toNat = a.toNat + 8 * n := toNat_add_nat (by omega)
    rw [putWords_succ, get?_putWord _ _ _ _ (by unfold NoWrap; omega), hb,
      get?_putWords d a p f n (by unfold NoWrap; omega)]
    by_cases h1 : a.toNat + 8 * n ≤ p.toNat ∧ p.toNat < a.toNat + 8 * n + 8
    · rw [ite_eq_left h1, ite_eq_left (by omega), show (p.toNat - a.toNat) / 8 = n by omega,
        show (p.toNat - a.toNat) % 8 = p.toNat - (a.toNat + 8 * n) by omega]
    · rw [ite_eq_right h1]
      by_cases h2 : a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + 8 * n
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- Word `j` of the written words. -/
theorem wordAt_putWords {d : DataMem} {a : BitVec 64} {n j : Nat} {f : ℕ → BitVec 64}
    (h : NoWrap a (8 * n)) (hj : j < n) :
    WordAt (putWords d a n f) (a + BitVec.ofNat 64 (8 * j)) 8 (f j).toNat := by
  unfold NoWrap at h
  refine wordAt_of_digits (f j).isLt fun i hi ↦ ?_
  have hp : (a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat = a.toNat + (8 * j + i) := by
    rw [toNat_add_nat (by rw [toNat_add_nat (by omega)]; omega), toNat_add_nat (by omega)]; omega
  rw [get?_putWords _ _ _ _ _ h, hp, ite_eq_left (by omega), show a.toNat + (8 * j + i) - a.toNat = 8 * j + i by omega,
    show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

/-! ## `writeSlot` as its eight writes -/

/-- The words of vector `k`'s header: capacity `1600`, the buffer, length `1600`. -/
def hdrWords (pl : Place) (k : Nat) : ℕ → BitVec 64 := fun j ↦ [1600#64, pl.wb k, 1600#64].getD j 0

/-- The slot's words: the box, `65`, the totals, `65`. -/
def slotWords (pl : Place) : ℕ → BitVec 64 := fun j ↦ [pl.box, 65#64, pl.buf, 65#64].getD j 0

theorem slotWords_cap (pl : Place) : slotWords pl 1 = 65#64 ∧ slotWords pl 3 = 65#64 := ⟨rfl, rfl⟩

theorem writeSlot_eq (d : DataMem) (E : SkipEnv) (i : Nat) (pl : Place) (v : SlotVal) :
    writeSlot d E i pl v =
      putWords (putWords (putWords (putWords (putWords (putWords (putWords (putWords d
        (slotAddr E i) 4 (slotWords pl)) (hdrAddr pl.box 0 0) 3 (hdrWords pl 0))
        (hdrAddr pl.box 1 0) 3 (hdrWords pl 1)) (hdrAddr pl.box 2 0) 3 (hdrWords pl 2))
        (pl.wb 0) 1600 (v.w 0)) (pl.wb 1) 1600 (v.w 1)) (pl.wb 2) 1600 (v.w 2))
        pl.buf 455 (fun n ↦ v.tot (n / 7) (n % 7)) := by
  simp only [writeSlot, show List.range 3 = [0, 1, 2] from rfl, List.foldl_cons, List.foldl_nil]
  rfl

/-- **A placement's numbers**: the slot's line `s`, the box `b`, the vectors `w0`, `w1`, `w2`
and the totals `t` do not wrap around, and are pairwise apart. A structure, so that `omega` sees
only the facts a step names. -/
structure PlaceNums (s b w0 w1 w2 t : Nat) : Prop where
  sN : s + 32 ≤ 2 ^ 64
  bN : b + 30112 ≤ 2 ^ 64
  w0N : w0 + 12800 ≤ 2 ^ 64
  w1N : w1 + 12800 ≤ 2 ^ 64
  w2N : w2 + 12800 ≤ 2 ^ 64
  tN : t + 3640 ≤ 2 ^ 64
  bw0 : b + 30112 ≤ w0 ∨ w0 + 12800 ≤ b
  bw1 : b + 30112 ≤ w1 ∨ w1 + 12800 ≤ b
  bw2 : b + 30112 ≤ w2 ∨ w2 + 12800 ≤ b
  bt : b + 30112 ≤ t ∨ t + 3640 ≤ b
  w01 : w0 + 12800 ≤ w1 ∨ w1 + 12800 ≤ w0
  w02 : w0 + 12800 ≤ w2 ∨ w2 + 12800 ≤ w0
  w0t : w0 + 12800 ≤ t ∨ t + 3640 ≤ w0
  w12 : w1 + 12800 ≤ w2 ∨ w2 + 12800 ≤ w1
  w1t : w1 + 12800 ≤ t ∨ t + 3640 ≤ w1
  w2t : w2 + 12800 ≤ t ∨ t + 3640 ≤ w2
  sb : s + 32 ≤ b ∨ b + 30112 ≤ s
  sw0 : s + 32 ≤ w0 ∨ w0 + 12800 ≤ s
  sw1 : s + 32 ≤ w1 ∨ w1 + 12800 ≤ s
  sw2 : s + 32 ≤ w2 ∨ w2 + 12800 ≤ s
  st : s + 32 ≤ t ∨ t + 3640 ≤ s

theorem PlaceOk.nums {E : SkipEnv} {i : Nat} {pl : Place} (h : PlaceOk E i pl) :
    PlaceNums (slotAddr E i).toNat pl.box.toNat (pl.wb 0).toNat (pl.wb 1).toNat (pl.wb 2).toNat
      pl.buf.toNat := by
  have hN := h.bN
  have hA := h.apart
  have hS := h.sApart
  simp only [Place.blocks, boxBytes, wBytes, totBytes, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, and_true, false_implies,
    implies_true] at hN hA hS
  unfold NoWrap at hN
  unfold Apart at hA hS
  have := h.sN
  unfold NoWrap at this
  exact ⟨this, hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2, hA.1.1, hA.1.2.1, hA.1.2.2.1,
    hA.1.2.2.2, hA.2.1.1, hA.2.1.2.1, hA.2.1.2.2, hA.2.2.1.1, hA.2.2.1.2, hA.2.2.2, hS.1, hS.2.1,
    hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩

/-- A byte of a range is in no range apart from it. -/
theorem nin {A n X m P : Nat} (h : A + n ≤ X ∨ X + m ≤ A) (hp : A ≤ P ∧ P < A + n) :
    ¬ (X ≤ P ∧ P < X + m) := by omega

theorem hdrAddr_toNat {b : BitVec 64} {k t : Nat} (hb : b.toNat + 30112 ≤ 2 ^ 64) (hk : k < 3)
    (ht : t < 3) : (hdrAddr b k t).toNat = b.toNat + (30016 + 24 * k + 8 * t) :=
  toNat_add_nat (by unfold hdrOff; omega)

/-- **The writes' frame**: `writeSlot` keeps every byte off the slot's line and the placement's
blocks. -/
theorem writeSlot_get_of {d : DataMem} {E : SkipEnv} {i : Nat} {pl : Place} {v : SlotVal}
    (h : PlaceOk E i pl) {p : BitVec 64} (hs : ¬ InRange (slotAddr E i) 32 p)
    (hb : ∀ b ∈ pl.blocks, ¬ InRange b.1 b.2 p) : (writeSlot d E i pl v).get? p = d.get? p := by
  have hn := h.nums
  simp only [Place.blocks, boxBytes, wBytes, totBytes, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hb
  rw [inRange_iff' hn.sN] at hs
  rw [inRange_iff' hn.bN, inRange_iff' hn.w0N, inRange_iff' hn.w1N, inRange_iff' hn.w2N,
    inRange_iff' hn.tN] at hb
  obtain ⟨hbb, hb0, hb1, hb2, hbt⟩ := hb
  have hbN := hn.bN
  have h0 := hdrAddr_toNat (k := 0) (t := 0) hbN (by decide) (by decide)
  have h1 := hdrAddr_toNat (k := 1) (t := 0) hbN (by decide) (by decide)
  have h2 := hdrAddr_toNat (k := 2) (t := 0) hbN (by decide) (by decide)
  have := hn.sN; have := hn.w0N; have := hn.w1N; have := hn.w2N; have := hn.tN
  rw [writeSlot_eq]
  repeat rw [get?_putWords _ _ _ _ _ (by unfold NoWrap; omega)]
  rw [h0, h1, h2, ite_eq_right hbt, ite_eq_right hb2, ite_eq_right hb1, ite_eq_right hb0,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hs]

/-- The byte at `8 t + x` of the words `f`. -/
theorem byte_eq {f : ℕ → BitVec 64} {D t x : Nat} (h : D = 8 * t + x) (hx : x < 8) :
    some (UInt8.ofNat ((f (D / 8)).toNat / 256 ^ (D % 8))) =
      some (UInt8.ofNat ((f t).toNat / 256 ^ x)) := by
  subst h
  rw [show (8 * t + x) / 8 = t by omega, show (8 * t + x) % 8 = x by omega]

/-- **The slot's words** read back. -/
theorem wordAt_writeSlot_slot {d : DataMem} {E : SkipEnv} {i : Nat} {pl : Place} {v : SlotVal}
    (h : PlaceOk E i pl) {t : Nat} (ht : t < 4) :
    WordAt (writeSlot d E i pl v) (slotAddr E i + BitVec.ofNat 64 (8 * t)) 8 (slotWords pl t).toNat := by
  have hn := h.nums
  refine wordAt_of_digits (slotWords pl t).isLt fun x hx ↦ ?_
  have hsN := hn.sN
  have hbN := hn.bN
  have hp : (slotAddr E i + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 x).toNat =
      (slotAddr E i).toNat + (8 * t + x) := by
    rw [toNat_add_nat (by rw [toNat_add_nat (by omega)]; omega), toNat_add_nat (by omega)]; omega
  have hin : (slotAddr E i).toNat ≤ (slotAddr E i).toNat + (8 * t + x) ∧
      (slotAddr E i).toNat + (8 * t + x) < (slotAddr E i).toNat + 32 := by omega
  have h0 := hdrAddr_toNat (k := 0) (t := 0) hbN (by decide) (by decide)
  have h1 := hdrAddr_toNat (k := 1) (t := 0) hbN (by decide) (by decide)
  have h2 := hdrAddr_toNat (k := 2) (t := 0) hbN (by decide) (by decide)
  have := hn.w0N; have := hn.w1N; have := hn.w2N; have := hn.tN
  have hhb : ∀ o, o + 24 ≤ 30112 → ¬ (pl.box.toNat + o ≤ (slotAddr E i).toNat + (8 * t + x) ∧
      (slotAddr E i).toNat + (8 * t + x) < pl.box.toNat + o + 24) := by
    have := nin hn.sb hin; omega
  rw [writeSlot_eq]
  repeat rw [get?_putWords _ _ _ _ _ (by unfold NoWrap; omega)]
  rw [h0, h1, h2, hp, ite_eq_right (nin hn.st hin), ite_eq_right (nin hn.sw2 hin),
    ite_eq_right (nin hn.sw1 hin), ite_eq_right (nin hn.sw0 hin),
    ite_eq_right (hhb _ (by decide)), ite_eq_right (hhb _ (by decide)),
    ite_eq_right (hhb _ (by decide)), ite_eq_left hin]
  exact byte_eq (by omega) hx

/-- **Vector `k`'s header** read back. -/
theorem wordAt_writeSlot_hdr {d : DataMem} {E : SkipEnv} {i : Nat} {pl : Place} {v : SlotVal}
    (h : PlaceOk E i pl) {k t : Nat} (hk : k < 3) (ht : t < 3) :
    WordAt (writeSlot d E i pl v) (hdrAddr pl.box k t) 8 (hdrWords pl k t).toNat := by
  have hn := h.nums
  refine wordAt_of_digits (hdrWords pl k t).isLt fun x hx ↦ ?_
  have hbN := hn.bN
  have hp : (hdrAddr pl.box k t + BitVec.ofNat 64 x).toNat =
      pl.box.toNat + (30016 + 24 * k + 8 * t + x) := by
    rw [toNat_add_nat (by rw [hdrAddr_toNat hbN hk ht]; omega), hdrAddr_toNat hbN hk ht]; omega
  have hin : pl.box.toNat ≤ pl.box.toNat + (30016 + 24 * k + 8 * t + x) ∧
      pl.box.toNat + (30016 + 24 * k + 8 * t + x) < pl.box.toNat + 30112 := by omega
  have h0 := hdrAddr_toNat (k := 0) (t := 0) hbN (by decide) (by decide)
  have h1 := hdrAddr_toNat (k := 1) (t := 0) hbN (by decide) (by decide)
  have h2 := hdrAddr_toNat (k := 2) (t := 0) hbN (by decide) (by decide)
  have := hn.sN; have := hn.w0N; have := hn.w1N; have := hn.w2N; have := hn.tN
  rw [writeSlot_eq]
  repeat rw [get?_putWords _ _ _ _ _ (by unfold NoWrap; omega)]
  rw [h0, h1, h2, hp, ite_eq_right (nin hn.bt hin), ite_eq_right (nin hn.bw2 hin),
    ite_eq_right (nin hn.bw1 hin), ite_eq_right (nin hn.bw0 hin)]
  clear hin
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact byte_eq (by omega) hx
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact byte_eq (by omega) hx
  · rw [ite_eq_left (by omega)]
    exact byte_eq (by omega) hx

/-- **Vector `k`'s words** read back. -/
theorem wordAt_writeSlot_wb {d : DataMem} {E : SkipEnv} {i : Nat} {pl : Place} {v : SlotVal}
    (h : PlaceOk E i pl) {k j : Nat} (hk : k < 3) (hj : j < 1600) :
    WordAt (writeSlot d E i pl v) (pl.wb k + BitVec.ofNat 64 (8 * j)) 8 (v.w k j).toNat := by
  have hn := h.nums
  refine wordAt_of_digits (v.w k j).isLt fun x hx ↦ ?_
  have := hn.sN; have := hn.bN; have := hn.w0N; have := hn.w1N; have := hn.w2N; have := hn.tN
  have h0 := hdrAddr_toNat (k := 0) (t := 0) hn.bN (by decide) (by decide)
  have h1 := hdrAddr_toNat (k := 1) (t := 0) hn.bN (by decide) (by decide)
  have h2 := hdrAddr_toNat (k := 2) (t := 0) hn.bN (by decide) (by decide)
  have hpk : ∀ q : BitVec 64, q.toNat + 12800 ≤ 2 ^ 64 →
      (q + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 x).toNat = q.toNat + (8 * j + x) ∧
      q.toNat ≤ q.toNat + (8 * j + x) ∧ q.toNat + (8 * j + x) < q.toNat + 12800 := fun q hq ↦ by
    rw [toNat_add_nat (by rw [toNat_add_nat (by omega)]; omega), toNat_add_nat (by omega)]
    omega
  rw [writeSlot_eq]
  repeat rw [get?_putWords _ _ _ _ _ (by unfold NoWrap; omega)]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · obtain ⟨hp, hin⟩ := hpk _ hn.w0N
    rw [hp, ite_eq_right (nin hn.w0t hin), ite_eq_right (nin hn.w02 hin),
      ite_eq_right (nin hn.w01 hin), ite_eq_left hin]
    exact byte_eq (by omega) hx
  · obtain ⟨hp, hin⟩ := hpk _ hn.w1N
    rw [hp, ite_eq_right (nin hn.w1t hin), ite_eq_right (nin hn.w12 hin), ite_eq_left hin]
    exact byte_eq (by omega) hx
  · obtain ⟨hp, hin⟩ := hpk _ hn.w2N
    rw [hp, ite_eq_right (nin hn.w2t hin), ite_eq_left hin]
    exact byte_eq (by omega) hx

/-- **The totals' words** read back. -/
theorem wordAt_writeSlot_tot {d : DataMem} {E : SkipEnv} {i : Nat} {pl : Place} {v : SlotVal}
    (h : PlaceOk E i pl) {r t : Nat} (hr : r < 65) (ht : t < 7) :
    WordAt (writeSlot d E i pl v) (pl.buf + BitVec.ofNat 64 (56 * r + 8 * t)) 8 (v.tot r t).toNat := by
  have htN := h.nums.tN
  refine wordAt_of_digits (v.tot r t).isLt fun x hx ↦ ?_
  have hp : (pl.buf + BitVec.ofNat 64 (56 * r + 8 * t) + BitVec.ofNat 64 x).toNat =
      pl.buf.toNat + (8 * (7 * r + t) + x) := by
    rw [toNat_add_nat (by rw [toNat_add_nat (by omega)]; omega), toNat_add_nat (by omega)]; omega
  rw [writeSlot_eq, get?_putWords _ _ _ _ _ (by unfold NoWrap; omega), hp, ite_eq_left (by omega)]
  rw [byte_eq (f := fun n ↦ v.tot (n / 7) (n % 7)) (t := 7 * r + t) (by omega) hx]
  simp only [show (7 * r + t) / 7 = r by omega, show (7 * r + t) % 7 = t by omega]

/-- **The slot written reads back** as its state, the state zero outside its words. -/
theorem slotAbs_writeSlot {d : DataMem} {E : SkipEnv} {i : Nat} {pl : Place} {v : SlotVal}
    (h : PlaceOk E i pl) (hvw : ∀ k j, ¬ (k < 3 ∧ j < 1600) → v.w k j = 0)
    (hvt : ∀ r t, ¬ (r < 65 ∧ t < 7) → v.tot r t = 0) :
    slotAbs (writeSlot d E i pl v) E i = some v := by
  have hs : ∀ t < 4, wordAt (writeSlot d E i pl v) (slotAddr E i + BitVec.ofNat 64 (8 * t)) =
      slotWords pl t := fun t ht ↦ wordAt_eq (wordAt_writeSlot_slot h ht)
  have hfull : SlotFull (writeSlot d E i pl v) E i := by
    unfold SlotFull
    rw [show slotAddr E i + 8#64 = slotAddr E i + BitVec.ofNat 64 (8 * 1) from rfl, hs 1 (by decide)]
    simp only [slotWords, List.getD_cons_succ, List.getD_cons_zero]
    decide
  have hbox : (slotPlace (writeSlot d E i pl v) E i).box = pl.box := by
    have h0 := hs 0 (by decide)
    rw [show slotAddr E i + BitVec.ofNat 64 (8 * 0) = slotAddr E i by simp] at h0
    exact h0
  have hbuf : (slotPlace (writeSlot d E i pl v) E i).buf = pl.buf :=
    hs 2 (by decide)
  have hwb : ∀ k < 3, (slotPlace (writeSlot d E i pl v) E i).wb k = pl.wb k := fun k hk ↦ by
    show wordAt _ (hdrAddr (slotPlace (writeSlot d E i pl v) E i).box k 1) = _
    rw [hbox, wordAt_eq (wordAt_writeSlot_hdr h hk (by decide : 1 < 3))]
    simp only [hdrWords, List.getD_cons_succ, List.getD_cons_zero]
  unfold slotAbs
  rw [ite_eq_left hfull]
  obtain ⟨w, tot⟩ := v
  simp only [Option.some.injEq, SlotVal.mk.injEq]
  constructor
  · funext k j
    split_ifs with hkj
    · rw [hwb k hkj.1]
      exact wordAt_eq (wordAt_writeSlot_wb h hkj.1 hkj.2)
    · exact (hvw k j hkj).symm
  · funext r t
    split_ifs with hrt
    · rw [hbuf]
      exact wordAt_eq (wordAt_writeSlot_tot h hrt.1 hrt.2)
    · exact (hvt r t hrt).symm

/-! ## A slot's state in two memories -/

/-- A byte at an offset inside a range. -/
theorem inRange_off {a : BitVec 64} {n o x : Nat} (h : o + x < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 x) := by
  unfold InRange
  rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact h

theorem wordAt_eq_of_agree {d d' : DataMem} {a : BitVec 64}
    (h : ∀ x < 8, d'.get? (a + BitVec.ofNat 64 x) = d.get? (a + BitVec.ofNat 64 x)) :
    wordAt d' a = wordAt d a := by
  unfold wordAt
  rw [wordOf_congr h]

/-- **A slot in two memories** that agree on its line and, when it is full, on its blocks: the
same fullness, blocks and state. -/
theorem slot_congr {d d' : DataMem} {E : SkipEnv} {i : Nat}
    (hs : ∀ p, InRange (slotAddr E i) 32 p → d'.get? p = d.get? p)
    (hb : SlotFull d E i → ∀ b ∈ (slotPlace d E i).blocks, ∀ p, InRange b.1 b.2 p →
      d'.get? p = d.get? p) :
    (SlotFull d' E i ↔ SlotFull d E i) ∧
      (SlotFull d E i → (slotPlace d' E i).blocks = (slotPlace d E i).blocks) ∧
      slotAbs d' E i = slotAbs d E i := by
  have hw : ∀ o, o + 8 ≤ 32 → wordAt d' (slotAddr E i + BitVec.ofNat 64 o) =
      wordAt d (slotAddr E i + BitVec.ofNat 64 o) := fun o ho ↦
    wordAt_eq_of_agree fun x hx ↦ hs _ (inRange_off (by omega) (by decide))
  have hfull : SlotFull d' E i ↔ SlotFull d E i := by
    unfold SlotFull
    rw [show slotAddr E i + 8#64 = slotAddr E i + BitVec.ofNat 64 8 from rfl, hw 8 (by decide)]
  have hbox : (slotPlace d' E i).box = (slotPlace d E i).box := by
    have := hw 0 (by decide)
    simp only [BitVec.add_zero] at this
    exact this
  have hbuf : (slotPlace d' E i).buf = (slotPlace d E i).buf := hw 16 (by decide)
  have hmem : ∀ q n, SlotFull d E i → (q, n) ∈ (slotPlace d E i).blocks → ∀ o, o + 8 ≤ n →
      wordAt d' (q + BitVec.ofNat 64 o) = wordAt d (q + BitVec.ofNat 64 o) :=
    fun q n hf hq o ho ↦ wordAt_eq_of_agree fun x hx ↦ hb hf _ hq _ (inRange_off (by omega) (by
      simp only [slotPlace, Place.blocks, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hq
      rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        simp only [boxBytes, wBytes, totBytes] <;> omega))
  have hwb : SlotFull d E i → ∀ k < 3, (slotPlace d' E i).wb k = (slotPlace d E i).wb k :=
    fun hf k hk ↦ by
      show wordAt d' (hdrAddr (slotPlace d' E i).box k 1) = wordAt d (hdrAddr (slotPlace d E i).box k 1)
      rw [hbox]
      exact hmem _ boxBytes hf (by simp [Place.blocks]) _ (by simp only [hdrOff, boxBytes]; omega)
  have hblk : SlotFull d E i → (slotPlace d' E i).blocks = (slotPlace d E i).blocks := fun hf ↦ by
    simp only [Place.blocks, hbox, hbuf, hwb hf 0 (by decide), hwb hf 1 (by decide),
      hwb hf 2 (by decide)]
  refine ⟨hfull, hblk, ?_⟩
  unfold slotAbs
  by_cases hf : SlotFull d E i
  · rw [ite_eq_left hf, ite_eq_left (hfull.mpr hf)]
    simp only [Option.some.injEq, SlotVal.mk.injEq]
    constructor
    · funext k j
      split_ifs with hkj
      · rw [hwb hf k hkj.1]
        have hk : ((slotPlace d E i).wb k, 12800) ∈ (slotPlace d E i).blocks := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp [Place.blocks]
        exact hmem _ _ hf hk _ (by omega)
      · rfl
    · funext r t
      split_ifs with hrt
      · rw [hbuf]
        exact hmem _ totBytes hf (by simp [Place.blocks]) _ (by simp only [totBytes]; omega)
      · rfl
  · rw [ite_eq_right hf, ite_eq_right (fun h ↦ hf (hfull.mp h))]

end

end ProverX64V3Clmul.KeccakGkr.Skip
