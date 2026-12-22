module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Contract
public import ProverX64V3Clmul.KeccakGkr.Skip.EffectWrite

/-!
# A slot written, and a slot read (x86-64)

The contract's effect writes the worker's slot at a placement (`writeSlot`: the slot's nine words,
then the sums' words) and reads every slot's state (`slotAbs`: its sums). On a placement whose
blocks and the slot's words are apart and do not wrap around (`PlaceOk`):

- `writeSlot_get_of`: `writeSlot` keeps every byte off the slot's words and the sums' block.
- `wordAt_writeSlot_slot`, `unredAt_writeSlot`: the slot's words and its sums read back.
- `unredOf_eq`: an unreduced element the memory holds reads back.
- `slotAbs_writeSlot`: the slot written reads back as its sums.
- `slot_congr`: two memories that agree on a slot's words and, when it is full, on its sums' block,
  give it the same fullness, placement and state.

The byte-level lemmas are `Skip`'s (`Skip.get?_putWords`, `Skip.wordAt_putWords`, …).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt putWords)

@[expose] public section

/-- The slot's words: nine. -/
abbrev slotBytes : Nat := 72

/-- **A placement fit for slot `i`'s writes**: the slot's words and the blocks do not wrap around,
and are pairwise apart. -/
structure PlaceOk (E : PartEnv) (i : Nat) (pl : Place) : Prop where
  sN : NoWrap (slotAddr E i) slotBytes
  bN : ∀ b ∈ pl.blocks, NoWrap b.1 b.2
  apart : pl.blocks.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
  sApart : ∀ b ∈ pl.blocks, Apart (slotAddr E i) slotBytes b.1 b.2

/-- The slot's nine words: the payloads' `Vec` (capacity `1`, pointer, length `1`), the rows'
(likewise), the sums' (capacity `1536`, pointer, length `1536`). -/
def slotWords (pl : Place) : ℕ → BitVec 64 :=
  fun j ↦ ([1, pl.pl, 1, 1, pl.rows, 1, 1536, pl.sums, 1536] : List (BitVec 64)).getD j 0

/-- Word `k` of an unreduced element: coefficient `k / 2`'s low (`k` even) or high word. -/
def unredWord (u : F192Unreduced) (k : Nat) : Nat :=
  (([u.d0, u.d1, u.d2].getD (k / 2) 0) >>> (64 * (k % 2))).toNat % 2 ^ 64

/-- The sums' words, as `writeSlot` writes them: word `6 n + k` is word `k` of sum `n`
(`sumWords_eq`). -/
def sumWords (s : ℕ → F192Unreduced) : ℕ → BitVec 64 := fun n ↦
  let u := s (n / 6)
  BitVec.ofNat 64 ((([u.d0, u.d1, u.d2].getD (n % 6 / 2) 0) >>> (64 * (n % 2))).toNat % 2 ^ 64)

theorem sumWords_eq (s : ℕ → F192Unreduced) {n k : Nat} (hk : k < 6) :
    (sumWords s (6 * n + k)).toNat = unredWord (s n) k := by
  simp only [sumWords, unredWord, BitVec.toNat_ofNat]
  rw [show (6 * n + k) / 6 = n by omega, show (6 * n + k) % 6 = k by omega,
    show (6 * n + k) % 2 = k % 2 by omega]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

theorem writeSlot_eq (d : DataMem) (E : PartEnv) (i : Nat) (pl : Place) (s : ℕ → F192Unreduced) :
    writeSlot d E i pl s =
      putWords (putWords d (slotAddr E i) 9 (slotWords pl)) pl.sums (6 * 1536) (sumWords s) := by
  unfold writeSlot
  rfl

theorem unredAt_iff {d : DataMem} {a : BitVec 64} {u : F192Unreduced} :
    UnredAt d a u ↔ ∀ k < 6, WordAt d (a + BitVec.ofNat 64 (8 * k)) 8 (unredWord u k) := Iff.rfl

/-- The sums' block of a placement. -/
theorem sums_mem (pl : Place) : (pl.sums, sumsBytes) ∈ pl.blocks := by simp [Place.blocks]

/-- **A placement's numbers**: the slot's words `s` and the sums `u` do not wrap around, and are
apart. -/
structure PlaceNums (s u : Nat) : Prop where
  sN : s + 72 ≤ 2 ^ 64
  uN : u + 73728 ≤ 2 ^ 64
  su : s + 72 ≤ u ∨ u + 73728 ≤ s

theorem PlaceOk.nums {E : PartEnv} {i : Nat} {pl : Place} (h : PlaceOk E i pl) :
    PlaceNums (slotAddr E i).toNat pl.sums.toNat :=
  ⟨h.sN, h.bN _ (sums_mem pl), h.sApart _ (sums_mem pl)⟩

/-- **The writes' frame**: `writeSlot` keeps every byte off the slot's words and the sums. -/
theorem writeSlot_get_of {d : DataMem} {E : PartEnv} {i : Nat} {pl : Place} {s : ℕ → F192Unreduced}
    (h : PlaceOk E i pl) {p : BitVec 64} (hs : ¬ InRange (slotAddr E i) slotBytes p)
    (hu : ¬ InRange pl.sums sumsBytes p) : (writeSlot d E i pl s).get? p = d.get? p := by
  have hn := h.nums
  rw [Skip.inRange_iff' hn.sN] at hs
  rw [Skip.inRange_iff' hn.uN] at hu
  have := hn.sN; have := hn.uN
  rw [writeSlot_eq, Skip.get?_putWords _ _ _ _ _ (by unfold NoWrap; omega),
    Skip.get?_putWords _ _ _ _ _ (by unfold NoWrap; omega), ite_eq_right hu, ite_eq_right hs]

/-- **The slot's words** read back. -/
theorem wordAt_writeSlot_slot {d : DataMem} {E : PartEnv} {i : Nat} {pl : Place}
    {s : ℕ → F192Unreduced} (h : PlaceOk E i pl) {t : Nat} (ht : t < 9) :
    WordAt (writeSlot d E i pl s) (slotAddr E i + BitVec.ofNat 64 (8 * t)) 8 (slotWords pl t).toNat := by
  have hn := h.nums
  refine wordAt_of_digits (slotWords pl t).isLt fun x hx ↦ ?_
  have hsN := hn.sN
  have hp : (slotAddr E i + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 x).toNat =
      (slotAddr E i).toNat + (8 * t + x) := by
    rw [Skip.toNat_add_nat (by rw [Skip.toNat_add_nat (by omega)]; omega),
      Skip.toNat_add_nat (by omega)]; omega
  have hin : (slotAddr E i).toNat ≤ (slotAddr E i).toNat + (8 * t + x) ∧
      (slotAddr E i).toNat + (8 * t + x) < (slotAddr E i).toNat + 8 * 9 := by omega
  have := hn.uN
  rw [writeSlot_eq, Skip.get?_putWords _ _ _ _ _ (by unfold NoWrap; omega),
    Skip.get?_putWords _ _ _ _ _ (by unfold NoWrap; omega), hp,
    ite_eq_right (Skip.nin hn.su (by omega)), ite_eq_left hin]
  exact Skip.byte_eq (by omega) hx

/-- **The sums' words** read back. -/
theorem wordAt_writeSlot_sums {d : DataMem} {E : PartEnv} {i : Nat} {pl : Place}
    {s : ℕ → F192Unreduced} (h : PlaceOk E i pl) {n : Nat} (hn : n < 6 * 1536) :
    WordAt (writeSlot d E i pl s) (pl.sums + BitVec.ofNat 64 (8 * n)) 8 (sumWords s n).toNat := by
  rw [writeSlot_eq]
  exact Skip.wordAt_putWords (by have := h.nums.uN; unfold NoWrap; omega) hn

/-- The address of word `k` of sum `n`. -/
theorem sumAddr_eq (a : BitVec 64) (n k : Nat) :
    a + BitVec.ofNat 64 (48 * n) + BitVec.ofNat 64 (8 * k) = a + BitVec.ofNat 64 (8 * (6 * n + k)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

/-- **Sum `n`** read back. -/
theorem unredAt_writeSlot {d : DataMem} {E : PartEnv} {i : Nat} {pl : Place}
    {s : ℕ → F192Unreduced} (h : PlaceOk E i pl) {n : Nat} (hn : n < 1536) :
    UnredAt (writeSlot d E i pl s) (pl.sums + BitVec.ofNat 64 (48 * n)) (s n) := by
  intro k hk
  rw [sumAddr_eq]
  have hw := wordAt_writeSlot_sums (d := d) (s := s) h (n := 6 * n + k) (by omega)
  rw [sumWords_eq s hk] at hw
  exact hw

/-- A 128-bit number is its low word or'd with its high word shifted up. -/
theorem split128 (x : BitVec 128) :
    BitVec.ofNat 128 ((x >>> 0).toNat % 2 ^ 64) ||| BitVec.ofNat 128 ((x >>> 64).toNat % 2 ^ 64) <<< 64
      = x := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hlo : (x >>> 0).toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hhi : (x >>> 64).toNat % 2 ^ 64 = x.toNat / 2 ^ 64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hhi,
    Nat.mod_eq_of_lt (by omega : (x >>> 0).toNat % 2 ^ 64 < 2 ^ 128),
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega) : x.toNat / 2 ^ 64 < 2 ^ 128),
    BitVec.ushiftRight_zero, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : x.toNat / 2 ^ 64 * 2 ^ 64 < 2 ^ 128), Nat.lor_comm, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  omega

/-- **An unreduced element read from its six words** `g k`. -/
theorem unredOf_of_words {d : DataMem} {a : BitVec 64} {g : ℕ → ℕ}
    (h : ∀ k < 6, wordOf d (a + BitVec.ofNat 64 (8 * k)) 8 = g k) :
    unredOf d a = ⟨BitVec.ofNat 128 (g 0) ||| BitVec.ofNat 128 (g 1) <<< 64,
      BitVec.ofNat 128 (g 2) ||| BitVec.ofNat 128 (g 3) <<< 64,
      BitVec.ofNat 128 (g 4) ||| BitVec.ofNat 128 (g 5) <<< 64⟩ := by
  show (⟨BitVec.ofNat 128 (wordOf d (a + BitVec.ofNat 64 (8 * 0)) 8) |||
      BitVec.ofNat 128 (wordOf d (a + BitVec.ofNat 64 (8 * 1)) 8) <<< 64,
    BitVec.ofNat 128 (wordOf d (a + BitVec.ofNat 64 (8 * 2)) 8) |||
      BitVec.ofNat 128 (wordOf d (a + BitVec.ofNat 64 (8 * 3)) 8) <<< 64,
    BitVec.ofNat 128 (wordOf d (a + BitVec.ofNat 64 (8 * 4)) 8) |||
      BitVec.ofNat 128 (wordOf d (a + BitVec.ofNat 64 (8 * 5)) 8) <<< 64⟩ : F192Unreduced) = _
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide)]

/-- **An unreduced element the memory holds** reads back. -/
theorem unredOf_eq {d : DataMem} {a : BitVec 64} {u : F192Unreduced} (h : UnredAt d a u) :
    unredOf d a = u := by
  rw [unredOf_of_words (g := unredWord u) fun k hk ↦ (h k hk).2]
  obtain ⟨d0, d1, d2⟩ := u
  show (⟨BitVec.ofNat 128 ((d0 >>> 0).toNat % 2 ^ 64) ||| BitVec.ofNat 128 ((d0 >>> 64).toNat % 2 ^ 64) <<< 64,
    BitVec.ofNat 128 ((d1 >>> 0).toNat % 2 ^ 64) ||| BitVec.ofNat 128 ((d1 >>> 64).toNat % 2 ^ 64) <<< 64,
    BitVec.ofNat 128 ((d2 >>> 0).toNat % 2 ^ 64) ||| BitVec.ofNat 128 ((d2 >>> 64).toNat % 2 ^ 64) <<< 64⟩ :
      F192Unreduced) = _
  rw [split128 d0, split128 d1, split128 d2]

/-- **The slot written reads back** as its sums, the sums zero past `1536`. -/
theorem slotAbs_writeSlot {d : DataMem} {E : PartEnv} {i : Nat} {pl : Place}
    {s : ℕ → F192Unreduced} (h : PlaceOk E i pl) (hz : ∀ n, 1536 ≤ n → s n = ⟨0, 0, 0⟩) :
    slotAbs (writeSlot d E i pl s) E i = some s := by
  have hs : ∀ t < 9, wordAt (writeSlot d E i pl s) (slotAddr E i + BitVec.ofNat 64 (8 * t)) =
      slotWords pl t := fun t ht ↦ Skip.wordAt_eq (wordAt_writeSlot_slot h ht)
  have hfull : SlotFull (writeSlot d E i pl s) E i := by
    unfold SlotFull
    have h0 := hs 0 (by decide)
    rw [show slotAddr E i + BitVec.ofNat 64 (8 * 0) = slotAddr E i by simp] at h0
    rw [h0]
    show (1 : BitVec 64) ≠ Skip.noneCap
    decide
  have hsums : (slotPlace (writeSlot d E i pl s) E i).sums = pl.sums := hs 7 (by decide)
  unfold slotAbs
  rw [ite_eq_left hfull, hsums]
  congr 1
  funext n
  split_ifs with hn
  · exact unredOf_eq (unredAt_writeSlot h hn)
  · exact (hz n (by omega)).symm

/-! ## A slot's state in two memories -/

/-- **A slot's words in two memories** that agree on them: the same fullness and placement. -/
theorem slotWords_congr {d d' : DataMem} {E : PartEnv} {i : Nat}
    (hs : ∀ p, InRange (slotAddr E i) slotBytes p → d'.get? p = d.get? p) :
    (SlotFull d' E i ↔ SlotFull d E i) ∧ slotPlace d' E i = slotPlace d E i := by
  have hw : ∀ o, o + 8 ≤ slotBytes → wordAt d' (slotAddr E i + BitVec.ofNat 64 o) =
      wordAt d (slotAddr E i + BitVec.ofNat 64 o) := fun o ho ↦
    Skip.wordAt_eq_of_agree fun x hx ↦ hs _ (Skip.inRange_off (by omega) (by decide))
  have hw0 : wordAt d' (slotAddr E i) = wordAt d (slotAddr E i) := by
    have := hw 0 (by decide)
    simp only [BitVec.add_zero] at this
    exact this
  refine ⟨by unfold SlotFull; rw [hw0], ?_⟩
  unfold slotPlace
  rw [show slotAddr E i + 8#64 = slotAddr E i + BitVec.ofNat 64 8 from rfl,
    show slotAddr E i + 32#64 = slotAddr E i + BitVec.ofNat 64 32 from rfl,
    show slotAddr E i + 56#64 = slotAddr E i + BitVec.ofNat 64 56 from rfl,
    hw 8 (by decide), hw 32 (by decide), hw 56 (by decide)]

/-- **A slot in two memories** that agree on its words and, when it is full, on its sums' block:
the same fullness, placement and state. -/
theorem slot_congr {d d' : DataMem} {E : PartEnv} {i : Nat}
    (hs : ∀ p, InRange (slotAddr E i) slotBytes p → d'.get? p = d.get? p)
    (hu : SlotFull d E i → ∀ p, InRange (slotPlace d E i).sums sumsBytes p → d'.get? p = d.get? p) :
    (SlotFull d' E i ↔ SlotFull d E i) ∧ slotPlace d' E i = slotPlace d E i ∧
      slotAbs d' E i = slotAbs d E i := by
  obtain ⟨hfull, hpl⟩ := slotWords_congr hs
  refine ⟨hfull, hpl, ?_⟩
  unfold slotAbs
  by_cases hf : SlotFull d E i
  · rw [ite_eq_left hf, ite_eq_left (hfull.mpr hf), hpl]
    congr 1
    funext n
    split_ifs with hn
    · have hk : ∀ k < 6, wordOf d' ((slotPlace d E i).sums + BitVec.ofNat 64 (48 * n) +
          BitVec.ofNat 64 (8 * k)) 8 = wordOf d ((slotPlace d E i).sums + BitVec.ofNat 64 (48 * n) +
          BitVec.ofNat 64 (8 * k)) 8 := fun k hk ↦ wordOf_congr fun x hx ↦ by
        rw [sumAddr_eq]
        exact hu hf _ (Skip.inRange_off (o := 8 * (6 * n + k)) (x := x)
          (by unfold sumsBytes; omega) (by decide))
      rw [unredOf_of_words hk, unredOf_of_words fun _ _ ↦ rfl]
    · rfl
  · rw [ite_eq_right hf, ite_eq_right (fun h ↦ hf (hfull.mp h))]

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
