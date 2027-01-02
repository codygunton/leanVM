module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayWalks
import ProverAsm.Heavy

/-!
# The values of the payloads' loop (x86-64)

- `embW w t`: word `t < 16` of `embed`'s eight registers on the words `w`; `packS_eval`: `packS`'s value. `pkS_eval`: a pack of these words is `embedR`'s.
- `prodS_eval`: `prodS` is the model's product of a pack. `part_word`: a word that is made of two products as `isPack` says is `partPack`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.KeccakGkr.Clmul ProverAsm.Model.KeccakGkr.Callees
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
open ProverX64V3Clmul.KeccakGkr.Skip.Stage

@[expose] public section

/-- Word `t < 16` of the eight registers that `embed` leaves for the words `w`. -/
def embW (w : ℕ → BitVec 64) (t : ℕ) : BitVec 64 := (embedVectors w (t / 2)).lane 64 (t % 2)

/-- Pack `q`'s dword of the word `x`, zero-extended. -/
def dwOf (q : ℕ) (x : BitVec 64) : BitVec 64 := if q % 2 = 0 then ext .W32 (low .W32 x) else x >>> 32

end

public section

theorem dwOf_xor (q : ℕ) (x y : BitVec 64) : dwOf q (x ^^^ y) = dwOf q x ^^^ dwOf q y := by
  unfold dwOf
  split
  · simp [ext, low, BitVec.setWidth_xor]
  · exact BitVec.ushiftRight_xor_distrib ..

theorem dwOf_embW (w : ℕ → BitVec 64) (q : ℕ) : dwOf q (embW w (q / 2)) = (embedR w q).setWidth 64 := by
  have h := ProverAsm.Lanes.lane_lane (embedVectors w (q / 4)) 32 2 (q / 2 % 2) (q % 2) (Nat.mod_lt _ (by decide))
  rw [show 2 * (q / 2 % 2) + q % 2 = q % 4 by omega] at h
  unfold embW embedR dwOf
  rw [show q / 2 / 2 = q / 4 by omega, ← h]
  refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one q with e | e
  · simp [e, ext, low, Width.bits, BitVec.lane]
  · simp only [e, one_ne_zero, ↓reduceIte, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.lane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32, show ¬ 32 + i < 64 by omega]

variable [Kraken.Labels] {env : Env}

theorem loadA_ok {r : Nat} {w : ℕ → BitVec 64} (hw : ∀ i < 8, (Sym.load r (8 * i) 8).eval env = w i) {h : Nat} (hh : h < 2) :
    VecOk env (loadA r h) (load4 w (4 * h)) := by
  refine VecOk.mkLanes 4 rfl fun j hj ↦ ?_
  rw [lane64_eq_lane, load4]
  refine (lane_ofLanes .W256 .W64 _ _ j (lt_lanes (w := .W256) hj)).trans ?_
  rw [show 32 * h + 8 * j = 8 * (4 * h + j) by omega, hw _ (by omega)]

/-- **One half of `embed_vectors`**, as `vecOk_embHalf` has it. -/
theorem vecOk_embHalfP {words : ℕ → BitVec 64} {half : ℕ} {A : List Sym} (hA : VecOk env A (load4 words (4 * half))) :
    VecOk env (embHalfP A).1 (embedHalf words half).1 ∧ VecOk env (embHalfP A).2 (embedHalf words half).2 := by
  have h0 := vecOk_andL (vecOk_c15 env) hA
  have h1 := vecOk_andL (vecOk_c15 env) (vecOk_shrW (c := 4) hA)
  rw [BitVec.and_comm] at h0 h1
  have hlk : ∀ k h, 4 * k + 2 * h + 1 < 12 → VecOk env (lkS (andL c15L A) (andL c15L (shrW 4 A)) k h) (lkReg words half k h) :=
    fun k h hk ↦ vecOk_lkS h0 h1 hk
  have hlow := vecOk_orL
    (vecOk_xorL (vecOk_andL (vecOk_mff00 env) (hlk 1 1 (by decide))) (vecOk_shlW (c := 8) (hlk 1 0 (by decide))))
    (vecOk_xorL (vecOk_andL (vecOk_m00ff env) (hlk 0 0 (by decide))) (vecOk_shrW (c := 8) (hlk 0 1 (by decide))))
  have hhigh := vecOk_xorL (vecOk_shrW (c := 8) (hlk 2 1 (by decide))) (vecOk_andL (vecOk_m00ff env) (hlk 2 0 (by decide)))
  rw [← lowReg_code] at hlow
  rw [← highReg_code] at hhigh
  exact ⟨vecOk_unpack false hlow hhigh, vecOk_unpack true hlow hhigh⟩

/-- **`packS` is `embed`'s word.** -/
theorem packS_eval {r : Nat} {w : ℕ → BitVec 64} (hw : ∀ i < 8, (Sym.load r (8 * i) 8).eval env = w i) {t : Nat} (ht : t < 16) :
    (packS r t).eval env = embW w t := by
  obtain ⟨h1, h2⟩ := vecOk_embHalfP (loadA_ok hw (h := t / 8) (by omega))
  have e : packS r t = vlaneAt (if t / 2 % 2 = 0 then (embHalfP (loadA r (t / 8))).1 else (embHalfP (loadA r (t / 8))).2) (2 * (t / 2 % 4 / 2) + t % 2) := rfl
  have e' : embW w t = ((if t / 2 % 4 % 2 = 0 then (embedHalf w (t / 2 / 4)).1 else (embedHalf w (t / 2 / 4)).2).lane 128 (t / 2 % 4 / 2)).lane 64 (t % 2) := rfl
  rw [e, e', ProverAsm.Lanes.lane_lane_128 _ _ _ (by omega), show t / 2 / 4 = t / 8 by omega, show t / 2 % 4 % 2 = t / 2 % 2 by omega]
  clear e e'
  generalize embHalfP (loadA r (t / 8)) = fs at h1 h2 ⊢
  generalize embedHalf w (t / 8) = gs at h1 h2 ⊢
  have hj : 64 * (2 * (t / 2 % 4 / 2) + t % 2) < 256 := by omega
  by_cases h : t / 2 % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]; exact (h1 _ hj).symm
  · rw [ite_eq_right h, ite_eq_right h]; exact (h2 _ hj).symm

theorem pkS_dw (s : Nat → Sym) (q : Nat) : (pkS s q).eval env = dwOf q ((s (q / 2)).eval env) := by
  unfold pkS dwOf
  split
  · rfl
  · show ext .W64 ((low .W64 _).ushiftRight (shiftCount .W64 (BitVec.ofNat 64 32))) = _
    rw [low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 32) = 32 by decide]
    rfl

/-- **`prodS` is the product of pack `q`.** -/
theorem prodS_eval {a b c : Nat} {wa wb wc : ℕ → BitVec 64} (ha : ∀ t < 16, (Sym.load 0 (a + 8 * t) 8).eval env = embW wa t)
    (hb : ∀ t < 16, (Sym.load 0 (b + 8 * t) 8).eval env = embW wb t) (hc : ∀ t < 16, (Sym.load 0 (c + 8 * t) 8).eval env = embW wc t) {q : Nat} (hq : q < 32) :
    (prodS a b c q).eval env = products (embedR wa) (embedR wb) (embedR wc) q := by
  rw [products_eq _ _ _ hq, productAt]
  have h : (prodS a b c q).eval env = (BitVec.clmul ((pkS (fun t ↦ .load 0 (b + 8 * t) 8) q).eval env) ((pkS (fun t ↦ .load 0 (c + 8 * t) 8) q).eval env)).setWidth 64 ^^^
      (BitVec.clmul ((pkS (fun t ↦ .bin .xor .W64 (.load 0 (c + 8 * t) 8) (.load 0 (a + 8 * t) 8)) q).eval env) 0xb1b9b1#64).setWidth 64 := rfl
  rw [h, pkS_dw, pkS_dw, pkS_dw, hb _ (by omega), hc _ (by omega)]
  have e : (Sym.bin .xor .W64 (.load 0 (c + 8 * (q / 2)) 8) (.load 0 (a + 8 * (q / 2)) 8)).eval env = embW wa (q / 2) ^^^ embW wc (q / 2) := by
    rw [← ha _ (by omega), ← hc _ (by omega), BitVec.xor_comm]
    rfl
  rw [e, dwOf_xor, dwOf_embW, dwOf_embW, dwOf_embW, ← BitVec.setWidth_xor, lo, BitVec.setWidth_xor, BitVec.setWidth_xor]
  rfl

/-- The word that `isPack` describes. -/
theorem isPack_eval {p : Nat → Sym} {i : Nat} {s : Sym} (h : isPack p i s = true) :
    s.eval env = (p (packOf i).1.1).eval env >>> (packOf i).1.2 ||| (p (packOf i).2.1).eval env <<< (packOf i).2.2 := by
  have hsc : ∀ n < 64, shiftCount .W64 (BitVec.ofNat 64 n) = n := by decide
  have hn : (packOf i).1.2 < 64 ∧ (packOf i).2.2 < 64 := by
    unfold packOf
    dsimp only
    split
    · simp
    · split <;> simp
  have hl : ∀ (a : Sym) (n : Nat), n < 64 → (Sym.bin .shl .W64 a (.lit n)).eval env = a.eval env <<< n := fun a n hn ↦ by
    show ext .W64 (low .W64 _ <<< shiftCount .W64 (BitVec.ofNat 64 n)) = _
    rw [low_W64, ext_W64, hsc n hn]
  have hr : ∀ (a : Sym) (n : Nat), n < 64 → (Sym.bin .shr .W64 a (.lit n)).eval env = a.eval env >>> n := fun a n hn ↦ by
    show ext .W64 ((low .W64 _).ushiftRight (shiftCount .W64 (BitVec.ofNat 64 n))) = _
    rw [low_W64, ext_W64, hsc n hn]
    rfl
  have ho : ∀ a b : Sym, (Sym.bin .or .W64 a b).eval env = a.eval env ||| b.eval env := fun a b ↦ by
    show ext .W64 (low .W64 _ ||| low .W64 _) = _
    rw [low_W64, low_W64, ext_W64]
  unfold isPack at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [h1, h2, ho, hr _ _ hn.1, hl _ _ hn.2, XorForm.eval_eq_of_check env h3, XorForm.eval_eq_of_check env h4]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [h1, h2, ho, hl _ _ hn.2, XorForm.eval_eq_of_check env h3, XorForm.eval_eq_of_check env h4, BitVec.ushiftRight_zero]
  · cases h

omit [Kraken.Labels] in
/-- **A word of a payload.** -/
theorem part_word {p : Nat → BitVec 64} {i : Nat} :
    BitVec.ofNat 64 (partPack (fun q ↦ (p q).toNat) i) = p (packOf i).1.1 >>> (packOf i).1.2 ||| p (packOf i).2.1 <<< (packOf i).2.2 := by
  have key : ∀ (x y : BitVec 64) (a b : Nat), BitVec.ofNat 64 ((x.toNat >>> a ||| y.toNat <<< b) % 2 ^ 64) = x >>> a ||| y <<< b := fun x y a b ↦ by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.or_mod_two_pow,
      Nat.mod_eq_of_lt (a := x.toNat >>> a) (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.isLt)]
  unfold partPack packOf
  dsimp only
  split
  · rw [← key]; rfl
  · split <;> exact key _ _ _ _

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
