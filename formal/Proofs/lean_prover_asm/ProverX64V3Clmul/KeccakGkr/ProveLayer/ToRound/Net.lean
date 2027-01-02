module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Bits
public import ProverAsm.Model.KeccakGkr.Power.RowMaps
import ProverAsm.Heavy

/-!
# Words whose bits are bits of other words (x86-64)

- `bitsAt`: a walk left a word at a place whose bit `b` is the bit `f b` of a load; `bitsAt_word`;
- `matrixOf_bit`: each bit of `RowMaps::new`'s matrix is a bit of an image.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.SlotSlices (Bit bitVal xval)
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.Trace (wordAt_of_bytesAt)

@[expose] public section

/-- **The word at byte `o` of region `r` has the bits `f`.** -/
def bitsAt (S : SState) (r o : Nat) (f : Nat → Bit) : Bool := match findWrite r o S.mem with
  | some (v, _) => wroteAt r o 8 v S.mem && (List.range 64).all fun b ↦ bnx 64 v b == some [f b]
  | none => false

end

public section

/-- A word whose bits are those of `n` is `n`. -/
theorem bitsAt_word [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o : Nat} {f : Nat → Bit} (h : bitsAt S r o f = true) {b : Region} (hb : env.regions[r]? = some b) (ho : o + 8 ≤ b.2)
    {n : Nat} (hn : ∀ i < 64, bitVal env (f i) = n.testBit i) (hl : ∀ i, 64 ≤ i → n.testBit i = false) : WordAt m.dmem (b.1 + BitVec.ofNat 64 o) 8 n := by
  unfold bitsAt at h
  split at h
  · rename_i v _ _
    rw [Bool.and_eq_true] at h
    have hw := wordAt_of_bytesAt (hm.bytesAt_write (r := r) (b := b.1) (sz := b.2) hb ho (wroteAt_get h.1))
    have e : (v.eval env).toNat = n := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 64
      · have := bnx_sound (env := env) 64 v i _ hi (beq_iff_eq.1 (List.all_eq_true.1 h.2 i (List.mem_range.2 hi)))
        rw [BitVec.testBit_toNat, this, ← hn i hi]
        simp [xval]
      · rw [hl i (by omega), BitVec.testBit_toNat, BitVec.getLsbD_of_ge _ _ (by omega)]
    rwa [e] at hw
  · cases h

/-! ## The matrices -/

theorem tb_or (l : List Nat) (g : Nat → Nat) : ∀ (x i : Nat), (l.foldl (fun m k ↦ m ||| g k) x).testBit i = (x.testBit i || l.any fun k ↦ (g k).testBit i) := by
  induction l with
  | nil => intro x i; simp
  | cons k l ih => intro x i; rw [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem imageBit_bit (img : Nat → Nat) (image n c : Nat) : (imageBit img image n).testBit c = (decide (c = 0) && (img (n / 64 * 256 + image)).testBit (n % 64)) := by
  unfold imageBit
  rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : c = 0
  · subst h; simp
  · have h1 : ¬c < 1 := by omega
    simp [h, h1]

/-- **A bit of a matrix is a bit of an image.** -/
theorem matrixOf_bit (img : Nat → Nat) (t o i : Nat) :
    (matrixOf img t o).testBit i = (decide (i < 64) && (img ((8 * o + (7 - i / 8)) / 64 * 256 + (16 * (t / 2) + 8 * (t % 2) + i % 8))).testBit ((8 * o + (7 - i / 8)) % 64)) := by
  unfold matrixOf
  rw [tb_or, Nat.zero_testBit, Bool.false_or, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, Nat.testBit_shiftLeft, tb_or, Nat.zero_testBit, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, imageBit_bit]
  constructor
  · rintro ⟨k, hk, h1, c, hc, h2, h3, h4⟩
    obtain rfl : k = 7 - i / 8 := by omega
    obtain rfl : c = i % 8 := by omega
    exact ⟨by omega, h4⟩
  · rintro ⟨hi, h⟩
    exact ⟨7 - i / 8, by omega, by omega, i % 8, by omega, by omega, by omega, h⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.bitsAt_word
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.matrixOf_bit
