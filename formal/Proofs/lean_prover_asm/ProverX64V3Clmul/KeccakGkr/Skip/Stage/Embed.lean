module

public import ProverX64V3Clmul.KeccakGkr.Skip.StageSpec
public import ProverAsm.Model.KeccakGkr.Clmul.Embed
public import Elf.X64.Sym.Sound.VecOps
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.Skip.StageSpec

/-!
# `avx2::embed` as the symbolic executor writes it (x86-64)

The staging loop's body (`b57`, `skip_clmul.rs:120`) embeds one block position's eight words into
its 32 packs (`kernels::embed`, `avx2::embed` inlined): the nibbles of the words, sixteen `vpshufb`
lookups in the `NIBBLES` tables (`.LCPI236_1` to `.LCPI236_14`), the bytes shifted into place in
16-bit lanes and masked (the masks at `RSP + 3680` and `RSP + 3712`), and the halves interleaved
(`vpunpck{l,h}wd`). `packH` builds the value the executor gives each pack, from the lanes of the
position's words (`blockLanes`): the same lane functions the executor's steps use, in the order of
the code.

`packH_eval`: on words that are the block's, pack `q`'s value is `embedR`'s, zero-extended. It is
proved once, through the executor's lane lemmas (`VecOk`) and the model of `Embed.lean`; the walks
check each pack's value is `packH`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.KeccakGkr.Clmul ProverAsm.Lanes

@[expose] public section

/-! ## The builder -/

/-- Bytes as a little-endian number. -/
def leVal (bs : List UInt8) : Nat := bs.foldr (fun b acc ↦ b.toNat + 256 * acc) 0

/-- `.LCPI236_<n>`'s four words, literal. -/
def lcpiLanes (n : Nat) : List Sym :=
  mkLanes 4 fun t ↦ .lit (leVal (((lcpiBytes n).drop (8 * t)).take 8))

/-- The constant that holds `NIBBLES[i]` (`i < 12`). -/
def lcpiOf (i : Nat) : Nat := [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14].getD i 0

def xorL (a b : List Sym) : List Sym := zipL 4 (mkBin .xor .W64) a b
def andL (a b : List Sym) : List Sym := zipL 4 (mkBin .and .W64) a b
def orL (a b : List Sym) : List Sym := zipL 4 (mkBin .or .W64) a b
/-- `vpsrlw` and `vpsllw` by `c`. -/
def shrW (c : Nat) (a : List Sym) : List Sym := (shiftLanes false .W16 4 c a).getD []
def shlW (c : Nat) (a : List Sym) : List Sym := (shiftLanes true .W16 4 c a).getD []

/-- `vpbroadcastb .LCPI236_15`: `0x0f` in every byte. -/
def c15L : List Sym := mkLanes 4 fun _ ↦ rep8 (mkUn .trunc .W8 (.lit 15))
/-- The masks at `RSP + 3712` (`0x00ff` in every word) and `RSP + 3680` (`0xff00`). -/
def m00ffL : List Sym := mkLanes 4 fun _ ↦ .lit 0x00ff00ff00ff00ff
def mff00L : List Sym := mkLanes 4 fun _ ↦ .lit 0xff00ff00ff00ff00

/-- `look(k, h)` on the nibbles `n0`, `n1`: the lookups of the low nibbles in `NIBBLES[4k + 2h]`
and of the high ones in `NIBBLES[4k + 2h + 1]`, `xor`ed. -/
def lkS (n0 n1 : List Sym) (k h : Nat) : List Sym :=
  xorL (shufLanes 4 (lcpiLanes (lcpiOf (4 * k + 2 * h + 1))) n1)
    (shufLanes 4 (lcpiLanes (lcpiOf (4 * k + 2 * h))) n0)

/-- One half of `embed_vectors` on the lanes `A` of four words: `first` and `second`. -/
def embHalfS (A : List Sym) : List Sym × List Sym :=
  let n0 := andL A c15L
  let n1 := andL (shrW 4 A) c15L
  let lk := lkS n0 n1
  let low := orL (xorL (andL mff00L (lk 1 1)) (shlW 8 (lk 1 0)))
    (xorL (andL m00ffL (lk 0 0)) (shrW 8 (lk 0 1)))
  let high := xorL (shrW 8 (lk 2 1)) (andL m00ffL (lk 2 0))
  ((unpackLanes false .W16 4 low high).getD [], (unpackLanes true .W16 4 low high).getD [])

/-- The high 128 bits of four lanes (`vextracti128 $1`). -/
def hiLanes (a : List Sym) : List Sym := mkLanes 2 fun i ↦ vlaneAt (mkLanes 4 (vlaneAt a)) (2 + i)

/-- Pack `q < 32` from the two halves: dword `q mod 4` of register `q / 4`. -/
def packH (hA hB : List Sym × List Sym) (q : Nat) : Sym :=
  let i := q / 4
  let h := if i < 4 then hA else hB
  let ls := if i % 2 = 0 then h.1 else h.2
  let ls := if i % 4 / 2 = 0 then ls else hiLanes ls
  if q % 4 = 0 then truncTo .W32 (vlaneAt ls 0) else dword ls (q % 4)

/-- The lanes of position `p`'s words `0..3` (`hi = false`) or `4..7` in the block (region `5`). -/
def blockLanes (p : Nat) (hi : Bool) : List Sym :=
  mkLanes 4 fun t ↦ .load 5 (64 * p + (if hi then 32 else 0) + 8 * t) 8

/-- Pack `q` of position `p`, as the walks check it. -/
def packAt (p q : Nat) : Sym :=
  packH (embHalfS (blockLanes p false)) (embHalfS (blockLanes p true)) q

end

/-! ## The constants -/

public section

/-- The constants are the tables and masks of `Embed.lean`, word by word. -/
theorem lcpi_lanes : ∀ i < 12, ∀ j < 4,
    lane64 (bcast (nibTable i)) j = BitVec.ofNat 64 (leVal (((lcpiBytes (lcpiOf i)).drop (8 * j)).take 8)) := by
  heavy_decide

theorem mask_lanes : ∀ j < 4,
    lane64 (splat16 0x00ff#16) j = BitVec.ofNat 64 0x00ff00ff00ff00ff ∧
      lane64 (splat16 0xff00#16) j = BitVec.ofNat 64 0xff00ff00ff00ff00 := by
  heavy_decide

section
variable [Kraken.Labels] (env : Env)

theorem vecOk_lcpi {i : Nat} (hi : i < 12) : VecOk env (lcpiLanes (lcpiOf i)) (bcast (nibTable i)) :=
  VecOk.mkLanes 4 rfl fun j hj ↦ lcpi_lanes i hi j hj

theorem vecOk_m00ff : VecOk env m00ffL (splat16 0x00ff#16) :=
  VecOk.mkLanes 4 rfl fun j hj ↦ (mask_lanes j hj).1

theorem vecOk_mff00 : VecOk env mff00L (splat16 0xff00#16) :=
  VecOk.mkLanes 4 rfl fun j hj ↦ (mask_lanes j hj).2

theorem vecOk_c15 : VecOk env c15L (splat8 0x0f#8) :=
  vecOk_bcastb (w := .W256) (.lit 15) 0x0f#8 rfl (by decide)

/-! ## The operations -/

variable {env}

theorem vecOk_shufLanes {la lm : List Sym} {x m : BitVec 256} (ha : VecOk env la x)
    (hm : VecOk env lm m) : VecOk env (shufLanes 4 la lm) (x.shuffleBytes m) := by
  unfold shufLanes
  cases hl : litLanes (mkLanes 4 (vlaneAt lm)) with
  | some ms => exact vecOk_shuffleBytes (w := .W256) ha hm hl
  | none => exact vecOk_shuffleBytesSym (w := .W256) ha hm

theorem vecOk_shrW {c : Nat} {la : List Sym} {x : BitVec 256} (ha : VecOk env la x) :
    VecOk env (shrW c la) (srl16 c x) := by
  have h := vecOk_shiftLanes16 (w := .W256) (left := false) (c := c) (la := la) (r := shrW c la) rfl ha
    (by decide)
  unfold srl16
  convert h using 2
  funext y
  simp only [shiftFn, Width.bits, Bool.cond_false]

theorem vecOk_shlW {c : Nat} {la : List Sym} {x : BitVec 256} (ha : VecOk env la x) :
    VecOk env (shlW c la) (sll16 c x) := by
  have h := vecOk_shiftLanes16 (w := .W256) (left := true) (c := c) (la := la) (r := shlW c la) rfl ha
    (by decide)
  unfold sll16
  convert h using 2
  funext y
  simp only [shiftFn, Width.bits, Bool.cond_true]

theorem vecOk_xorL {la lb : List Sym} {a b : BitVec 256} (ha : VecOk env la a) (hb : VecOk env lb b) :
    VecOk env (xorL la lb) (a ^^^ b) := vecOk_xor 4 rfl ha hb

theorem vecOk_andL {la lb : List Sym} {a b : BitVec 256} (ha : VecOk env la a) (hb : VecOk env lb b) :
    VecOk env (andL la lb) (a &&& b) := vecOk_and 4 rfl ha hb

theorem vecOk_orL {la lb : List Sym} {a b : BitVec 256} (ha : VecOk env la a) (hb : VecOk env lb b) :
    VecOk env (orL la lb) (a ||| b) := vecOk_or 4 rfl ha hb

theorem vecOk_unpack (high : Bool) {la lb : List Sym} {a b : BitVec 256} (ha : VecOk env la a)
    (hb : VecOk env lb b) :
    VecOk env ((unpackLanes high .W16 4 la lb).getD []) (BitVec.unpack .W16 high a b) :=
  vecOk_unpackW16 (w := .W256) rfl ha hb (by decide)

end

/-! ## The masks moved -/

theorem allOnes_ff : (0x00ff#16).lane 8 0 = BitVec.allOnes 8 := by decide
theorem zero_ff : (0x00ff#16).lane 8 1 = 0#8 := by decide
theorem allOnes_ff' : (0xff00#16).lane 8 1 = BitVec.allOnes 8 := by decide
theorem zero_ff' : (0xff00#16).lane 8 0 = 0#8 := by decide

section Half
variable (words : ℕ → BitVec 64) (half : ℕ)

/-- **`low` as the code computes it**: the masks taken before the shifted bytes are `xor`ed in. -/
theorem lowReg_code : lowReg words half =
    ((splat16 0xff00#16 &&& lkReg words half 1 1) ^^^ sll16 8 (lkReg words half 1 0)) |||
      ((splat16 0x00ff#16 &&& lkReg words half 0 0) ^^^ srl16 8 (lkReg words half 0 1)) := by
  refine eq_of_lane_eq 8 32 fun j hj ↦ ?_
  obtain ⟨p, b, hb, rfl⟩ : ∃ p b, b < 2 ∧ j = 2 * p + b := ⟨j / 2, j % 2, by omega, by omega⟩
  have hp : p < 16 := by omega
  have s0 := byte_splat16 0x00ff#16 hp hb
  have s1 := byte_splat16 0xff00#16 hp hb
  simp only [lowReg, lane_or, lane_and, lane_xor, s0, s1]
  interval_cases b
  · simp only [Nat.add_zero] at *
    rw [(byte_srl8 _ hp).1, (byte_sll8 _ hp).1, allOnes_ff, zero_ff']
    simp only [BitVec.and_allOnes, BitVec.allOnes_and, BitVec.and_zero, BitVec.zero_and,
      BitVec.xor_zero, BitVec.zero_xor, BitVec.or_zero, BitVec.zero_or]
  · rw [(byte_srl8 _ hp).2, (byte_sll8 _ hp).2, zero_ff, allOnes_ff']
    simp only [BitVec.and_allOnes, BitVec.allOnes_and, BitVec.and_zero, BitVec.zero_and,
      BitVec.xor_zero, BitVec.zero_xor, BitVec.or_zero, BitVec.zero_or, BitVec.xor_comm]

/-- **`high` as the code computes it.** -/
theorem highReg_code : highReg words half =
    srl16 8 (lkReg words half 2 1) ^^^ (splat16 0x00ff#16 &&& lkReg words half 2 0) := by
  refine eq_of_lane_eq 8 32 fun j hj ↦ ?_
  obtain ⟨p, b, hb, rfl⟩ : ∃ p b, b < 2 ∧ j = 2 * p + b := ⟨j / 2, j % 2, by omega, by omega⟩
  have hp : p < 16 := by omega
  have s0 := byte_splat16 0x00ff#16 hp hb
  simp only [highReg, lane_and, lane_xor, s0]
  interval_cases b
  · simp only [Nat.add_zero] at *
    rw [(byte_srl8 _ hp).1, allOnes_ff]
    simp only [BitVec.and_allOnes, BitVec.allOnes_and, BitVec.xor_comm]
  · rw [(byte_srl8 _ hp).2, zero_ff]
    simp only [BitVec.and_zero, BitVec.zero_and, BitVec.xor_zero]

end Half

section
variable [Kraken.Labels] {env : Env}

theorem vecOk_lkS {n0 n1 : List Sym} {nib0 nib1 : BitVec 256} (h0 : VecOk env n0 nib0)
    (h1 : VecOk env n1 nib1) {k h : Nat} (hk : 4 * k + 2 * h + 1 < 12) :
    VecOk env (lkS n0 n1 k h) (look nib0 nib1 k h) := by
  rw [look, BitVec.xor_comm]
  exact vecOk_xorL (vecOk_shufLanes (vecOk_lcpi env hk) h1)
    (vecOk_shufLanes (vecOk_lcpi env (by omega)) h0)

/-- **One half of `embed_vectors`**, on the lanes of words `4 half .. 4 half + 3`. -/
theorem vecOk_embHalf {words : ℕ → BitVec 64} {half : ℕ} {A : List Sym}
    (hA : VecOk env A (load4 words (4 * half))) :
    VecOk env (embHalfS A).1 (embedHalf words half).1 ∧
      VecOk env (embHalfS A).2 (embedHalf words half).2 := by
  have h0 := vecOk_andL hA (vecOk_c15 env)
  have h1 := vecOk_andL (vecOk_shrW (c := 4) hA) (vecOk_c15 env)
  have hlk : ∀ k h, 4 * k + 2 * h + 1 < 12 →
      VecOk env (lkS (andL A c15L) (andL (shrW 4 A) c15L) k h) (lkReg words half k h) :=
    fun k h hk ↦ vecOk_lkS h0 h1 hk
  have hlow : VecOk env (orL (xorL (andL mff00L (lkS (andL A c15L) (andL (shrW 4 A) c15L) 1 1))
      (shlW 8 (lkS (andL A c15L) (andL (shrW 4 A) c15L) 1 0)))
      (xorL (andL m00ffL (lkS (andL A c15L) (andL (shrW 4 A) c15L) 0 0))
        (shrW 8 (lkS (andL A c15L) (andL (shrW 4 A) c15L) 0 1)))) (lowReg words half) := by
    rw [lowReg_code]
    exact vecOk_orL
      (vecOk_xorL (vecOk_andL (vecOk_mff00 env) (hlk 1 1 (by decide)))
        (vecOk_shlW (hlk 1 0 (by decide))))
      (vecOk_xorL (vecOk_andL (vecOk_m00ff env) (hlk 0 0 (by decide)))
        (vecOk_shrW (hlk 0 1 (by decide))))
  have hhigh : VecOk env (xorL (shrW 8 (lkS (andL A c15L) (andL (shrW 4 A) c15L) 2 1))
      (andL m00ffL (lkS (andL A c15L) (andL (shrW 4 A) c15L) 2 0))) (highReg words half) := by
    rw [highReg_code]
    exact vecOk_xorL (vecOk_shrW (hlk 2 1 (by decide)))
      (vecOk_andL (vecOk_m00ff env) (hlk 2 0 (by decide)))
  exact ⟨vecOk_unpack false hlow hhigh, vecOk_unpack true hlow hhigh⟩

/-- The block's words as lanes. -/
theorem vecOk_blockLanes {block : ℕ → BitVec 64} {p : Nat} {hi : Bool}
    (hb : ∀ t < 8, (Sym.load 5 (64 * p + 8 * t) 8).eval env = block (8 * p + t)) :
    VecOk env (blockLanes p hi) (load4 (words block p) (if hi then 4 else 0)) := by
  refine VecOk.mkLanes 4 rfl fun j hj ↦ ?_
  rw [lane64_eq_lane, load4, ProverAsm.Lanes.lane_ofLanes .W256 .W64 _ _ j (by simpa using hj)]
  have := hb ((if hi then 4 else 0) + j) (by cases hi <;> simp <;> omega)
  simp only [words]
  rw [← this]
  congr 2
  cases hi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Dword `k < 4` of lanes that hold a 256-bit `x`, zero-extended. -/
theorem eval_dword_of {ls : List Sym} {n : Nat} {x : BitVec n} (hx : VecOk env ls x) (hn : 128 ≤ n)
    {k : Nat} (hk : k < 4) :
    (if k = 0 then truncTo .W32 (vlaneAt ls 0) else dword ls k).eval env = (x.lane 32 k).setWidth 64 := by
  have hl : ∀ j < 2, (vlaneAt ls j).eval env = x.lane 64 j := fun j hj ↦ (hx j (by omega)).symm
  have h32 : ∀ j < 2, ∀ t < 2, (x.lane 64 j).lane 32 t = x.lane 32 (2 * j + t) :=
    fun j _ t ht ↦ ProverAsm.Lanes.lane_lane x 32 2 j t ht
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  split
  · subst_vars
    rw [eval_truncTo, hl 0 (by decide)]
    have := h32 0 (by decide) 0 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [← this]
    simp [ext, low, BitVec.lane, Width.bits, hi]
  · unfold dword
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [h, eval_halfLane0, hl _ (by omega)]
      have := h32 (k / 2) (by omega) 0 (by decide)
      rw [show 2 * (k / 2) + 0 = k by omega] at this
      rw [← this]
      simp [ext, low, BitVec.lane, Width.bits]
    · rw [h, eval_halfLane1, hl _ (by omega)]
      have := h32 (k / 2) (by omega) 1 (by decide)
      rw [show 2 * (k / 2) + 1 = k by omega] at this
      rw [← this]
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, getLsbD_lane]
      by_cases h32' : i < 32
      · simp [h32', hi]
      · simp only [h32', decide_false, Bool.false_and, Bool.and_false]
        rw [decide_eq_false (by omega), Bool.false_and]

/-- **Pack `q` from two halves** that hold `embed_vectors`' halves on `words`. -/
theorem packH_eval {HA HB : List Sym × List Sym} {words : ℕ → BitVec 64} {q : Nat} (hq : q < 32)
    (hA1 : VecOk env HA.1 (embedHalf words 0).1) (hA2 : VecOk env HA.2 (embedHalf words 0).2)
    (hB1 : VecOk env HB.1 (embedHalf words 1).1) (hB2 : VecOk env HB.2 (embedHalf words 1).2) :
    (packH HA HB q).eval env = (embedR words q).setWidth 64 := by
  -- The 256-bit register `q / 4` is in: `first` or `second` of its half.
  have hsel : VecOk env (if q / 4 % 2 = 0 then (if q / 4 < 4 then HA else HB).1
      else (if q / 4 < 4 then HA else HB).2)
      (if q / 4 % 4 % 2 = 0 then (embedHalf words (q / 4 / 4)).1
        else (embedHalf words (q / 4 / 4)).2) := by
    have e : q / 4 % 4 % 2 = q / 4 % 2 := by omega
    rw [e]
    by_cases h4 : q / 4 < 4
    · have e2 : q / 4 / 4 = 0 := by omega
      rw [e2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h4)]
      by_cases h2 : q / 4 % 2 = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]; exact hA1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]; exact hA2
    · have e2 : q / 4 / 4 = 1 := by omega
      rw [e2]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
      by_cases h2 : q / 4 % 2 = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]; exact hB1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]; exact hB2
  -- Its 128-bit half.
  have hreg : VecOk env (if q / 4 % 4 / 2 = 0 then
      (if q / 4 % 2 = 0 then (if q / 4 < 4 then HA else HB).1 else (if q / 4 < 4 then HA else HB).2)
      else hiLanes (if q / 4 % 2 = 0 then (if q / 4 < 4 then HA else HB).1
        else (if q / 4 < 4 then HA else HB).2)) (embedVectors words (q / 4)) := by
    unfold embedVectors
    split
    · rename_i h0
      rw [h0]
      intro j hj
      rw [lane64_eq_lane, ProverAsm.Lanes.lane_lane_128 _ 0 j (by omega), Nat.mul_zero, Nat.zero_add]
      exact hsel j (by omega)
    · rw [show q / 4 % 4 / 2 = 1 by omega]
      exact vecOk_extract128 1 hsel
  have := eval_dword_of hreg (by decide) (k := q % 4) (Nat.mod_lt _ (by decide))
  unfold packH embedR
  exact this

/-- **Pack `q` of position `p` is `avx2::embed`'s**, on words that are the block's. -/
theorem packAt_eval {block : ℕ → BitVec 64} {p q : Nat} (hq : q < 32)
    (hb : ∀ t < 8, (Sym.load 5 (64 * p + 8 * t) 8).eval env = block (8 * p + t)) :
    (packAt p q).eval env = (embedR (words block p) q).setWidth 64 := by
  obtain ⟨hA1, hA2⟩ := vecOk_embHalf (half := 0) (vecOk_blockLanes (hi := false) hb)
  obtain ⟨hB1, hB2⟩ := vecOk_embHalf (half := 1) (vecOk_blockLanes (hi := true) hb)
  exact packH_eval hq hA1 hA2 hB1 hB2

end

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
