module

public import ProverAsm.Model.Hints.GPow
public import ProverAsm.Model.Hints.ByG
public import Std.Tactic.BVDecide
import Mathlib.Data.Nat.ModEq

/-!
# `GPow::find`'s arithmetic, against the model

What `GPow::find`'s machine code computes, as the model `ProverAsm.Model.Hints` states it:

- `mixB`, `mix_eq`: `Index::home`'s mix, `(y · 0x9E37_79B9_7F4A_7C15) >> 32`.
- `idx_eq`: the home slot, the mix masked by `n - 1` in 32 bits, for `n` a power of two.
- `tagBit_iff`: the tag test, `bt` of the tag byte at the bit `(mix >> log2 n) & 7`.
- `divByG_eq`: `F64::div_by_g`, `(y >> 1) ^ (0x8000_0000_0000_000D if y is odd)`.
- `log2CeilUsize_eq`: `log2_ceil_usize`, `64 - lzcnt(b - 1)` for `b ≥ 2`.
- `ctz_pow`: `tzcnt` of a power of two.
- The index's lookup, slot by slot (`find_of_tag`, `find_of_found`, `find_of_empty`,
  `exists_empty`): what the probe loop of `find` meets decides `Index.find`.
-/

namespace ProverX64V3Clmul.Hints.FindProof

open ProverAsm.Model.Hints LeanVM.Parameters

@[expose] public section

/-- `Index::home`'s multiplier. -/
abbrev mixMul : BitVec 64 := 0x9E3779B97F4A7C15#64

/-- The mix of a lane. -/
def mixB (y : BitVec 64) : BitVec 64 := (y * mixMul) >>> 32

/-- `divByG`'s machine form. -/
def divB (y : BitVec 64) : BitVec 64 :=
  if y.setWidth 8 &&& 1#8 = 0#8 then y >>> 1 else (y >>> 1) ^^^ 0x800000000000000D#64

end

public section

theorem mix_eq (y : BitVec 64) : mix ⟨UInt64.ofBitVec y⟩ = (mixB y).toNat := by
  -- Through `toBitVec`: the closing `rfl` on `toNat` of the product's form exhausts the kernel.
  have hc : (0x9E3779B97F4A7C15 : UInt64).toBitVec = mixMul := rfl
  have hs : (32 : UInt64).toBitVec % (64 : BitVec 64) = 32#64 := rfl
  rw [mix, mixB, ← UInt64.toNat_toBitVec, UInt64.toBitVec_shiftRight, UInt64.toBitVec_mul,
    UInt64.toBitVec_ofBitVec, hc, hs, BitVec.ushiftRight_eq']
  rfl

theorem mixB_lt (y : BitVec 64) : (mixB y).toNat < 2 ^ 32 := by
  unfold mixB
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := (y * mixMul).isLt
  omega

/-- The machine's division by `g` is the model's. -/
theorem divByG_eq (y : BitVec 64) : (divByG ⟨UInt64.ofBitVec y⟩).lane.toBitVec = divB y := by
  unfold divByG divB
  by_cases h : y.setWidth 8 &&& 1#8 = 0#8
  · have h' : ¬ (UInt64.ofBitVec y &&& 1 = 1) := by
      intro he
      have := congrArg UInt64.toBitVec he
      simp only [UInt64.toBitVec_and] at this
      revert h this
      generalize y = z
      bv_decide
    simp only [h', ↓reduceIte, h, UInt64.toBitVec_shiftRight]
    rfl
  · have h' : UInt64.ofBitVec y &&& 1 = 1 := by
      apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_and]
      revert h
      generalize y = z
      bv_decide
    simp only [h', ↓reduceIte, h, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight,
      UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft]
    revert h
    generalize y = z
    intro h
    show (z ^^^ 27#64) >>> (1 % 64) ||| 1#64 <<< (63 % 64) = _
    bv_decide

/-- `tzcnt` of `2 ^ e`. -/
theorem ctz_pow (e : Nat) (he : e < 64) : (BitVec.ofNat 64 (2 ^ e)).ctz = BitVec.ofNat 64 e := by
  have hb : BitVec.ofNat 64 (2 ^ e) = 1#64 <<< BitVec.ofNat 64 e := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show e < 2 ^ 64 by omega), Nat.shiftLeft_eq, Nat.one_mul]
  rw [hb]
  have : BitVec.ofNat 64 e < 64#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show e < 2 ^ 64 by omega)]
    exact he
  generalize BitVec.ofNat 64 e = f at this ⊢
  bv_decide

/-- `lzcnt` bounds its argument. -/
theorem clz_bounds (x : BitVec 64) (hx : x ≠ 0) :
    1#64 <<< (63#64 - x.clz) ≤ x ∧ x >>> (64#64 - x.clz) = 0#64 ∧ x.clz < 64#64 := by
  bv_decide

/-- `64 - lzcnt(x)` is `log2 x + 1`. -/
theorem clz_log2 (x : BitVec 64) (hx : x ≠ 0) : x.clz.toNat = 63 - Nat.log2 x.toNat := by
  obtain ⟨h1, h2, h3⟩ := clz_bounds x hx
  have hc : x.clz.toNat < 64 := h3
  have hx0 : x.toNat ≠ 0 := fun h ↦ hx (BitVec.eq_of_toNat_eq (by simpa using h))
  have hs63 : (63#64 - x.clz).toNat = 63 - x.clz.toNat := by
    rw [BitVec.toNat_sub, show (63#64).toNat = 63 from rfl]; omega
  have hs64 : (64#64 - x.clz).toNat = 64 - x.clz.toNat := by
    rw [BitVec.toNat_sub, show (64#64).toNat = 64 from rfl]; omega
  have hlo : 2 ^ (63 - x.clz.toNat) ≤ x.toNat := by
    have := BitVec.le_def.mp h1
    rwa [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hs63, Nat.shiftLeft_eq,
      show (1#64).toNat = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at this
  have hhi : x.toNat < 2 ^ (64 - x.clz.toNat) := by
    have := congrArg BitVec.toNat h2
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, hs64, Nat.shiftRight_eq_div_pow,
      show (0#64).toNat = 0 from rfl] at this
    exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))).mp this
  have := (Nat.log2_eq_iff hx0).mpr ⟨hlo, by rwa [show 63 - x.clz.toNat + 1 = 64 - x.clz.toNat by omega]⟩
  omega

/-- `log2_ceil_usize` as the machine computes it: `64 - lzcnt(b - 1)` for `b ≥ 2`, else `0`. -/
theorem log2CeilUsize_eq (b : BitVec 64) :
    log2CeilUsize b.toNat = if 2 ≤ b.toNat then 64 - (b - 1#64).clz.toNat else 0 := by
  unfold log2CeilUsize
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · have hne : b - 1#64 ≠ 0 := by
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
      simp at this
      omega
    rw [clz_log2 _ hne]
    have : (b - 1#64).toNat = b.toNat - 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [this]
    have : Nat.log2 (b.toNat - 1) < 64 := by
      have := b.isLt
      exact (Nat.log2_lt (by omega)).mpr (by omega)
    omega
  · omega

/-- The home slot: the mix masked by `2 ^ e - 1` in 32 bits. -/
theorem idx_eq (y : BitVec 64) (e : Nat) (he : e < 64) :
    (((mixB y).setWidth 32 &&& (BitVec.ofNat 64 (2 ^ e - 1)).setWidth 32).setWidth 64).toNat =
      (mixB y).toNat &&& (2 ^ e - 1) := by
  have hlt := mixB_lt y
  generalize mixB y = h at hlt ⊢
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (show 2 ^ e - 1 < 2 ^ 64 by
      have := Nat.pow_lt_pow_right (show 1 < 2 by decide) he; omega)]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hlt |>.trans (by decide))]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < 32
  · simp [hi]
  · have : h.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

/-- The tag test: bit `k < 8` of a byte, as `bt` of its zero extension. -/
theorem tagBit_iff (b : UInt8) (k : Nat) (hk : k < 8) :
    ((b.toBitVec.setWidth 32).getLsbD (k % 32) = true) ↔ (b &&& (1 : UInt8) <<< k.toUInt8 ≠ 0) := by
  rw [Nat.mod_eq_of_lt (by omega), BitVec.getLsbD_setWidth]
  simp only [show k < 32 by omega, decide_true, Bool.true_and]
  obtain ⟨bv⟩ := b
  obtain _ | _ | _ | _ | _ | _ | _ | _ | k := k
  all_goals first | omega | (revert bv; decide)

end

/-! ## The index's lookup, slot by slot -/

public section

theorem and_pred_eq_mod {n m : Nat} (hn : ∃ e, 0 < e ∧ n = 2 ^ e) :
    m &&& (n - 1) = m % n := by
  obtain ⟨e, -, rfl⟩ := hn
  exact Nat.and_two_pow_sub_one_eq_mod m e

theorem two_le_of_pow {n : Nat} (hn : ∃ e, 0 < e ∧ n = 2 ^ e) : 2 ≤ n := by
  obtain ⟨e, he, rfl⟩ := hn
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he

/-- Offsets below `n` from one slot reach distinct slots. -/
theorem offset_inj {n h d d' : Nat} (hd : d < n) (hd' : d' < n)
    (he : (h + d) % n = (h + d') % n) : d = d' := by
  have := Nat.ModEq.add_left_cancel' h he
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at this

/-- Every slot is an offset below `n` from any slot. -/
theorem exists_offset {n : Nat} (hn : 0 < n) (h : Nat) {j : Nat} (hj : j < n) :
    ∃ d < n, (h + d) % n = j := by
  refine ⟨(j + (n - h % n)) % n, Nat.mod_lt _ hn, ?_⟩
  have hr := Nat.mod_lt h hn
  have hdiv := Nat.mod_add_div h n
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : h + (j + (n - h % n)) = j + n * (h / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    generalize n * (h / n) = q at hdiv
    omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem fst_default : (default : K × Nat).1 = 0 := rfl

/-- **A tag bit not set**: the key is not in the index. -/
theorem find_of_tag {t : Index} {x : K}
    (h : t.tags[(home t.slots.size x).1]! &&& (home t.slots.size x).2 = 0) : t.find x = none := by
  simp [Index.find, h]

/-- **The key in a slot**: `find` gives its exponent. -/
theorem find_of_found {t : Index} (hwf : t.WF) {x : K} {k j : Nat} (hx : x ≠ 0)
    (hj : t.slots[j]? = some (x, k)) : t.find x = some k :=
  (Index.find_eq_some_iff hwf).mpr ⟨hx, j, hj⟩

/-- **An empty slot after full ones that hold other keys**, from the home slot: the key is not in
the index. -/
theorem find_of_empty {t : Index} (hwf : t.WF) {x : K} {e : Nat} (he : e < t.slots.size)
    (hfull : ∀ e' < e, (t.slots[((home t.slots.size x).1 + e') % t.slots.size]!).1 ≠ 0 ∧
      (t.slots[((home t.slots.size x).1 + e') % t.slots.size]!).1 ≠ x)
    (hempty : (t.slots[((home t.slots.size x).1 + e) % t.slots.size]!).1 = 0) :
    t.find x = none := by
  refine (Index.find_eq_none_iff hwf).mpr fun k ⟨hx, i, hi⟩ ↦ ?_
  obtain ⟨-, D, hD, hDi, hchain⟩ := hwf.chain i x k hi hx
  have hsl : t.slots[((home t.slots.size x).1 + D) % t.slots.size]! = (x, k) := by
    rw [hDi, getElem!_of_getElem? hi]
  rcases Nat.lt_trichotomy D e with hlt | rfl | hgt
  · exact (hfull D hlt).2 (by rw [hsl])
  · rw [hsl] at hempty; exact hx hempty
  · exact hchain e hgt hempty

/-- A well-formed index has an empty slot. -/
theorem exists_empty {t : Index} (hwf : t.WF) : ∃ j < t.slots.size, (t.slots[j]!).1 = 0 := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  replace hc : ∀ j < t.slots.size, (t.slots[j]!).1 ≠ 0 := fun j hj h ↦ hc j hj h
  have hall : t.slots.countP (fun e ↦ e.1 != 0) = t.slots.size := by
    rw [Array.countP_eq_size]
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp ha
    have := hc j hj
    rw [getElem!_of_getElem? (Array.getElem?_eq_getElem hj)] at this
    simpa using this
  have := hwf.load
  have := two_le_of_pow hwf.pow
  rw [hwf.len, hall] at *
  omega

end

end ProverX64V3Clmul.Hints.FindProof
