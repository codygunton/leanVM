module

public import ProverAsm.Commit.X64.Arith
public import ProverAsm.Commit.X64.Absorb.Div

/-!
# `drift::sort`'s arithmetic, for every monomorph

Every monomorph of `core::slice::sort::stable::drift::sort` computes its lengths, depths and limits
from the slice's length with the same instructions, whatever its element. These are those
computations as symbolic values (`Sym`) of a length `n`, and their bounds; a monomorph's cuts
instantiate `n` with the ghost or register that holds it.

- `bsrS x y`: `bsr x`, or `y` when `x` is zero (the destination keeps its value).
- The good run's length (`min_good_run_len`): below `4097` words `mgSmallOf n`,
  `min (n - n / 2) 64` (`mgSmall_val`); from `4097`, `mgBigOf n fb`, `sqrt_approx n`, between `1`
  and `n / 2` (`mgBig_val`).
- The next run's depth (`merge_tree_depth`) from the scaled midpoints' `xor` `x`: `depthOf x`, at most
  `64` (`depth_le`).
- A `quicksort`'s limit, `2 ilog2 (n | 1)`: `limOf n fb`, at most `126` (`limOf_le`).
- The run stack: depths strictly increasing from `lo` up to `B` number at most `B + 1 - lo`
  (`length_le_of_lt`).
-/

@[expose] public section

namespace ProverAsm.Model.Sort.Drift

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Commit.X64 (bsr_toNat ult_toNat eq_toNat sub_toNat)
open ProverAsm.Commit.X64.Absorb (shr_apply_toNat)

/-! ## The run stack -/

/-- **Strictly increasing values from `lo`, at most `B`**: at most `B + 1 - lo` of them. -/
theorem length_le_of_lt : ∀ {ds : List Nat} {lo B : Nat}, ds.Pairwise (· < ·) → (∀ d ∈ ds, lo ≤ d ∧ d ≤ B) →
    ds.length ≤ B + 1 - lo
  | [], _, _, _, _ => Nat.zero_le _
  | d :: ds, lo, B, h, hb => by
    have hd := hb d (List.mem_cons_self ..)
    have ih := length_le_of_lt (lo := d + 1) (B := B) (List.pairwise_cons.mp h).2 fun e he =>
      ⟨(List.pairwise_cons.mp h).1 e he, (hb e (List.mem_cons_of_mem _ he)).2⟩
    simp only [List.length_cons]
    omega

/-! ## The computations, as symbolic values -/

/-- `bsr x`, or `y` when `x` is zero (the register keeps its value). -/
def bsrS (x y : Sym) : Sym := .ite (.cmp .eq .W64 x (.lit 0)) y (.un .bsr .W64 x)

/-- From `4097` words: `ilog2 (n | 1)`, `fb` the destination's value before the `bsr`. -/
def lgOf (n fb : Sym) : Sym := bsrS (.bin .or .W64 n (.lit 1)) fb

/-- `ilog2 (n | 1)` less its half: the shift of `sqrt_approx`. -/
def shOf (n fb : Sym) : Sym :=
  .bin .sub .W32 (lgOf n fb) (.bin .shr .W32 (.un .trunc .W32 (lgOf n fb)) (.lit 1))

/-- The good run's length from `4097` words: `sqrt_approx n`. -/
def mgBigOf (n fb : Sym) : Sym :=
  .bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.lit 1) (shOf n fb)) (.bin .shr .W64 n (shOf n fb))) (.lit 1)

/-- `n - n / 2`. -/
def halfUpOf (n : Sym) : Sym := .bin .sub .W64 n (.bin .shr .W64 n (.lit 1))

/-- The good run's length below `4097` words: `min (n - n / 2) 64`. -/
def mgSmallOf (n : Sym) : Sym := .ite (.cmp .ult .W64 (halfUpOf n) (.lit 64)) (halfUpOf n) (.lit 64)

/-- The depth of a run (`merge_tree_depth`) from the scaled midpoints' `xor` `x`: its leading zeros,
`bsr`'s index xor `63`, or `64` when `x` is zero. -/
def depthOf (x : Sym) : Sym := .bin .xor .W32 (bsrS x (.lit 127)) (.lit 63)

/-- `ilog2 (n | 1) xor 63`, `fb` the destination's value before the `bsr`. -/
def lz63Of (n fb : Sym) : Sym := .bin .xor .W32 (bsrS (.bin .or .W64 n (.lit 1)) fb) (.lit 63)

/-- A `quicksort`'s limit, `2 ilog2 (n | 1)`, as the code computes it. -/
def limOf (n fb : Sym) : Sym := .bin .xor .W32 (.bin .add .W32 (lz63Of n fb) (lz63Of n fb)) (.lit 126)

/-! ## Their values -/

theorem add_ofNat {a b : Nat} : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
    BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

theorem shr_ofNat {a s : Nat} (ha : a < 2 ^ 64) (hs : s < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (a / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [shr_apply_toNat _ hs, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem shS_lit : ∀ L < 64, BinOp.apply .sub .W32 (BitVec.ofNat 64 L)
    (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 L)) (BitVec.ofNat 64 1)) =
      BitVec.ofNat 64 (L - L / 2) := by
  decide +kernel

theorem shl1_lit : ∀ s < 64, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 s) =
    BitVec.ofNat 64 (2 ^ s) := by
  decide +kernel

/-- `xor 63` in 32 bits of a bit index or of `127`: at most `64`. -/
theorem xor63_le : ∀ b < 128, (b < 64 ∨ b = 127) →
    (BinOp.apply .xor .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 63)).toNat ≤ 64 := by
  decide +kernel

/-- The limit from a bit index, `2 b`: at most `126`. -/
theorem lim_lit : ∀ b < 64, (BinOp.apply .xor .W32 (BinOp.apply .add .W32
    (BinOp.apply .xor .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 63))
    (BinOp.apply .xor .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 63))) (BitVec.ofNat 64 126)).toNat % 2 ^ 32 ≤ 126 := by
  decide +kernel

section
variable [Kraken.Labels] {E : Env}

/-- `bsr` of a nonzero value: its base-2 logarithm, whatever the fallback. -/
theorem bsrS_eval {x y : Sym} (hx : x.eval E ≠ 0) :
    (bsrS x y).eval E = BitVec.ofNat 64 (Nat.log2 (x.eval E).toNat) := by
  have h0 : (x.eval E).toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq (by simpa using h0))
  have hlt : Nat.log2 (x.eval E).toNat < 64 := (Nat.log2_lt h0).mpr (BitVec.isLt _)
  show (if CmpOp.apply .eq .W64 (x.eval E) (BitVec.ofNat 64 0) = true then y.eval E
    else UnOp.apply .bsr .W64 (x.eval E)) = _
  rw [eq_toNat]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [bsr_toNat hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `n | 1` is not zero. -/
theorem or1_ne (n : Sym) : (Sym.bin .or .W64 n (.lit 1)).eval E ≠ 0 := by
  intro h
  have hor : (BinOp.apply .or .W64 (n.eval E) (BitVec.ofNat 64 1)).toNat ≠ 0 := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_or, BitVec.toNat_ofNat]
    have : 1 ≤ (n.eval E).toNat ||| 1 := Nat.right_le_or
    simp only [Nat.one_mod_two_pow (by decide : 0 < 64)]
    omega
  exact hor (by rw [show BinOp.apply .or .W64 (n.eval E) (BitVec.ofNat 64 1) = 0 from h]; rfl)

/-- **The depth is at most `64`.** -/
theorem depth_le (x : Sym) : ((depthOf x).eval E).toNat ≤ 64 := by
  show (BinOp.apply .xor .W32 ((bsrS x (.lit 127)).eval E) (BitVec.ofNat 64 63)).toNat ≤ 64
  by_cases hx : x.eval E = 0
  · have : (bsrS x (.lit 127)).eval E = BitVec.ofNat 64 127 := by
      show (if CmpOp.apply .eq .W64 (x.eval E) (BitVec.ofNat 64 0) = true then _ else _) = _
      rw [hx]; rfl
    rw [this]
    exact xor63_le 127 (by decide) (.inr rfl)
  · have h0 : (x.eval E).toNat ≠ 0 := fun h0 => hx (BitVec.eq_of_toNat_eq (by simpa using h0))
    rw [bsrS_eval hx]
    exact xor63_le _ (by have := (Nat.log2_lt h0).mpr (BitVec.isLt (x.eval E)); omega)
      (.inl ((Nat.log2_lt h0).mpr (BitVec.isLt _)))

/-- **A `quicksort`'s limit** is at most `126`. -/
theorem limOf_le (n fb : Sym) : ((limOf n fb).eval E).toNat % 2 ^ 32 ≤ 126 := by
  have hne := or1_ne (E := E) n
  have h0 : ((Sym.bin .or .W64 n (.lit 1)).eval E).toNat ≠ 0 :=
    fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
  show (BinOp.apply .xor .W32 (BinOp.apply .add .W32
    (BinOp.apply .xor .W32 ((bsrS (.bin .or .W64 n (.lit 1)) fb).eval E) (BitVec.ofNat 64 63))
    (BinOp.apply .xor .W32 ((bsrS (.bin .or .W64 n (.lit 1)) fb).eval E) (BitVec.ofNat 64 63)))
    (BitVec.ofNat 64 126)).toNat % 2 ^ 32 ≤ 126
  rw [bsrS_eval hne]
  exact lim_lit _ ((Nat.log2_lt h0).mpr (BitVec.isLt _))

/-- **The good run's length below `4097` words**: `min (n - n / 2) 64`. -/
theorem mgSmall_val {n : Sym} {N : Nat} (h : n.eval E = BitVec.ofNat 64 N) (hN : N < 2 ^ 64) :
    ((mgSmallOf n).eval E).toNat = min (N - N / 2) 64 := by
  have hh : (halfUpOf n).eval E = BitVec.ofNat 64 (N - N / 2) := by
    show BinOp.apply .sub .W64 (n.eval E) (BinOp.apply .shr .W64 (n.eval E) (BitVec.ofNat 64 1)) = _
    rw [h, shr_ofNat hN (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [sub_toNat (by simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  show (if CmpOp.apply .ult .W64 ((halfUpOf n).eval E) (BitVec.ofNat 64 64) = true then (halfUpOf n).eval E
    else BitVec.ofNat 64 64).toNat = _
  rw [hh, ult_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show N - N / 2 < 2 ^ 64 by omega)]
  by_cases h' : N - N / 2 < 64
  · simp only [h', decide_true, ↓reduceIte, BitVec.toNat_ofNat]; omega
  · simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]; omega

/-- **The good run's length from `4097` words**: between `1` and `n / 2`. -/
theorem mgBig_val {n fb : Sym} {N : Nat} (h : n.eval E = BitVec.ofNat 64 N) (hN : N < 2 ^ 63)
    (h4097 : 4097 ≤ N) : 1 ≤ ((mgBigOf n fb).eval E).toNat ∧ ((mgBigOf n fb).eval E).toNat ≤ N / 2 := by
  have hor1 : N ||| 1 < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by decide)
  have hor : (Sym.bin .or .W64 n (.lit 1)).eval E = BitVec.ofNat 64 (N ||| 1) := by
    show BinOp.apply .or .W64 (n.eval E) (BitVec.ofNat 64 1) = _
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_or, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt hor1]
  have horn : N ≤ N ||| 1 := Nat.left_le_or
  have hor2 : N ||| 1 ≤ N + 1 := Nat.or_le_add
  have h0 : N ||| 1 ≠ 0 := by omega
  generalize hL : Nat.log2 (N ||| 1) = L
  have hL12 : 12 ≤ L := by rw [← hL, Nat.le_log2 h0]; omega
  have hL64 : L < 64 := by rw [← hL, Nat.log2_lt h0]; exact hor1
  have hpL : 2 ^ L ≤ N + 1 := by rw [← hL]; exact Nat.le_trans (Nat.log2_self_le h0) hor2
  have hlg : (lgOf n fb).eval E = BitVec.ofNat 64 L := by
    rw [lgOf, bsrS_eval (or1_ne n), hor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hor1, hL]
  generalize hs : L - L / 2 = s
  have hs6 : 6 ≤ s := by omega
  have hs64 : s < 64 := by omega
  have hsh : (shOf n fb).eval E = BitVec.ofNat 64 s := by
    show BinOp.apply .sub .W32 ((lgOf n fb).eval E) (BinOp.apply .shr .W32
      (UnOp.apply .trunc .W32 ((lgOf n fb).eval E)) (BitVec.ofNat 64 1)) = _
    rw [hlg, shS_lit L hL64, hs]
  have ha : 64 * 2 ^ s ≤ N + 1 := by
    have : 2 ^ 6 * 2 ^ s ≤ 2 ^ L := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hb : 64 * (N / 2 ^ s) ≤ N := by
    have h1 : N / 2 ^ s ≤ N / 64 :=
      Nat.div_le_div_left (by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hs6) (by decide)
    omega
  have h64 : 64 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hs6
  have hval : (mgBigOf n fb).eval E = BitVec.ofNat 64 ((2 ^ s + N / 2 ^ s) / 2) := by
    show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      ((shOf n fb).eval E)) (BinOp.apply .shr .W64 (n.eval E) ((shOf n fb).eval E))) (BitVec.ofNat 64 1) = _
    rw [hsh, shl1_lit s hs64, h, shr_ofNat (by omega) hs64, add_ofNat, shr_ofNat (by omega) (by decide),
      Nat.pow_one]
  rw [hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor <;> omega

end

end ProverAsm.Model.Sort.Drift

end
