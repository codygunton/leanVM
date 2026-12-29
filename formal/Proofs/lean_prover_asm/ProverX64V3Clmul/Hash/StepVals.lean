module

public import ProverX64V3Clmul.Hash.Edge
public import ProverX64V3Clmul.Hash.Bits
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Word
public import ProverX64V3Clmul.Pool.Fixups.FixValues
public import ProverX64V3Clmul.Mle.EqEval.Facts

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the steps' values

- A group's mask, its lowest bit and the scan's facts on it (`msk_ctrl`, `ctz16`, `fs_none`, `fs_some`);
  an entry's `u32` key's hash (`hash4_eval`); a bucket's address as the code computes it (`not_eq`,
  `base_of_end`).
- `BlkN`: a table's block's numbers; `ctrl_*`, `bk_*`: its control bytes and buckets apart.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

/-! ## Values -/

/-- An alias at offset 0. -/
theorem alias_zero {x y : BitVec 64} (h : x = y) : x = y + BitVec.ofInt 64 0 := by
  rw [h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem add64 {x y : BitVec 64} : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem and64 {x y : BitVec 64} : BinOp.apply .and .W64 x y = x &&& y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem sub64 {x y : BitVec 64} : BinOp.apply .sub .W64 x y = x - y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem not64 {x : BitVec 64} : UnOp.apply .not .W64 x = ~~~x := by
  simp only [UnOp.apply, low_W64, ext_W64]

theorem ctz32 {x : BitVec 64} : UnOp.apply .ctz .W32 x = ((x.setWidth 32).ctz).setWidth 64 := rfl

theorem ctz32_toNat (x : BitVec 64) : (((x.setWidth 32).ctz).setWidth 64).toNat = low1 x := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

theorem ofNat_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem eq_ofNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, ofNat_self]

theorem toNat_lt64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A base 16-aligned meets `alignFact`. -/
theorem align16 {b : BitVec 64} (h : b.toNat % 16 = 0) :
    (BinOp.apply .and .W64 (b + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1 := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A sum of 64-bit values not wrapping. -/
theorem toNat_add_of {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

/-- A 64-bit value less `n`, `n` at most it. -/
theorem toNat_sub_ofNat {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have hx := x.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **`tzcnt` of a value nonzero in its low 16 bits**: its lowest set bit, below 16. -/
theorem ctz16 {x : BitVec 64} (h : x.toNat % 2 ^ 16 ≠ 0) :
    x.toNat.testBit (low1 x) = true ∧ (∀ j < low1 x, x.toNat.testBit j = false) ∧ low1 x < 16 := by
  show x.toNat.testBit (x.setWidth 32).ctz.toNat = true ∧
      (∀ j < (x.setWidth 32).ctz.toNat, x.toNat.testBit j = false) ∧
      (x.setWidth 32).ctz.toNat < 16
  have hne : x.setWidth 32 ≠ 0#32 := by
    intro h0
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  have hb := BitVec.getLsbD_true_ctz_of_ne_zero hne
  have hl := fun j (hj : j < (x.setWidth 32).ctz.toNat) ↦
    BitVec.getLsbD_false_of_lt_ctz (x := x.setWidth 32) hj
  simp only [BitVec.getLsbD_setWidth, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hlow : ∀ j < (x.setWidth 32).ctz.toNat, x.toNat.testBit j = false := fun j hj => by
    have := hl j hj
    simp only [BitVec.getLsbD_setWidth] at this
    have hj32 : j < 32 := by omega
    simpa [hj32, BitVec.getLsbD] using this
  refine ⟨hb.2, hlow, Classical.byContradiction fun hc => h ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hj : j < 16
  · simp only [hj, decide_true, Bool.true_and]; exact hlow j (by omega)
  · simp [hj]

/-- **The full buckets of a group**: `notw` of its mask, merged into the low 16 bits. -/
theorem merge_not_testBit {M : BitVec 64} (hM : M.toNat < 2 ^ 16) (q : Nat) :
    (BinOp.apply .merge .W16 M (BinOp.apply .xor .W16 M (BitVec.ofNat 64 18446744073709551615))).toNat.testBit q =
      (decide (q < 16) && !M.toNat.testBit q) := by
  simp only [BinOp.apply]
  rw [ProverX64V3Clmul.Pool.Fixups.replaceLow_toNat hM]
  have hl : ∀ y : BitVec 64, (low .W16 y).toNat = y.toNat % 2 ^ 16 := fun y => by
    simp [low, BitVec.toNat_setWidth]
  have he : ∀ y : BitVec 16, (ext .W16 y).toNat = y.toNat := fun y => by
    simp [ext, BitVec.toNat_setWidth]; omega
  rw [hl, he, BitVec.toNat_xor, hl, hl, Nat.mod_eq_of_lt hM,
    show (BitVec.ofNat 64 18446744073709551615).toNat % 2 ^ 16 = 2 ^ 16 - 1 from rfl,
    Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hq : q < 16 <;> simp [hq]

/-! ## The control bytes -/

variable {C : Copy}

/-- Control bytes `f` at `b`, byte `j`. -/
theorem CtrlAt.byte {d : DataMem} {b : BitVec 64} {f : Nat → UInt8} {n : Nat} (h : CtrlAt d b f n)
    {j : Nat} (hj : j < n) : (d.get? (b + BitVec.ofNat 64 j)).getD 0 = f j := by
  rw [h j hj]; rfl

/-- **A group's mask over control bytes** `f` at `b`, the group at `p`. -/
theorem msk_ctrl [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {f : Nat → UInt8} {n p : Nat}
    (hb : env.base r = b + BitVec.ofNat 64 p) (h : CtrlAt env.mem0 b f n) (hp : p + 16 ≤ n)
    (q : Nat) : ((msk r).eval env).toNat.testBit q =
      (decide (q < 16) && decide (0x80 ≤ (f (p + q)).toNat)) := by
  rw [msk_testBit]
  by_cases hq : q < 16
  · rw [hb, addr_add, h.byte (by omega), testBit7_iff]
  · simp [hq]

/-- A full byte of an aligned group of a table at a bucket is a bucket. -/
theorem full_le_mask {t : Tab C} (hs : t.Shape) {p q : Nat} (hp : p % 16 = 0)
    (hpm : p ≤ t.mask) (hq : q < 16) (hf : t.Full (p + q)) : p + q ≤ t.mask := by
  obtain ⟨n, hn⟩ := hs.pow2
  by_cases h16 : 16 ≤ t.mask + 1
  · have hn4 : 4 ≤ n := by
      refine Classical.byContradiction fun h => ?_
      have : 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hd : (t.mask + 1) % 16 = 0 := by
      rw [hn, show n = 4 + (n - 4) by omega, Nat.pow_add, Nat.mul_mod_right]
    omega
  · refine Classical.byContradiction fun hlt => ?_
    have hp0 : p = 0 := by omega
    subst hp0
    have hm := hs.mirror (q - (t.mask + 1)) (by omega)
    rw [show t.mask + 1 + (q - (t.mask + 1)) = 0 + q by omega] at hm
    unfold RawTable.trail at hm
    split at hm
    · omega
    split at hm
    · unfold RawTable.Full at hf
      rw [hm] at hf
      exact empty_not_full hf
    · omega

/-- **Entries left past the group at `p`**: the next group is in the table. -/
theorem left_le {t : Tab C} {m : C.K → Option C.V} (hr : t.Rep C.hash m)
    {r p : Nat} (h : r + (done t p).length = t.items) (h0 : 0 < r) : p ≤ t.mask := by
  refine Classical.byContradiction fun hlt => ?_
  rw [done_all t (by omega), fullList_length, ← hr.items] at h
  omega

/-- No full bucket in `[p, p + b)`: the same buckets done. -/
theorem done_gap' (t : Tab C) {p b : Nat} (h : ∀ q < b, ¬ t.Full (p + q)) :
    done t (p + b) = done t p :=
  done_gap t (a := p) (b := p + b) (by omega) fun i h1 h2 _ => by
    have := h (i - p) (by omega); rwa [show p + (i - p) = i by omega] at this

/-- No full bucket in `[p, p + b)`: the new table the same. -/
theorem cur_gap (t : Tab C) (mask : Nat) {p b : Nat} (h : ∀ q < b, ¬ t.Full (p + q)) :
    cur t mask (p + b) = cur t mask p := by
  unfold cur; rw [done_gap' t h]

/-- **`test r32, r32` of a group's mask**: zero exactly when the mask is. -/
theorem eval_test32 [Kraken.Labels] {env : Env} (r : Nat) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (msk r) (msk r)) (.lit 0)).eval env =
      decide (((msk r).eval env).toNat = 0) := by
  have hM := msk_lt (env := env) r
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((msk r).eval env) ((msk r).eval env))
    (BitVec.ofNat 64 0) = _
  generalize (msk r).eval env = M at hM ⊢
  simp only [CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]
  simp only [low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

/-- The group's first special byte: none. -/
theorem fs_none {t : Tab C} {pos : Nat} {M : BitVec 64}
    (hb : ∀ q, M.toNat.testBit q = (decide (q < 16) && decide (0x80 ≤ (t.ctrl (pos + q)).toNat)))
    (h0 : M.toNat = 0) : t.firstSpecial pos = none := by
  unfold firstSpecial
  refine ProverX64V3Clmul.Pool.Fixups.find?_range_none fun j hj => ?_
  have := hb j
  rw [h0, Nat.zero_testBit] at this
  simpa [hj] using this.symm

/-- **The group's first special byte**: the mask's lowest set bit. -/
theorem fs_some {t : Tab C} {pos : Nat} {M : BitVec 64}
    (hb : ∀ q, M.toNat.testBit q = (decide (q < 16) && decide (0x80 ≤ (t.ctrl (pos + q)).toNat)))
    (h0 : M.toNat % 2 ^ 16 ≠ 0) : t.firstSpecial pos = some (low1 M) := by
  obtain ⟨h1, hlow, h16⟩ := ctz16 h0
  unfold firstSpecial
  refine ProverX64V3Clmul.Pool.Fixups.find?_range_of_first 16 _ h16 ?_ fun j hj => ?_
  · rw [hb] at h1; simpa [h16] using h1
  · have := hlow j hj; rw [hb] at this; simpa [show j < 16 by omega] using this

/-! ## The key -/

/-- **A `u32` key's word**: the first 4 bytes of an entry. -/
theorem wordOf_u32 {d : DataMem} {b : BitVec 64} {k : UInt32} {rest : List UInt8}
    (h : BytesAt d b (u32Bytes k ++ rest)) : wordOf d b 4 = k.toNat :=
  (wordAt_of_digits (n := 4) k.toNat_lt fun i hi => by
    rw [h i (by simp [u32Bytes]; omega), List.getElem_append_left (by simp [u32Bytes]; omega)]
    simp [u32Bytes]).2

/-- **`Fold`'s hash of the key at region `r`.** -/
theorem eval_hash [Kraken.Labels] {env : Env} {r x : Nat} (hk : env.load r 0 4 = BitVec.ofNat 64 x)
    (hx : x < 2 ^ 32) :
    (Sym.bin .xor .W64 (.bin .mulhi .W64 foldK (.load r 0 4)) (.bin .mul .W64 foldK (.load r 0 4))).eval env =
      BitVec.ofNat 64 (ProverAsm.Model.Segments.foldHash x) := by
  open ProverX64V3Clmul.Pool.Fixups in
  have hxl : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have hh := hi_lt hx
  have hmh : BitVec.ofInt 64 ((foldC.unsigned * (BitVec.ofNat 64 x).unsigned) >>> (64 : Nat)) =
      BitVec.ofNat 64 (foldC.toNat * x / 2 ^ 64) := by
    simp only [BitVec.unsigned, BitVec.toNat_ofNat, hxl]
    rw [← Int.natCast_mul, ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.ofInt_natCast]
  have hK : foldK.eval env = foldC := rfl
  simp only [Sym.eval, hk]
  rw [hK]
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits]
  rw [hmh, foldHash_lo_hi hx]
  apply BitVec.eq_of_toNat_eq
  have hlt : foldC.toNat * x % 2 ^ 64 ^^^ foldC.toNat * x / 2 ^ 64 < 2 ^ 64 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
  simp only [BitVec.toNat_xor, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, hxl]
  rw [Nat.mod_eq_of_lt (show foldC.toNat * x / 2 ^ 64 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt,
    Nat.xor_comm]

/-- **An entry's `u32` key, at region 5: its `Fold` hash.** -/
theorem hash4_eval [Kraken.Labels] {env : Env} {u : UInt32} {rest : List UInt8}
    (h : BytesAt env.mem0 (env.base 5) (u32Bytes u ++ rest)) :
    (hash4.eval env).toNat = ProverAsm.Model.Segments.foldHash u.toNat := by
  rw [show hash4.eval env = _ from eval_hash (x := u.toNat) ?_ u.toNat_lt, toNat_lt64 (foldHash_lt _)]
  rw [ProverX64V3Clmul.Mle.EqEval.load_eq_wordOf', show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.add_zero, wordOf_u32 h]

/-- A word read back. -/
theorem word_at {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 2 ^ 64) :
    (word d a).toNat = v := by
  rw [ProverAsm.Runtime.word_of_wordAt h, toNat_lt64 hv]

/-! ## A bucket's address -/

/-- `x << 4`. -/
theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 16 * x := by
  have h : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = x <<< 4 := by
    simp only [BinOp.apply, low_W64, ext_W64, ProverX64V3Clmul.Pool.Fixups.shiftCount_lit (show 4 < 64 by decide)]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq, toNat_lt64 (by decide), Nat.mul_comm]

theorem mul_ofNat (E : Nat) (x : BitVec 64) : BitVec.ofNat 64 E * x = BitVec.ofNat 64 (E * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod]

/-- A bucket's end is `esz` above it. -/
theorem bucket_end (ctrl : BitVec 64) (E i : Nat) :
    ctrl - BitVec.ofNat 64 (E * i) = bucketAt ctrl E i + BitVec.ofNat 64 E := by
  unfold HashTable.bucketAt
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (E * i) = x
  generalize BitVec.ofNat 64 E = y
  rw [← BitVec.sub_sub, BitVec.sub_add_cancel]

/-- `ctrl + esz ~x`: bucket `x`. -/
theorem not_eq (ctrl : BitVec 64) (E : Nat) (x : BitVec 64) :
    ctrl + BitVec.ofNat 64 E * ~~~x = bucketAt ctrl E x.toNat := by
  unfold HashTable.bucketAt
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, ← mul_ofNat, BitVec.not_eq_neg_add,
    BitVec.sub_eq_add_neg, BitVec.mul_add]
  rw [BitVec.mul_neg, BitVec.mul_neg, BitVec.mul_one, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.sub_eq_add_neg]

/-- A bucket's address from an alias `x` at offset `esz`. -/
theorem base_of_end {b x ctrl : BitVec 64} {E i : Nat} (h : x = b + BitVec.ofInt 64 (E : Nat))
    (hx : x = bucketAt ctrl E i + BitVec.ofNat 64 E) : b = bucketAt ctrl E i := by
  rw [BitVec.ofInt_natCast] at h
  rw [h] at hx
  exact (BitVec.add_left_inj _).mp hx

/-! ## A table's block -/

/-- **The numbers of a table's block**, not wrapping. -/
structure BlkN (E : Nat) (ctrl : BitVec 64) (m : Nat) : Prop where
  le : E * (m + 1) ≤ ctrl.toNat
  hi : ctrl.toNat + m + 17 ≤ 2 ^ 64
  e16 : 16 ≤ E

section
variable {E : Nat} {ctrl : BitVec 64} {m : Nat}

theorem blkN_of (hE : 16 ≤ E) (h : NoWrap (blkOf E ctrl m).1 (blkOf E ctrl m).2) : BlkN E ctrl m := by
  unfold NoWrap blkOf at h
  simp only at h
  have hx := ctrl.isLt
  have hle : E * (m + 1) ≤ ctrl.toNat := by
    refine Classical.byContradiction fun hlt => ?_
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
    by_cases hn : E * (m + 1) < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)] at h; omega
    · omega
  rw [toNat_sub_ofNat hle] at h
  exact ⟨hle, by omega, hE⟩

namespace BlkN

variable (h : BlkN E ctrl m)
include h

theorem sz : 17 * (m + 1) + 16 ≤ 2 ^ 64 := by
  have h1 := h.le
  have h2 := h.hi
  have := Nat.mul_le_mul_right (m + 1) h.e16
  omega

theorem bk_le {i : Nat} (hi : i ≤ m) : E * i + E ≤ E * (m + 1) := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left E (by omega)

theorem fst : (blkOf E ctrl m).1.toNat = ctrl.toNat - E * (m + 1) := toNat_sub_ofNat h.le

theorem noWrap : NoWrap (blkOf E ctrl m).1 (blkOf E ctrl m).2 := by
  have h1 := h.le
  have h2 := h.hi
  unfold NoWrap
  rw [h.fst]
  simp only [blkOf]
  omega

theorem ctrlN {j : Nat} (hj : j < m + 17) : (ctrl + BitVec.ofNat 64 j).toNat = ctrl.toNat + j :=
  toNat_add_ofNat _ _ (by have := h.hi; omega)

theorem bkN {i k : Nat} (hi : i ≤ m) (hk : k ≤ E) :
    (bucketAt ctrl E i + BitVec.ofNat 64 k).toNat + (E * i + E) = ctrl.toNat + k := by
  have h1 := h.le
  have h2 := h.hi
  have h3 := h.bk_le hi
  have h4 : E * (i + 1) = E * i + E := Nat.mul_succ _ _
  have h5 : (bucketAt ctrl E i).toNat = ctrl.toNat - E * (i + 1) := toNat_sub_ofNat (by omega)
  rw [toNat_add_ofNat _ _ (by omega), h5]
  omega

/-- A control byte is in the block. -/
theorem in_ctrl {j : Nat} (hj : j < m + 17) :
    InRange (blkOf E ctrl m).1 (blkOf E ctrl m).2 (ctrl + BitVec.ofNat 64 j) := by
  have h1 := h.le
  rw [inRange_iff h.noWrap, h.fst, h.ctrlN hj]
  simp only [blkOf]
  omega

/-- A bucket's byte is in the block. -/
theorem in_bk {i k : Nat} (hi : i ≤ m) (hk : k < E) :
    InRange (blkOf E ctrl m).1 (blkOf E ctrl m).2 (bucketAt ctrl E i + BitVec.ofNat 64 k) := by
  have h1 := h.le
  have h3 := h.bk_le hi
  have := h.bkN hi (Nat.le_of_lt hk)
  rw [inRange_iff h.noWrap, h.fst]
  simp only [blkOf]
  omega

/-- A bucket does not wrap. -/
theorem bk_noWrap {i : Nat} (hi : i ≤ m) : NoWrap (bucketAt ctrl E i) E := by
  have h1 := h.le
  have h2 := h.hi
  have h3 := h.bk_le hi
  have := h.bkN hi (Nat.zero_le E)
  rw [BitVec.add_zero] at this
  unfold NoWrap
  omega

/-- Two buckets are apart. -/
theorem bk_bk {i i' k : Nat} (hi : i ≤ m) (hi' : i' ≤ m) (hne : i ≠ i') (hk : k < E) :
    ¬InRange (bucketAt ctrl E i') E (bucketAt ctrl E i + BitVec.ofNat 64 k) := by
  have h1 := h.bkN hi (Nat.le_of_lt hk)
  have h2 := h.bkN hi' (Nat.zero_le E)
  rw [BitVec.add_zero] at h2
  rw [inRange_iff (h.bk_noWrap hi')]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : E * i + E ≤ E * i' := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left E hlt
    omega
  · have : E * i' + E ≤ E * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left E hlt
    omega

/-- A control byte is in no bucket. -/
theorem ctrl_bk {i j : Nat} (hi : i ≤ m) (hj : j < m + 17) :
    ¬InRange (bucketAt ctrl E i) E (ctrl + BitVec.ofNat 64 j) := by
  have h2 := h.bkN hi (Nat.zero_le E)
  rw [BitVec.add_zero] at h2
  rw [inRange_iff (h.bk_noWrap hi), h.ctrlN hj]
  omega

theorem ctrl_ne {j j' : Nat} (hj : j < m + 17) (hj' : j' < m + 17) (hne : j ≠ j') :
    ctrl + BitVec.ofNat 64 j ≠ ctrl + BitVec.ofNat 64 j' := fun he => by
  have := congrArg BitVec.toNat he
  rw [h.ctrlN hj, h.ctrlN hj'] at this
  omega

theorem bk_ctrl {i j k : Nat} (hi : i ≤ m) (hj : j < m + 17) (hk : k < E) :
    bucketAt ctrl E i + BitVec.ofNat 64 k ≠ ctrl + BitVec.ofNat 64 j := fun he =>
  h.ctrl_bk hi hj (by rw [← he]; exact inRange_add _ hk)

end BlkN
end

end

end ProverX64V3Clmul.Hash
