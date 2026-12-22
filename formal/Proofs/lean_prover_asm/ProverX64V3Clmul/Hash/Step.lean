module

public import ProverX64V3Clmul.Hash.Edge
public import ProverX64V3Clmul.Hash.Bits
public import ProverX64V3Clmul.Pool.Fixups.FixValues
public import ProverX64V3Clmul.Mle.EqEval.Facts

/-!
# The links' `reserve_rehash`, x86v3clmul: what the steps share

- `blkOf_toNat`, `Win.ctrl`, `Win.bucket`: a table's block, not wrapping, holds its buckets below its
  control bytes; a window over it gives a window over its control bytes from an offset, or over a
  bucket.
- `win_oldBlk`, `win_newBlk`: the old table's block and the new one are windows.
- `winB_of`, `appB_of`: a cut's windows by its list of regions.
- `Base.keep`, `NewT.keep`, `TabAt.keep`: the facts with the same ghosts and memory.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

/-- A ghost `σ` gives. -/
theorem gOf_of [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} {e : Sym}
    (h : σ.lookup j = some e) : gOf σ env j = e.eval env := by
  simp [gOf, sv, h]

/-- A ghost `σ` leaves out keeps its value. -/
theorem gOf_keys [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {keys : List Nat}
    (hk : σ.map Prod.fst = keys) {j : Nat} (hj : j ∉ keys) : gOf σ env j = env.vars j := by
  have : σ.lookup j = none := by
    rw [List.lookup_eq_none_iff]
    intro q hq
    have : q.1 ∈ keys := hk ▸ List.mem_map_of_mem hq
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    exact hj this
  simp [gOf, sv, this, Sym.eval]

/-- An alias `x` at a base `y + c`, `c` the offset's opposite. -/
theorem alias_lit {x y : BitVec 64} {c : Nat} {o : Int} (h : x = y)
    (hc : BitVec.ofNat 64 c + BitVec.ofInt 64 o = 0#64) :
    x = BinOp.apply .add .W64 y (BitVec.ofNat 64 c) + BitVec.ofInt 64 o := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, hc, BitVec.add_zero, h]

/-- An alias at offset 0. -/
theorem alias_zero {x y : BitVec 64} (h : x = y) : x = y + BitVec.ofInt 64 0 := by
  rw [h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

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
theorem full_le_mask {t : Tab} (hs : t.Shape) {p q : Nat} (hp : p % 16 = 0)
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
theorem left_le {t : Tab} {m : UInt32 → Option (Vector UInt8 28)} (hr : t.Rep foldHash32 m)
    {r p : Nat} (h : r + (done t p).length = t.items) (h0 : 0 < r) : p ≤ t.mask := by
  refine Classical.byContradiction fun hlt => ?_
  rw [done_all t (by omega), fullList_length, ← hr.items] at h
  omega

/-- A 64-bit value plus a literal, not wrapping. -/
theorem toNat_lit_add {x : BitVec 64} {a : Nat} (h : a + x.toNat < 2 ^ 64) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 a) x).toNat = a + x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [toNat_add_of (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A ghost's value, by its number. -/
theorem ofNat_gn (g : Nat → BitVec 64) (j : Nat) : BitVec.ofNat 64 (gn g j) = g j := by
  simp [gn]

/-- **`tzcnt` of a value nonzero in its low 16 bits**: its lowest set bit, below 16. -/
theorem ctz16 {x : BitVec 64} (h : x.toNat % 2 ^ 16 ≠ 0) :
    x.toNat.testBit (x.setWidth 32).ctz.toNat = true ∧
      (∀ j < (x.setWidth 32).ctz.toNat, x.toNat.testBit j = false) ∧
      (x.setWidth 32).ctz.toNat < 16 := by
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

/-- No full bucket in `[p, p + b)`: the same buckets done. -/
theorem done_gap' (t : Tab) {p b : Nat} (h : ∀ q < b, ¬ t.Full (p + q)) :
    done t (p + b) = done t p :=
  done_gap t (a := p) (b := p + b) (by omega) fun i h1 h2 _ => by
    have := h (i - p) (by omega); rwa [show p + (i - p) = i by omega] at this

/-- No full bucket in `[p, p + b)`: the new table the same. -/
theorem cur_gap (t : Tab) (mask : Nat) {p b : Nat} (h : ∀ q < b, ¬ t.Full (p + q)) :
    cur t mask (p + b) = cur t mask p := by
  unfold cur; rw [done_gap' t h]

/-- `x << 5` of a bucket's index. -/
theorem shl5 {x : BitVec 64} {n : Nat} (hx : x.toNat = n) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  show (x <<< 5 : BitVec 64).toNat = (BitVec.ofNat 64 (32 * n)).toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hx, BitVec.toNat_ofNat]
  omega

/-- **A bucket's address** `ctrl - (x << 5) - 32`, `x` its index. -/
theorem bucket_of_shl {ctrl x : BitVec 64} {n : Nat} (hx : x.toNat = n) :
    BinOp.apply .add .W64 (BinOp.apply .sub .W64 ctrl (BinOp.apply .shl .W64 x (BitVec.ofNat 64 5)))
      (BitVec.ofNat 64 18446744073709551584) = ctrl - BitVec.ofNat 64 (32 * (n + 1)) := by
  rw [shl5 hx]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show 32 * (n + 1) = 32 * n + 32 by omega, BitVec.ofNat_add]
  show (ctrl - BitVec.ofNat 64 (32 * n) + BitVec.ofNat 64 18446744073709551584 : BitVec 64) =
    ctrl - (BitVec.ofNat 64 (32 * n) + BitVec.ofNat 64 32)
  generalize BitVec.ofNat 64 (32 * n) = y
  bv_omega

/-- **A `u32` key's word**: the first 4 bytes of an entry. -/
theorem wordOf_u32 {d : DataMem} {b : BitVec 64} {k : UInt32} {rest : List UInt8}
    (h : BytesAt d b (u32Bytes k ++ rest)) : wordOf d b 4 = k.toNat := by
  have hb : ∀ i < 4, ((d.get? (b + BitVec.ofNat 64 i)).getD 0).toNat = k.toNat / 256 ^ i % 256 :=
    fun i hi => by
      rw [h i (by simp [u32Bytes]; omega), List.getElem_append_left (by simp [u32Bytes]; omega)]
      simp [u32Bytes, UInt8.toNat_ofNat']
  have hk := k.toNat_lt
  unfold wordOf
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hb 0 (by decide),
    hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  omega

/-- **`Fold`'s hash of the key at region `r`.** -/
theorem eval_hash [Kraken.Labels] {env : Env} {r x : Nat} (hk : env.load r 0 4 = BitVec.ofNat 64 x)
    (hx : x < 2 ^ 32) :
    (Sym.bin .xor .W64 (.bin .mulhi .W64 K (.load r 0 4)) (.bin .mul .W64 K (.load r 0 4))).eval env =
      BitVec.ofNat 64 (ProverAsm.Model.Segments.foldHash x) := by
  open ProverX64V3Clmul.Pool.Fixups in
  have hxl : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have hh := hi_lt hx
  have hmh : BitVec.ofInt 64 ((foldC.unsigned * (BitVec.ofNat 64 x).unsigned) >>> (64 : Nat)) =
      BitVec.ofNat 64 (foldC.toNat * x / 2 ^ 64) := by
    simp only [BitVec.unsigned, BitVec.toNat_ofNat, hxl]
    rw [← Int.natCast_mul, ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.ofInt_natCast]
  have hK : K.eval env = foldC := rfl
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

/-- The key of an old table's full bucket, at region `r`: its `Fold` hash. -/
theorem eval_hash_key [Kraken.Labels] {env : Env} {r : Nat} {t : Tab} {i : Nat}
    (h : BytesAt env.mem0 (env.base r) (enc32 (t.key i) (t.val i))) :
    (Sym.bin .xor .W64 (.bin .mulhi .W64 K (.load r 0 4)) (.bin .mul .W64 K (.load r 0 4))).eval env =
      BitVec.ofNat 64 (foldHash32 (t.key i)) := by
  refine eval_hash ?_ (t.key i).toNat_lt
  rw [ProverX64V3Clmul.Mle.EqEval.load_eq_wordOf', show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    wordOf_u32 h]

/-- A 64-bit value less `n`, `n` at most it. -/
theorem toNat_sub_ofNat {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have hx := x.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **A block's numbers**: not wrapping, its control bytes are `32 (mask + 1)` above its start. -/
theorem blkOf_toNat {ctrl : BitVec 64} {mask : Nat} (h : NoWrap (blkOf ctrl mask).1 (blkOf ctrl mask).2) :
    32 * (mask + 1) ≤ ctrl.toNat ∧
      (ctrl - BitVec.ofNat 64 (32 * (mask + 1))).toNat = ctrl.toNat - 32 * (mask + 1) ∧
      ctrl.toNat + mask + 17 ≤ 2 ^ 64 := by
  unfold NoWrap blkOf at h
  simp only at h
  have hx := ctrl.isLt
  have hle : 32 * (mask + 1) ≤ ctrl.toNat := by
    refine Classical.byContradiction fun hlt => ?_
    have hn : 32 * (mask + 1) < 2 ^ 64 := by omega
    have : (ctrl - BitVec.ofNat 64 (32 * (mask + 1))).toNat = ctrl.toNat + (2 ^ 64 - 32 * (mask + 1)) := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
        Nat.mod_eq_of_lt (by omega)]
      omega
    omega
  have h1 := toNat_sub_ofNat hle
  rw [h1] at h
  exact ⟨hle, h1, by omega⟩

variable [Kraken.Labels] {c : Ctx}

/-- **A window over a block's control bytes** from offset `o`. -/
theorem Win.ctrl {d : MachineData} {ctrl : BitVec 64} {mask : Nat}
    (hW : Win c d (blkOf ctrl mask).1 (blkOf ctrl mask).2) {o n : Nat} (hn : 0 < n)
    (h : o + n ≤ mask + 17) :
    Win c d (ctrl + BitVec.ofNat 64 o) n := by
  obtain ⟨h1, h2, h3⟩ := blkOf_toNat hW.noWrap
  have ho := toNat_add_ofNat ctrl o (by omega)
  refine hW.sub ?_ ?_ <;> dsimp only [blkOf] <;> rw [h2, ho] <;> omega

/-- **A window over a block's bucket** `i`, from offset `o`. -/
theorem Win.bucket {d : MachineData} {ctrl : BitVec 64} {mask : Nat}
    (hW : Win c d (blkOf ctrl mask).1 (blkOf ctrl mask).2) {i : Nat} (hi : i ≤ mask) {o n : Nat}
    (hn : 0 < n) (h : o + n ≤ 32) : Win c d (ctrl - BitVec.ofNat 64 (32 * (i + 1)) + BitVec.ofNat 64 o) n := by
  obtain ⟨h1, h2, h3⟩ := blkOf_toNat hW.noWrap
  have hs := toNat_sub_ofNat (x := ctrl) (n := 32 * (i + 1)) (by omega)
  have ho := toNat_add_ofNat (ctrl - BitVec.ofNat 64 (32 * (i + 1))) o (by omega)
  refine hW.sub ?_ ?_ <;> dsimp only [blkOf] <;> rw [h2, ho, hs] <;> omega

/-- A block's control byte is in it. -/
theorem inBlk_ctrl {ctrl : BitVec 64} {mask : Nat}
    (hnw : NoWrap (blkOf ctrl mask).1 (blkOf ctrl mask).2) {j : Nat} (hj : j < mask + 17) :
    InRange (blkOf ctrl mask).1 (blkOf ctrl mask).2 (ctrl + BitVec.ofNat 64 j) := by
  obtain ⟨h1, h2, h3⟩ := blkOf_toNat hnw
  rw [inRange_iff hnw]
  dsimp only [blkOf]
  rw [h2, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A block's bucket's byte is in it. -/
theorem inBlk_bucket {ctrl : BitVec 64} {mask : Nat}
    (hnw : NoWrap (blkOf ctrl mask).1 (blkOf ctrl mask).2) {i j : Nat} (hi : i ≤ mask) (hj : j < 32) :
    InRange (blkOf ctrl mask).1 (blkOf ctrl mask).2
      (ctrl - BitVec.ofNat 64 (32 * (i + 1)) + BitVec.ofNat 64 j) := by
  obtain ⟨h1, h2, h3⟩ := blkOf_toNat hnw
  have hs := toNat_sub_ofNat (x := ctrl) (n := 32 * (i + 1)) (by omega)
  rw [inRange_iff hnw]
  dsimp only [blkOf]
  rw [h2, toNat_add_ofNat _ _ (by omega), hs]
  omega

/-- Memory the same on a block. -/
abbrev SameOn (d d' : DataMem) (ctrl : BitVec 64) (mask : Nat) : Prop :=
  ∀ a, InRange (blkOf ctrl mask).1 (blkOf ctrl mask).2 a → d'.get? a = d.get? a

theorem CtrlAt.keep {d d' : DataMem} {ctrl : BitVec 64} {mask n : Nat} {f : Nat → UInt8}
    (hnw : NoWrap (blkOf ctrl mask).1 (blkOf ctrl mask).2) (hn : n ≤ mask + 17)
    (hs : SameOn d d' ctrl mask) (h : CtrlAt d ctrl f n) : CtrlAt d' ctrl f n :=
  fun j hj => by rw [hs _ (inBlk_ctrl hnw (by omega))]; exact h j hj

theorem BytesAt.keep {d d' : DataMem} {b : BitVec 64} {bs : List UInt8}
    (hs : ∀ j < bs.length, d'.get? (b + BitVec.ofNat 64 j) = d.get? (b + BitVec.ofNat 64 j))
    (h : BytesAt d b bs) : BytesAt d' b bs :=
  fun j hj => by rw [hs j hj]; exact h j hj

theorem ElemsAt.keep {d d' : DataMem} {ctrl : BitVec 64} {t : Tab}
    (hnw : NoWrap (blkOf ctrl t.mask).1 (blkOf ctrl t.mask).2)
    (hs : SameOn d d' ctrl t.mask) (h : ElemsAt d ctrl t) : ElemsAt d' ctrl t :=
  fun i hi hf => BytesAt.keep (b := bucketAt ctrl 32 i) (fun j hj => hs _ (inBlk_bucket hnw hi (by
    simp [enc32, u32Bytes] at hj; omega))) (h i hi hf)

theorem LiveAt.keep {d d' : DataMem} {ctrl : BitVec 64} {t : Tab}
    (hnw : NoWrap (blkOf ctrl t.mask).1 (blkOf ctrl t.mask).2)
    (hs : SameOn d d' ctrl t.mask) (h : LiveAt d ctrl t) : LiveAt d' ctrl t :=
  fun i hi hf => BytesAt.keep (b := bucketAt ctrl 32 i) (fun j hj => hs _ (inBlk_bucket hnw hi (by
    simp [enc32, u32Bytes] at hj; omega))) (h i hi hf)

theorem TabAt.keep {d d' : DataMem} {ctrl : BitVec 64} {t : Tab}
    (hnw : NoWrap (blkOf ctrl t.mask).1 (blkOf ctrl t.mask).2)
    (hs : SameOn d d' ctrl t.mask) (h : TabAt d ctrl t) : TabAt d' ctrl t :=
  ⟨h.1.keep hnw (by omega) hs, h.2.keep hnw hs⟩

/-- The old table's block, `blkOf`. -/
theorem blk_eq (h0 : c.t.mask ≠ 0) : c.blk = [blkOf c.ctrl c.t.mask] := by
  simp only [Ctx.blk, block_ne h0, blkOf]

/-- **The old table's block is a window**, memory keeping the entry's. -/
theorem win_oldBlk (he : Entry c) {d : MachineData} (hk : Kept c.m0.dmem d.dmem)
    (h0 : c.t.mask ≠ 0) : Win c d (blkOf c.ctrl c.t.mask).1 (blkOf c.ctrl c.t.mask).2 :=
  win_old he hk (by rw [blk_eq h0]; exact List.mem_singleton_self _)

/-- **The new table's block is a window.** -/
theorem win_newBlk (he : Entry c) {σ' : RtState} {L : List Region} {g : Nat → BitVec 64}
    {d : MachineData} (hrt : RtNow c σ' L [nblk g] d) : Win c d (nblk g).1 (nblk g).2 :=
  win_new he (hrt.handed _ (List.mem_singleton_self _)) (by show 0 < 32 * (mk g + 1) + mk g + 1 + 16; omega)

/-- **A cut's windows**, its regions from 5 on. -/
theorem winB_of {B : Cut2} {ws : List (Nat × Nat)} (hrs : B.rs = base5 ++ ws) {g : Nat → BitVec 64}
    {d : MachineData} (h : ∀ q ∈ ws, Win c d (g q.1) q.2) :
    ∀ r b n, 5 ≤ r → (B.regions g)[r]? = some (b, n) → Win c d b n := by
  intro r b n hr hb
  rw [Cut.regions_get, hrs, List.getElem?_append_right (by simp [base5]; omega)] at hb
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hb
  cases hqe
  exact h q (List.mem_of_getElem? hq)

/-- **A cut's windows apart**, by its list of regions: two of them, the first before the second, one
not read-only. -/
theorem appB_of {B : Cut2} {ws : List (Nat × Nat)} (hrs : B.rs = base5 ++ ws) {g : Nat → BitVec 64}
    (h : ∀ i j qi qj, i < j → ws[i]? = some qi → ws[j]? = some qj → (i + 5 ∉ B.ro ∨ j + 5 ∉ B.ro) →
      Apart (g qi.1) qi.2 (g qj.1) qj.2) :
    ∀ r r2 b n b2 n2, 5 ≤ r → 5 ≤ r2 → r ≠ r2 → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 hr hr2 hne hb hb2 hro
  have hl : (base5 ++ ws)[r]? = ws[r - 5]? := List.getElem?_append_right (by simp [base5]; omega)
  have hl2 : (base5 ++ ws)[r2]? = ws[r2 - 5]? := List.getElem?_append_right (by simp [base5]; omega)
  rw [Cut.regions_get, hrs, hl] at hb
  rw [Cut.regions_get, hrs, hl2] at hb2
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨q2, hq2, hqe2⟩ := Option.map_eq_some_iff.mp hb2
  cases hqe
  cases hqe2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h (r - 5) (r2 - 5) q q2 (by omega) hq hq2 (by
      rw [show r - 5 + 5 = r by omega, show r2 - 5 + 5 = r2 by omega]; exact hro)
  · exact (h (r2 - 5) (r - 5) q2 q (by omega) hq2 hq (by
      rw [show r - 5 + 5 = r by omega, show r2 - 5 + 5 = r2 by omega]; exact hro.symm)).symm

/-- The new table's block, its ghosts the same. -/
theorem nblk_keep {g g' : Nat → BitVec 64} (h24 : g' 24 = g 24) (h25 : g' 25 = g 25) :
    nblk g' = nblk g := by
  simp only [nblk, Hash.mk, gn, h24, h25]

/-- A cut with one window: its windows apart. -/
theorem app1 {B : Cut2} {x : Nat × Nat} (hrs : B.rs = base5 ++ [x]) {g : Nat → BitVec 64} :
    ∀ r r2 b n b2 n2, 5 ≤ r → 5 ≤ r2 → r ≠ r2 → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2 :=
  appB_of hrs fun i j qi qj hij hi hj _ => by
    rcases j with _ | j
    · omega
    · simp at hj

/-- The scan's facts, its ghosts the same. -/
theorem Scan.keep {g g' : Nat → BitVec 64} {lo : Nat} (h : Scan c g lo)
    (hj : ∀ j ∈ [27, 28, 29, 30], g' j = g j) : Scan c g' lo := by
  have e : ∀ j ∈ [27, 28, 29, 30], gn g' j = gn g j := fun j hj' => by unfold gn; rw [hj j hj']
  exact ⟨by rw [e 27 (by simp)]; exact h.r8al, by rw [e 27 (by simp)]; exact h.r8le, h.lo16,
    by rw [hj 30 (by simp), hj 27 (by simp)]; exact h.g30,
    fun q hq => by rw [e 28 (by simp), e 27 (by simp)]; exact h.bits q hq,
    by rw [e 29 (by simp), e 27 (by simp)]; exact h.r11⟩

/-- A cut whose windows are all read-only: its windows apart, vacuously. -/
theorem app_ro {B : Cut2} {ws : List (Nat × Nat)} (hrs : B.rs = base5 ++ ws) {g : Nat → BitVec 64}
    (hro : (List.range ws.length).all (fun i => B.ro.contains (i + 5)) = true) :
    ∀ r r2 b n b2 n2, 5 ≤ r → 5 ≤ r2 → r ≠ r2 → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2 :=
  appB_of hrs fun i j qi qj _ hi hj h => by
    have hi' : i < ws.length := (List.getElem?_eq_some_iff.mp hi).1
    have hj' : j < ws.length := (List.getElem?_eq_some_iff.mp hj).1
    have a1 := List.all_eq_true.mp hro i (List.mem_range.mpr hi')
    have a2 := List.all_eq_true.mp hro j (List.mem_range.mpr hj')
    simp only [List.contains_iff_mem] at a1 a2
    exact (h.elim (· a1) (· a2)).elim

/-- The base facts, the old table's ghosts the same, the direction flag the same. -/
theorem Base.keep {g g' : Nat → BitVec 64} {d d' : MachineData} (h : Base c g d)
    (h21 : g' 21 = g 21) (h22 : g' 22 = g 22) (h23 : g' 23 = g 23) (hdf : d'.df = d.df) :
    Base c g' d' :=
  ⟨by rw [h21]; exact h.g21, by unfold gn; rw [h22]; exact h.g22,
    by unfold gn; rw [h23]; exact h.g23, by rw [hdf]; exact h.df⟩

/-- The runtime in the same memory. -/
theorem RtNow.same {σ' : RtState} {L bl : List Region} {d d' : MachineData}
    (h : RtNow c σ' L bl d) (hd : d'.dmem = d.dmem) : RtNow c σ' L bl d' :=
  h.keep (R := fun _ => False) (fun a _ => by rw [hd]) (by rw [hd]; exact Kept.refl _) fun _ h => h.elim

/-- The new table's facts, its ghosts the same, in the same memory. -/
theorem NewT.keep {g g' : Nat → BitVec 64} {d d' : MachineData} (h : NewT c g d)
    (h24 : g' 24 = g 24) (h25 : g' 25 = g 25) (h26 : g' 26 = g 26) (hd : d'.dmem = d.dmem) :
    NewT c g' d' := by
  obtain ⟨σ', hrt⟩ := h.rt
  have e25 : Hash.mk g' = Hash.mk g := by simp only [Hash.mk, gn, h25]
  have eb : nblk g' = nblk g := by simp only [nblk, e25, h24]
  refine ⟨e25 ▸ h.pow2, e25 ▸ h.m3, e25 ▸ h.cap, by simp only [gn, e25, h26]; exact h.g26,
    by simp only [gn, h24]; exact h.al, by rw [h24]; exact h.nz, ⟨σ', eb ▸ hrt.same hd⟩,
    fun h0 => hd ▸ h.old h0⟩

/-- The resize's facts, the tables' ghosts the same, in the same memory. -/
theorem Cp.keep {g g' : Nat → BitVec 64} {d d' : MachineData} {nx : Nat} (h : Cp c g d nx)
    (hj : ∀ j ∈ [21, 22, 23, 24, 25, 26], g' j = g j) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) :
    Cp c g' d' nx := by
  refine ⟨h.base.keep (hj 21 (by simp)) (hj 22 (by simp)) (hj 23 (by simp)) hdf,
    h.newt.keep (hj 24 (by simp)) (hj 25 (by simp)) (hj 26 (by simp)) hd, ?_⟩
  rw [hd, hj 24 (by simp)]
  simp only [Hash.mk, gn, hj 25 (by simp)]
  exact h.tab

/-- **`test r32, r32` of a group's mask**: zero exactly when the mask is. -/
theorem eval_test32 {env : Env} (r : Nat) :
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
theorem fs_none {t : Tab} {pos : Nat} {M : BitVec 64}
    (hb : ∀ q, M.toNat.testBit q = (decide (q < 16) && decide (0x80 ≤ (t.ctrl (pos + q)).toNat)))
    (h0 : M.toNat = 0) : t.firstSpecial pos = none := by
  unfold firstSpecial
  refine ProverX64V3Clmul.Pool.Fixups.find?_range_none fun j hj => ?_
  have := hb j
  rw [h0, Nat.zero_testBit] at this
  simpa [hj] using this.symm

/-- **The group's first special byte**: the mask's lowest set bit. -/
theorem fs_some {t : Tab} {pos : Nat} {M : BitVec 64}
    (hb : ∀ q, M.toNat.testBit q = (decide (q < 16) && decide (0x80 ≤ (t.ctrl (pos + q)).toNat)))
    (h0 : M.toNat % 2 ^ 16 ≠ 0) : t.firstSpecial pos = some (M.setWidth 32).ctz.toNat := by
  obtain ⟨h1, hlow, h16⟩ := ctz16 h0
  unfold firstSpecial
  refine ProverX64V3Clmul.Pool.Fixups.find?_range_of_first 16 _ h16 ?_ fun j hj => ?_
  · rw [hb] at h1; simpa [h16] using h1
  · have := hlow j hj; rw [hb] at this; simpa [show j < 16 by omega] using this

/-- A sum `x + y` below `2 ^ 64` of 64-bit values, `and` a mask: in numbers. -/
theorem toNat_and {x y : BitVec 64} : (BinOp.apply .and .W64 x y).toNat = x.toNat &&& y.toNat := by
  simp [BinOp.apply, BitVec.toNat_and]

/-- Memory the same outside the frame keeps a block apart from it. -/
theorem sameOn_frame {d d' : DataMem} {D : MachineData} {ctrl : BitVec 64} {mask : Nat}
    (hs : SameOutside d d' (InRange c.base 120)) (hW : Win c D (blkOf ctrl mask).1 (blkOf ctrl mask).2)
    (hfr : NoWrap c.base 120) : SameOn d d' ctrl mask := fun a ha => hs a (by
  obtain ⟨i, hi, rfl⟩ := inRange_off ha
  exact apart_not_mem (hW.apart (c.base, 120) (by simp [baseRegs])) hW.noWrap hfr hi)

/-- The scan's probe, its ghosts the same. -/
theorem Pr.keep {g g' : Nat → BitVec 64} (h : Pr c g) (hj : ∀ j ∈ [27, 28, 36, 39], g' j = g j) :
    Pr c g' := by
  have e : ∀ j ∈ [27, 28, 36, 39], gn g' j = gn g j := fun j hj' => by unfold gn; rw [hj j hj']
  refine ⟨?_, by rw [e 39 (by simp)]; exact h.full, by rw [e 39 (by simp)]; exact h.nxle,
    by rw [e 36 (by simp), e 39 (by simp)]; exact h.hash⟩
  rw [e 39 (by simp), h.nx]
  unfold nxOf; rw [e 27 (by simp), hj 28 (by simp)]

/-- The new table the probe searches and its target, the ghosts the same. -/
theorem target_keep {g g' : Nat → BitVec 64} (hj : ∀ j ∈ [25, 36, 39], g' j = g j) :
    curT c g' = curT c g ∧ target c g' = target c g := by
  have e : ∀ j ∈ [25, 36, 39], gn g' j = gn g j := fun j hj' => by unfold gn; rw [hj j hj']
  have hm : Hash.mk g' = Hash.mk g := e 25 (by simp)
  have hc : curT c g' = curT c g := by unfold curT; rw [hm, e 39 (by simp)]
  refine ⟨hc, ?_⟩
  unfold target; rw [hc, hm, e 36 (by simp)]

/-- **The resize's facts across writes to the frame alone.** -/
theorem Cp.frame (he : Entry c) {g g' : Nat → BitVec 64} {d d' : MachineData} {nx : Nat}
    (h : Cp c g d nx) (hj : ∀ j ∈ [21, 22, 23, 24, 25, 26], g' j = g j)
    (hs : SameOutside d.dmem d'.dmem (InRange c.base 120)) (hk : Kept d.dmem d'.dmem)
    (hk0 : Kept c.m0.dmem d.dmem) (hdf : d'.df = d.df) : Cp c g' d' nx := by
  obtain ⟨σ', hrt⟩ := h.newt.rt
  have hfr : NoWrap c.base 120 := he.frame_clean.1
  have hW := win_newBlk he hrt
  have hrt' : RtNow c σ' c.σ.live [nblk g] d' := hrt.keep hs hk fun a ha => by
    obtain ⟨i, hi, rfl⟩ := inRange_off ha
    exact he.safe_frame hrt.own hi
  have e25 : Hash.mk g' = Hash.mk g := by simp only [Hash.mk, gn, hj 25 (by simp)]
  have eb : nblk g' = nblk g := nblk_keep (hj 24 (by simp)) (hj 25 (by simp))
  have hcm := cur_mask c.t (Hash.mk g) nx
  refine ⟨h.base.keep (hj 21 (by simp)) (hj 22 (by simp)) (hj 23 (by simp)) hdf,
    ⟨e25 ▸ h.newt.pow2, e25 ▸ h.newt.m3, e25 ▸ h.newt.cap,
      by simp only [gn, e25, hj 26 (by simp)]; exact h.newt.g26,
      by simp only [gn, hj 24 (by simp)]; exact h.newt.al, by rw [hj 24 (by simp)]; exact h.newt.nz,
      ⟨σ', eb ▸ hrt'⟩, fun h0 => ?_⟩, ?_⟩
  · have hWo := win_oldBlk he hk0 h0
    exact (h.newt.old h0).keep hWo.noWrap (sameOn_frame hs hWo hfr)
  · rw [hj 24 (by simp), e25]
    refine h.tab.keep (by rw [hcm]; exact hW.noWrap) (by rw [hcm]; exact sameOn_frame hs hW hfr)

end

public section

variable [Host] {k : Nat} {c : Ctx}

/-- **A leaf that writes only the frame**: memory the same outside it. -/
theorem leaf_frame {A : Cut2} (hcA : cutOk A = true) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 120) :
    SameOutside st.data.dmem st'.data.dmem (InRange c.base 120) := by
  obtain ⟨hrsA, hlabA, -, -⟩ := cutOk_spec hcA
  obtain ⟨h17, -, -⟩ := base_ghosts hrsA hlabA hA
  have hfr : NoWrap c.base 120 := h17 ▸ (hA.wf.noWrap 0 (g 17) 120 (by
    show (A.regions g)[0]? = _; rw [Cut.regions_get, hrsA]; rfl))
  intro a ha
  refine hm.sameOutside_within hA.wf hw a fun ⟨p, hp, b, sz, hb, h1, h2⟩ => ha ?_
  obtain ⟨h0, hhi⟩ := hl p hp
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, 120) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hrsA]; rfl
  rw [h0, hb0] at hb
  cases hb
  rw [← h17, inRange_iff (h17 ▸ hfr)]
  omega

/-- The writes of a leaf an edge check passes. -/
theorem writes_of_ok {σ : List (Nat × Sym)} {A B : Cut2} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : (edgeOkF 21 σ A B 5 S lim && limOk A lim) = true) : writesWithin S lim = true := by
  simp only [edgeOkF, Bool.and_eq_true] at h
  exact h.1.1.1.2

end

end ProverX64V3Clmul.Hash
