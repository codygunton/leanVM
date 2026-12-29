module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Values
public import ProverX64V3Clmul.Execute.SegRun.HashTableErase

/-!
# `Mem::spread` (x86-64): the erase's bit arithmetic

hashbrown's `erase` of bucket `I` (directives `83` to `100`, `wErase`) reads two groups of control
bytes: the group before (`beforeOf`, region 3 of `eraseS`, at `(I - 16) & mask`) and the group at
`I` (region 4). Their `EMPTY` masks (`befMask`, `atMask`) give, by `lzcntw` and `tzcntl` (bit 16
set), the runs `runBefore` and `runAfter`, whose sum decides the byte written: `DELETED` when it is
at least 16 (`zDel`), else `EMPTY`.

- `emp_getLsbD`: an `EMPTY` mask, bit by bit;
- `lz_eval`, `tz_eval`, `runSum_eval`, `zDel_eval`: the runs and the branch;
- `before_apply`: the group before's position, `(I - 16) & mask`, is `beforeOf`;
- `merge8_byte`: the byte the code writes.

As the segment worker's `retain` (`SegRun.Worker.RetainBits`, on `RawTable Nat Cell`); here on any
table, since only the mask and the control bytes count.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_getLsbD find?_range_of_first
  find?_range_none)

@[expose] public section

/-- **The 16 bytes at region `r` are the control bytes `ctrl` from `p`.** -/
def CtrlIn [Kraken.Labels] (env : Env) (r : Nat) (ctrl : Nat → UInt8) (p : Nat) : Prop :=
  ∀ j < 16, env.mem0.get? (env.base r + BitVec.ofNat 64 j) = some (ctrl (p + j))

end

public section

/-! ## Searches and bits -/

/-- **`tzcnt` as a search**: with bit `n` set (or `n` the width), `ctz` is the first set bit
below `n`, or `n`. -/
theorem ctz_eq_find {w : Nat} (y : BitVec w) {n : Nat} (hn : n ≤ w)
    (hbit : n < w → y.getLsbD n = true) :
    y.ctz.toNat = ((List.range n).find? fun j ↦ y.getLsbD j).getD n := by
  have hle : y.ctz.toNat ≤ w := by
    have h := BitVec.clz_le (x := y.reverse)
    rw [← BitVec.ctz_eq_reverse_clz, BitVec.le_def, BitVec.natCast_eq_ofNat,
      BitVec.toNat_ofNat] at h
    exact Nat.le_trans h (Nat.mod_le _ _)
  have hset : y.ctz.toNat < w → y.getLsbD y.ctz.toNat = true := fun h ↦ by
    apply BitVec.getLsbD_true_ctz_of_ne_zero
    rw [← BitVec.ctz_lt_iff_ne_zero, BitVec.lt_def, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt Nat.lt_two_pow_self]
    exact h
  have hlow : ∀ j < y.ctz.toNat, y.getLsbD j = false := fun _ hj ↦
    BitVec.getLsbD_false_of_lt_ctz hj
  rcases Nat.lt_or_ge y.ctz.toNat n with hc | hc
  · rw [find?_range_of_first n _ hc (hset (by omega)) hlow]
    rfl
  · rw [find?_range_none fun j hj ↦ hlow j (by omega)]
    simp only [Option.getD_none]
    by_contra hne
    have := hlow n (by omega)
    rw [hbit (by omega)] at this
    exact absurd this (by decide)

theorem firstOr16_eq (f : Nat → Bool) :
    ProverAsm.Runtime.HashTable.RawTable.firstOr16 f = ((List.range 16).find? f).getD 16 := rfl

/-- `find?` over a range sees only the range. -/
theorem find?_congr' {f g : Nat → Bool} : ∀ {l : List Nat}, (∀ x ∈ l, f x = g x) →
    l.find? f = l.find? g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a List.mem_cons_self,
      find?_congr' fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

/-- `find?` over a range sees only the range. -/
theorem find?_range_congr {f g : Nat → Bool} {n : Nat} (h : ∀ j < n, f j = g j) :
    (List.range n).find? f = (List.range n).find? g :=
  find?_congr' fun j hj ↦ h j (List.mem_range.mp hj)

theorem firstOr16_le (f : Nat → Bool) : ProverAsm.Runtime.HashTable.RawTable.firstOr16 f ≤ 16 := by
  rw [firstOr16_eq]
  rcases h : (List.range 16).find? f with _ | j
  · simp
  · simpa using (List.mem_range.mp (List.mem_of_find?_eq_some h)).le

/-- `replaceLow`'s bits: the low `k` from the new value, the others kept. -/
theorem getLsbD_replaceLow {k : Nat} (hk : k ≤ 64) (x : BitVec 64) (y : BitVec k) {i : Nat}
    (hi : i < 64) : (x.replaceLow y).getLsbD i = if i < k then y.getLsbD i else x.getLsbD i := by
  by_cases h : i < k
  · simp [BitVec.replaceLow, BitVec.drop, BitVec.getLsbD_append, hi, h]
  · simp [BitVec.replaceLow, BitVec.drop, BitVec.getLsbD_append, hi, h,
      show i - k < 64 - k by omega, show k + (i - k) = i by omega]

/-- **`beforeOf`**: `(index - 16) & mask`, the mask `2 ^ n - 1`. -/
theorem before_apply {i m n : Nat} (hm : m + 1 = 2 ^ n) (hn : n ≤ 64) :
    BinOp.apply .and .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 18446744073709551600))
        (BitVec.ofNat 64 m) =
      BitVec.ofNat 64 (ProverAsm.Runtime.HashTable.RawTable.beforeOf m i) := by
  obtain ⟨P, h64⟩ : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn
  have hBpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hP : 0 < P := Nat.pos_of_ne_zero (by rintro rfl; simp at h64)
  have hm64 : m < 2 ^ 64 := by
    rw [h64]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hP)
  have hbef : ProverAsm.Runtime.HashTable.RawTable.beforeOf m i < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt hbef,
    Nat.mod_eq_of_lt (show 18446744073709551600 < 2 ^ 64 by decide),
    show m = 2 ^ n - 1 by omega, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ ⟨P, h64⟩, ProverAsm.Runtime.HashTable.RawTable.beforeOf,
    Nat.sub_add_cancel Nat.one_le_two_pow]
  -- Both sides are `i` less 16, modulo `2 ^ n`.
  apply Nat.ModEq.add_right_cancel' 16
  unfold Nat.ModEq
  rw [Nat.add_assoc (i % 2 ^ 64), show (18446744073709551600 : Nat) + 16 = 2 ^ 64 from rfl,
    h64, Nat.add_mul_mod_self_left, Nat.mod_mul_right_mod,
    show i + 16 * (2 ^ n - 1) + 16 = i + 2 ^ n * 16 by omega, Nat.add_mul_mod_self_left]

/-- **The byte the code writes**: a byte merged into the low 8 bits. -/
theorem merge8_byte (a : BitVec 64) {c : Nat} (hc : c < 256) :
    (BinOp.apply .merge .W8 a (BitVec.ofNat 64 c)).toNat % 256 = c := by
  have h : ∀ i < 8, (BinOp.apply .merge .W8 a (BitVec.ofNat 64 c)).toNat.testBit i = c.testBit i :=
    fun i hi ↦ by
      rw [← BitVec.getLsbD, BinOp.apply, getLsbD_replaceLow (by decide) _ _ (by omega)]
      simp only [hi, ↓reduceIte, low, Width.bits]
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
      simp [hi, show i < 64 by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp [hi, h i hi]
  · have : c < 2 ^ i := Nat.lt_of_lt_of_le hc
      (show 2 ^ 8 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, Nat.testBit_lt_two_pow this]

/-! ## The `EMPTY` masks -/

section
variable [Kraken.Labels] {env : Env} {K V : Type}

/-- **An `EMPTY` mask, bit by bit**: bit `q` is set exactly when `q < 16` and byte `q` at region
`r` is `EMPTY`. -/
theorem emp_getLsbD {r : Nat} {ctrl : Nat → UInt8} {p : Nat} (hm : CtrlIn env r ctrl p)
    (q : Nat) :
    ((movmskB 16 (cmpeqBLanes 2 onesL (grpL r))).eval env).getLsbD q =
      (decide (q < 16) && (ctrl (p + q) == ProverAsm.Runtime.HashTable.ctrlEmpty)) := by
  rw [movmsk_cmpeq_getLsbD]
  by_cases hq : q < 16
  · rw [byteV_onesL hq, byteV_grpL r hq, hm q hq, Option.getD_some]
    simp only [hq, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, eq_comm, ← UInt8.toNat_inj]
    rfl
  · simp [hq]

/-- **`leading_zeros`**: the run before bucket `I`, the group before at region `3`. -/
theorem lz_eval {t : ProverAsm.Runtime.HashTable.RawTable K V} {I : Nat}
    (hb : CtrlIn env 3 t.ctrl (ProverAsm.Runtime.HashTable.RawTable.beforeOf t.mask I)) :
    (Sym.bin .merge .W16 befMask (.un .clz .W16 befMask)).eval env =
      BitVec.ofNat 64 (t.runBefore I) := by
  have hE := emp_getLsbD hb
  -- The leading zeros of the 16-bit mask, as a search from its top bit.
  have hclz : ((befMask.eval env).setWidth 16).clz.toNat = t.runBefore I := by
    rw [BitVec.clz_eq_reverse_ctz, ctz_eq_find _ (le_refl 16) (fun h ↦ absurd h (lt_irrefl _)),
      ProverAsm.Runtime.HashTable.RawTable.runBefore, firstOr16_eq]
    congr 1
    apply find?_range_congr
    intro e he
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_setWidth]
    show _ = (_ == _)
    rw [show befMask = movmskB 16 (cmpeqBLanes 2 onesL (grpL 3)) from rfl, hE]
    simp [he, show 16 - 1 - e < 16 by omega]
  have hrun : t.runBefore I ≤ 16 := firstOr16_le _
  simp only [Sym.eval, BinOp.apply, UnOp.apply, ext, low, Width.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_replaceLow (by decide) _ _ hj, BitVec.getLsbD_ofNat]
  by_cases hj16 : j < 16
  · simp only [hj16, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and]
    rw [← BitVec.testBit_toNat, hclz]
  · have hlt : t.runBefore I < 2 ^ j := Nat.lt_of_le_of_lt hrun
      (Nat.lt_of_lt_of_le (show 16 < 2 ^ 5 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hj16, ↓reduceIte, Nat.testBit_lt_two_pow hlt]
    rw [show befMask = movmskB 16 (cmpeqBLanes 2 onesL (grpL 3)) from rfl, hE]
    simp [hj16]

/-- **`trailing_zeros`**: the run from bucket `I`, its group at region `4`. -/
theorem tz_eval {t : ProverAsm.Runtime.HashTable.RawTable K V} {I : Nat}
    (ha : CtrlIn env 4 t.ctrl I) :
    (Sym.un .ctz .W32 (.bin .or .W32 atMask (.lit 65536))).eval env =
      BitVec.ofNat 64 (t.runAfter I) := by
  have hE := emp_getLsbD ha
  set y : BitVec 32 := (atMask.eval env).setWidth 32 ||| (BitVec.ofNat 64 65536).setWidth 32
    with hy
  have hy16 : y.getLsbD 16 = true := by simp [hy]
  have hyj : ∀ j < 16, y.getLsbD j = (t.ctrl (I + j) == ProverAsm.Runtime.HashTable.ctrlEmpty) :=
    fun j hj ↦ by
      have h0 : (65536 : Nat).testBit j = false := by
        rw [show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_two_pow]
        exact decide_eq_false (by omega)
      rw [hy, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
        show atMask = movmskB 16 (cmpeqBLanes 2 onesL (grpL 4)) from rfl, hE,
        BitVec.getLsbD_ofNat, h0]
      simp [hj, show j < 32 by omega]
  have hctz : y.ctz.toNat = t.runAfter I := by
    rw [ctz_eq_find y (by decide) (fun _ ↦ hy16),
      ProverAsm.Runtime.HashTable.RawTable.runAfter, firstOr16_eq]
    congr 1
    exact find?_range_congr hyj
  simp only [Sym.eval, BinOp.apply, UnOp.apply, ext, low, Width.bits]
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, ← hy]
  apply BitVec.eq_of_toNat_eq
  have h := hctz ▸ (BitVec.isLt y.ctz)
  rw [BitVec.toNat_setWidth, hctz, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

/-- **The two runs, added** (`addl`). -/
theorem runSum_eval {t : ProverAsm.Runtime.HashTable.RawTable K V} {I : Nat}
    (hb : CtrlIn env 3 t.ctrl (ProverAsm.Runtime.HashTable.RawTable.beforeOf t.mask I))
    (ha : CtrlIn env 4 t.ctrl I) :
    runSum.eval env = BitVec.ofNat 64 (t.runBefore I + t.runAfter I) := by
  have hB : t.runBefore I ≤ 16 := firstOr16_le _
  have hA : t.runAfter I ≤ 16 := firstOr16_le _
  show BinOp.apply .add .W32 ((Sym.bin .merge .W16 befMask (.un .clz .W16 befMask)).eval env)
    ((Sym.un .ctz .W32 (.bin .or .W32 atMask (.lit 65536))).eval env) = _
  rw [lz_eval hb, tz_eval ha]
  simp only [BinOp.apply, ext, low, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show t.runBefore I < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show t.runAfter I < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show t.runBefore I < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show t.runAfter I < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show t.runBefore I + t.runAfter I < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show t.runBefore I + t.runAfter I < 2 ^ 64 by omega)]

/-- **The branch** (`cmpw $15; ja`): `DELETED` exactly when `erase` marks the bucket so. -/
theorem zDel_eval {t : ProverAsm.Runtime.HashTable.RawTable K V} {I : Nat}
    (hb : CtrlIn env 3 t.ctrl (ProverAsm.Runtime.HashTable.RawTable.beforeOf t.mask I))
    (ha : CtrlIn env 4 t.ctrl I) : zDel.eval env = t.eraseDel I := by
  have hB : t.runBefore I ≤ 16 := firstOr16_le _
  have hA : t.runAfter I ≤ 16 := firstOr16_le _
  have hle : t.runBefore I + t.runAfter I ≤ 32 := by omega
  simp only [zDel, SBool.eval, Sym.eval, runSum_eval hb ha, CmpOp.apply, low, Width.bits,
    ProverAsm.Runtime.HashTable.RawTable.eraseDel]
  have hs : BitVec.setWidth 16 (BitVec.ofNat 64 (t.runBefore I + t.runAfter I)) =
      BitVec.ofNat 16 (t.runBefore I + t.runAfter I) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hs, show BitVec.setWidth 16 (BitVec.ofNat 64 15) = BitVec.ofNat 16 15 from rfl]
  generalize t.runBefore I + t.runAfter I = s at hle ⊢
  interval_cases s <;> decide

end

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
