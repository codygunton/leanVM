module

public import ProverAsm.Runtime.HashTable
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.Masks
import ProverAsm.Commit.X64.Arith
import ProverAsm.Heavy

/-!
# What the walks of a `reserve_rehash` compute

hashbrown's `reserve_rehash` has the same code for each entry of 24 bytes: the hash set of `TOPOLOGY`'s setup and the names' map of
`Plan::new`. Here is what both proofs use of it.

- `Pow`, `tabBlk`, `block_pow`, `bucket_base`: the block of a table of `b` buckets; `old_off`, `no_wrap`: its control bytes' offset, as the code
  computes it.
- `al0`, `al16_ok`: the facts on a region's address that a walk asks for.
- `mask_zero`, `slot_test`: the branches on a group's mask and on a bucket's control byte; `mirror_apply`: where the mirror byte goes.
- `apart_sub`, `in_part`: ranges of blocks.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Rehash

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

@[expose] public section

/-- The block of a table of `b` buckets. -/
abbrev tabBlk (nb : BitVec 64) (b : Nat) : Blk := (nb, 25 * b + 16)

/-- A number of buckets: a power of two of at least 4. -/
def Pow (b : Nat) : Prop := ∃ e, b = 2 ^ e ∧ 2 ≤ e

end

public section

/-! ## Blocks -/

theorem add_sub_ofNat {x : BitVec 64} {p q : Nat} (h : q ≤ p) :
    x + BitVec.ofNat 64 p - BitVec.ofNat 64 q = x + BitVec.ofNat 64 (p - q) := by
  have h1 : BitVec.ofNat 64 p = BitVec.ofNat 64 (p - q) + BitVec.ofNat 64 q := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]

/-- Bucket `i`, from the block's start. -/
theorem bucket_base {nb : BitVec 64} {b i : Nat} (hi : i < b) :
    HashTable.bucketAt (nb + BitVec.ofNat 64 (24 * b)) 24 i = nb + BitVec.ofNat 64 (24 * (b - 1 - i)) := by
  unfold HashTable.bucketAt
  rw [add_sub_ofNat (by omega), show 24 * b - 24 * (i + 1) = 24 * (b - 1 - i) by omega]

theorem Pow.four {b : Nat} (h : Pow b) : ∃ q, b = 4 * q ∧ 0 < q := by
  obtain ⟨e, rfl, he⟩ := h
  refine ⟨2 ^ (e - 2), ?_, Nat.two_pow_pos _⟩
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
  congr 1
  omega

theorem Pow.succ {b : Nat} (h : Pow b) : ∃ n, b - 1 + 1 = 2 ^ n :=
  let ⟨e, he, _⟩ := h
  ⟨e, by rw [Nat.sub_add_cancel (he ▸ Nat.one_le_two_pow), he]⟩

/-- **A table's block.** -/
theorem block_pow {c : BitVec 64} {b : Nat} (h : Pow b) :
    HashTable.block 24 c (b - 1) = [(c - BitVec.ofNat 64 (24 * b), 25 * b + 16)] := by
  obtain ⟨q, hq, h0⟩ := h.four
  have h1 : b - 1 + 1 = b := by omega
  have h2 : ctrlOff 24 b = 24 * b := by unfold ctrlOff; omega
  rw [HashTable.block, ite_eq_right (by omega), h1, h2]
  congr 2
  omega

/-- The size of the old block, as the code computes it. -/
theorem old_off {x : BitVec 64} {n q : Nat} (hx : x.toNat = n) (hn : n < 2 ^ 59) (hq : n + 1 = 4 * q) :
    (((x + x * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 + BitVec.ofNat 64 39) &&&
      BitVec.ofNat 64 18446744073709551600).toNat = 24 * (n + 1) := by
  rw [and_high (c := 4) (by decide)]
  have h2 : (BitVec.ofNat 64 2).toNat = 2 := rfl
  have h8 : (BitVec.ofNat 64 8).toNat = 8 := rfl
  have h39 : (BitVec.ofNat 64 39).toNat = 39 := rfl
  have e1 : (x * BitVec.ofNat 64 2).toNat = 2 * n := by
    rw [BitVec.toNat_mul, hx, h2, Nat.mod_eq_of_lt (by omega)]
    omega
  have e2 : (x + x * BitVec.ofNat 64 2).toNat = 3 * n := by
    rw [BitVec.toNat_add, hx, e1, Nat.mod_eq_of_lt (by omega)]
    omega
  have e3 : ((x + x * BitVec.ofNat 64 2) * BitVec.ofNat 64 8).toNat = 24 * n := by
    rw [BitVec.toNat_mul, e2, h8, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_add, e3, h39, Nat.mod_eq_of_lt (by omega)]
  omega

/-- No table is so large that its block's size wraps around to `0`. The code's constant is a variable here: the
elaborator would unfold the literal. -/
theorem no_wrap {n N : Nat} (hn : n < 2 ^ 59) (hN : ¬ N < 25 * 2 ^ 59) : (24 * (n + 1) + n) % 2 ^ 64 ≠ N :=
    fun h ↦ by
  have h1 : 24 * (n + 1) + n < 25 * 2 ^ 59 := by omega
  have h2 : (24 * (n + 1) + n) % 2 ^ 64 = 24 * (n + 1) + n := Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))
  exact hN (Nat.lt_of_le_of_lt (Nat.le_of_eq (h.symm.trans h2)) h1)

theorem word_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 :=
  Nat.lt_of_lt_of_eq (h.2 ▸ wordOf_lt_pow d a 8) (by decide)

/-- Ranges of two blocks apart are apart. -/
theorem apart_sub {a a' : BitVec 64} {N N' o n o' n' : Nat} (h : NoWrap a N) (h' : NoWrap a' N')
    (hd : Apart a N a' N') (h1 : o + n ≤ N) (h2 : o' + n' ≤ N') (hn : 0 < n) (hn' : 0 < n') :
    Apart (a + BitVec.ofNat 64 o) n (a' + BitVec.ofNat 64 o') n' := by
  unfold NoWrap at h h'
  unfold Apart at hd ⊢
  rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
  omega

/-- An offset of a block is in a part of it just when the numbers say so. -/
theorem in_part {a : BitVec 64} {N o n q : Nat} (h : NoWrap a N) (h1 : o + n ≤ N) (hn : 0 < n) (hq : q < N) :
    InRange (a + BitVec.ofNat 64 o) n (a + BitVec.ofNat 64 q) ↔ o ≤ q ∧ q < o + n := by
  unfold NoWrap at h
  have e1 : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_of_lt (by omega)
  have e2 : (a + BitVec.ofNat 64 q).toNat = a.toNat + q := toNat_add_of_lt (by omega)
  rw [Sym.inRange_iff (by omega), e1, e2]
  omega

/-! ## Values -/

theorem and_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 y = BitVec.ofNat 64 (x &&& y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)]

/-- One less, of a count. -/
theorem pred_ofNat (n : Nat) : BitVec.ofNat 64 (n + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- The byte a one-byte store writes. -/
theorem byte_trunc (y : BitVec 64) : byteOf (UnOp.apply .trunc .W8 y) 0 = UInt8.ofNat y.toNat := by
  apply UInt8.toNat_inj.mp
  rw [byteOf, UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  simp only [UnOp.apply]
  rw [toNat_ext, toNat_low]
  exact Nat.mod_mod _ _

theorem shr57 (x : BitVec 64) : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 57)).toNat = x.toNat / 2 ^ 57 := by
  rw [ProverAsm.Commit.X64.shr_toNat _ (by decide)]
  exact Nat.shiftRight_eq_div_pow _ _

/-- **The mirror's place**: `(i - 16) & mask`, from which the code writes it at 16. -/
theorem mirror_apply {i m n : Nat} (hm : m + 1 = 2 ^ n) (hn : n ≤ 64) :
    BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 18446744073709551600)) (BitVec.ofNat 64 m) =
      BitVec.ofNat 64 (RawTable.mirrorPos m i - 16) := by
  obtain ⟨P, h64⟩ : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn
  have hBpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hP : 0 < P := Nat.pos_of_ne_zero (by rintro rfl; simp at h64)
  have hm64 : m < 2 ^ 64 := by
    rw [h64]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hP)
  rw [show RawTable.mirrorPos m i - 16 = (i + 16 * m) % (m + 1) from Nat.add_sub_cancel _ _]
  have hbef : (i + 16 * m) % (m + 1) < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt hbef,
    Nat.mod_eq_of_lt (show 18446744073709551600 < 2 ^ 64 by decide),
    show m = 2 ^ n - 1 by omega, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ ⟨P, h64⟩, Nat.sub_add_cancel Nat.one_le_two_pow]
  -- Both sides are `i` less 16, modulo `2 ^ n`.
  apply Nat.ModEq.add_right_cancel' 16
  unfold Nat.ModEq
  rw [Nat.add_assoc (i % 2 ^ 64), show (18446744073709551600 : Nat) + 16 = 2 ^ 64 from rfl,
    h64, Nat.add_mul_mod_self_left, Nat.mod_mul_right_mod,
    show i + 16 * (2 ^ n - 1) + 16 = i + 2 ^ n * 16 by omega, Nat.add_mul_mod_self_left]

section
variable [Kraken.Labels]

/-- An alias's fact, from the address of its region. -/
theorem al0 {env : Env} {r n : Nat} {a : BitVec 64} {x : Sym} (hb : env.regions[r]? = some (a, n))
    (hx : x.eval env = a) : x.eval env = env.base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hb, hx]
  exact (BitVec.add_zero _).symm

/-- A region's alignment, as an aligned load checks it. -/
theorem al16_ok {env : Env} {r n : Nat} {a : BitVec 64} (hb : env.regions[r]? = some (a, n)) (ha : a.toNat % 16 = 0) :
    ((al16 r).1.eval env).toNat < (al16 r).2 := by
  show ((Sym.bin .and .W64 (.ptr r ((0 : Nat) : Int)) (.lit 15)).eval env).toNat < 1
  rw [Sym.eval, eval_ptr hb 0]
  simp only [BinOp.apply, low_W64, ext_W64, Sym.eval]
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_add, show (BitVec.ofNat 64 0).toNat = 0 from rfl]
  have := a.isLt
  rw [Nat.add_zero, Nat.mod_eq_of_lt this]
  omega

theorem and_eval {env : Env} {x y : Sym} : (Sym.bin .and .W64 x y).eval env = x.eval env &&& y.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- **A group's mask is zero**, as `testl` checks it. -/
theorem mask_zero {env : Env} {f : Nat → UInt8} (hg : GrpAt env 1 f) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (msk 1) (msk 1)) (.lit 0)).eval env =
      decide (((msk 1).eval env).toNat = 0) :=
  andZero32 (Nat.lt_trans (msk_specials hg).1 (by decide))

/-- **The byte the slot's bucket has is full**, as `cmpb $0` and `jns` check it. -/
theorem slot_test {env : Env} {a : BitVec 64} {c : UInt8} (hb : env.regions[1]? = some (a, 1))
    (hc : env.mem0.get? a = some c) :
    (SBool.not (.msb .W8 (.bin .sub .W8 (.load 1 0 1) (.lit 0)))).eval env = decide (c.toNat < 0x80) := by
  have hl : env.load 1 0 1 = BitVec.ofNat 64 c.toNat := by
    have hlt := c.toNat_lt
    have hx : (BitVec.ofNat 64 c.toNat).toNat = c.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
    have hw : WordAt env.mem0 a 1 (BitVec.ofNat 64 c.toNat).toNat := wordAt_of_bytes (by rw [hx]; exact hlt)
      fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _, hc, byteOf, hx, Nat.mul_zero, Nat.pow_zero,
          Nat.div_one, UInt8.ofNat_toNat]
    rw [hx] at hw
    exact load_word (by rw [Env.base_eq hb]; exact BitVec.add_zero _) hw
  simp only [SBool.eval, Sym.eval, hl]
  have key : ∀ x : BitVec 8, (!(low .W8 (BinOp.apply .sub .W8 (BitVec.ofNat 64 x.toNat) (BitVec.ofNat 64 0))).msb) =
      decide (x.toNat < 0x80) := by decide
  have := key c.toBitVec
  exact this

end

end

end ProverAsm.Runtime.Topo.HashSet.Rehash
