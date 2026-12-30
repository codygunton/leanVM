module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Reach
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Vals
public import ProverX64V3Clmul.Execute.SegWalk.Swap

/-!
# `Segment::over` and the cache's insert (x86-64): ranges, a word written, a slot's mirror
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_off)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Pool.Fixups (and_mask_mod)

public section

/-- Bytes in a range as bytes of a larger one. -/
theorem inRange_part {b p : BitVec 64} {N o k : Nat} (hnw : NoWrap b N) (hk : o + k ≤ N)
    (h : InRange (b + BitVec.ofNat 64 o) k p) : InRange b N p :=
  inRange_of_off hnw hk h

theorem inRange_add {b p : BitVec 64} {o n : Nat} (h1 : b.toNat + o ≤ p.toNat)
    (h2 : p.toNat < b.toNat + o + n) : InRange (b + BitVec.ofNat 64 o) n p := by
  unfold InRange
  rw [BitVec.toNat_sub, toNat_add_of_lt (by omega)]
  omega

theorem inRange_of_le {b p : BitVec 64} {n : Nat} (h1 : b.toNat ≤ p.toNat) (h2 : p.toNat < b.toNat + n) :
    InRange b n p := by
  unfold InRange
  rw [BitVec.toNat_sub]
  omega

/-- **A word written**: the newest write covering its `n` bytes. -/
theorem word_of_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r o n : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i)) {x : Nat}
    (hx : (v.eval env).toNat = x) (hlt : x < 256 ^ n) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n x :=
  wordAt_of_digits hlt fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, ProverX64V3Clmul.Hints.byteOf_eq', hx]

theorem byteOf_trunc8 (v : BitVec 64) :
    Sym.byteOf (UnOp.apply .trunc .W8 v) 0 = UInt8.ofNat (v.toNat % 256) := by
  simp only [Sym.byteOf, UnOp.apply, toNat_ext, toNat_low, Width.bits, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one]

/-- Two parts of a range at separate offsets are apart. -/
theorem apart_offs {b : BitVec 64} {m o k o' k' : Nat} (hnw : NoWrap b m) (h1 : o + k ≤ m)
    (h2 : o' + k' ≤ m) (hk : 0 < k) (hk' : 0 < k') (hs : o + k ≤ o' ∨ o' + k' ≤ o) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') k' := by
  unfold Apart NoWrap at *
  rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
  omega

/-- A part of a range apart from another. -/
theorem apart_sub {a b : BitVec 64} {n m o k : Nat} (h : Apart a n b m) (hnw : NoWrap b m)
    (hk : o + k ≤ m) (hk0 : 0 < k) : Apart a n (b + BitVec.ofNat 64 o) k := by
  unfold Apart NoWrap at *
  rw [toNat_add_of_lt (by omega)]
  omega

/-- `set_ctrl`'s mirror: `((I - 16) & mask) + 16`. -/
theorem mirror_eval {K V : Type} {g : HashTable.RawTable K V} (hs : g.Shape)
    (hm : g.mask < 2 ^ 64) (I : Nat) :
    ((BitVec.ofNat 64 I + BitVec.ofNat 64 18446744073709551600) &&& BitVec.ofNat 64 g.mask) =
      BitVec.ofNat 64 (HashTable.RawTable.mirrorPos g.mask I - 16) := by
  obtain ⟨b, hb⟩ := hs.pow2
  have hb64 : b ≤ 64 := by
    by_contra h
    have : 2 ^ 65 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨q, hq⟩ : g.mask + 1 ∣ 2 ^ 64 := by rw [hb]; exact Nat.pow_dvd_pow 2 hb64
  have e : (I + 18446744073709551600) % (g.mask + 1) = (I + 16 * g.mask) % (g.mask + 1) := by
    have h1 : (I + 18446744073709551600 + (g.mask + 1) * 16) % (g.mask + 1) =
        (I + 18446744073709551600) % (g.mask + 1) := Nat.add_mul_mod_self_left _ _ _
    have h2 : (I + 16 * g.mask + (g.mask + 1) * q) % (g.mask + 1) =
        (I + 16 * g.mask) % (g.mask + 1) := Nat.add_mul_mod_self_left _ _ _
    rw [← h1, ← h2, ← hq]
    congr 1
    omega
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    and_mask_mod hm, hs.and_mask, e, HashTable.RawTable.mirrorPos, Nat.add_sub_cancel,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos _)) hm)).symm

theorem mirror_le {K V : Type} (g : HashTable.RawTable K V) (I : Nat) :
    16 ≤ HashTable.RawTable.mirrorPos g.mask I ∧
      HashTable.RawTable.mirrorPos g.mask I ≤ g.mask + 16 := by
  have := Nat.mod_lt (I + 16 * g.mask) (show 0 < g.mask + 1 by omega)
  unfold HashTable.RawTable.mirrorPos
  omega

theorem bounds_align {env : Env} [Kraken.Labels] {r : Nat} {b : BitVec 64} (hb : env.base r = b)
    (ha : b.toNat % 16 = 0) :
    AllOf (fun p : Sym × Nat => (p.1.eval env).toNat < p.2) [alignFact r 16] := by
  refine ⟨?_, trivial⟩
  show ((Sym.bin .and .W64 (.ptr r 0) (.lit 15)).eval env).toNat < 1
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
    show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
