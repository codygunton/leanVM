import ProverX64V3Clmul.Runtime.Threads.Pool.Off

/-!
# Memories built from numbers (threads, the examples)

The examples' states need memories with given words at given places. `fillW a v n d` is `d` with the `n` bytes from
`a` holding `v 0`, `v 1`, ...; `byteOf v` gives the bytes of a number, little-endian. `fillW_get` and `fillW_at`
read a byte, `wordAt_of_bytes` a word from its bytes.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 ProverAsm.Runtime

/-- Byte `j` of the number `v`, little-endian. -/
def byteOf (v j : Nat) : UInt8 := UInt8.ofNat (v / 256 ^ j % 256)

/-- `d` with the `n` bytes from `a` holding `v 0`, `v 1`, .... -/
def fillW (a : BitVec 64) (v : Nat → UInt8) : Nat → DataMem → DataMem
  | 0, d => d
  | n + 1, d => (fillW a v n d).insert (a + BitVec.ofNat 64 n) (v n)

theorem fillW_get (a : BitVec 64) (v : Nat → UInt8) (d : DataMem) : ∀ n, n ≤ 2 ^ 64 → ∀ q,
    (fillW a v n d).get? q = if (q - a).toNat < n then some (v (q - a).toNat) else d.get? q
  | 0, _, q => by simp [fillW]
  | n + 1, hn, q => by
    have ih := fillW_get a v d n (by omega) q
    have hn' : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have key : a + BitVec.ofNat 64 n = q ↔ (q - a).toNat = n :=
      ⟨fun e ↦ by rw [← e, show a + BitVec.ofNat 64 n - a = BitVec.ofNat 64 n by bv_omega, hn'], fun h ↦ by
        have e : q - a = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by rw [h, hn'])
        rw [← e]; bv_omega⟩
    have hL : (fillW a v (n + 1) d).get? q =
        if a + BitVec.ofNat 64 n = q then some (v n) else (fillW a v n d).get? q := by
      simp only [fillW]
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.get?_eq_getElem?]
      simp only [beq_iff_eq]
    rw [hL, ih]
    by_cases h : (q - a).toNat = n
    · simp only [key.2 h, h, ite_true, Nat.lt_succ_self n]
    · have h1 : ¬ a + BitVec.ofNat 64 n = q := fun e ↦ h (key.1 e)
      simp only [h1, ite_false]
      by_cases h' : (q - a).toNat < n
      · simp only [h', ite_true, show (q - a).toNat < n + 1 by omega]
      · simp only [h', ite_false, show ¬ (q - a).toNat < n + 1 by omega]

theorem sum_bytes (v : Nat) : ∀ n, ((List.range n).map fun i ↦ (byteOf v i).toNat * 256 ^ i).sum = v % 256 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_bytes v n, Nat.mod_pow_succ]
    have hb : (byteOf v n).toNat = v / 256 ^ n % 256 := by
      simp only [byteOf, UInt8.toNat_ofNat']
      omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hb, Nat.mul_comm]

/-- **A word from its bytes**: the `n` bytes from `a` are those of `v`, so they hold `v` mod `256 ^ n`. -/
theorem wordAt_of_bytes {d : DataMem} {a : BitVec 64} {v n : Nat}
    (hb : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i)) : WordAt d a n (v % 256 ^ n) := by
  refine ⟨fun i hi ↦ by rw [hb i hi]; rfl, ?_⟩
  unfold wordOf
  rw [← sum_bytes v n]
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hb i (List.mem_range.mp hi)]; rfl

/-- A byte of `fillW` at `a` plus `i`. -/
theorem fillW_at {a : BitVec 64} {v : Nat → UInt8} {n : Nat} (d : DataMem) (hn : n < 2 ^ 64) {i : Nat} (hi : i < n) :
    (fillW a v n d).get? (a + BitVec.ofNat 64 i) = some (v i) := by
  have e : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  rw [fillW_get a v d n (by omega), e]
  simp [hi]

end ProverAsm.Threads.Examples
