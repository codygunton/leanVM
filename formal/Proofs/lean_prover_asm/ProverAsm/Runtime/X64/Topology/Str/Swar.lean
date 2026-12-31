module

public import ProverAsm.Runtime.X64.Topology.Value

/-!
# The word test of `core::slice::memchr`

It tests 8 bytes at once: for `K` the word of bytes `0, 1, …, 1` and `M` of bytes `0x80`, a word `x` with
`((K - x) | x) & M = M` has no zero byte (`no_zero_byte`), and `x` is the word read, xored with the byte looked for in
every place (`splat_byte`). `block_free` is the test of two words, as the code joins them.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The constant that the word is taken from. -/
def swarK : BitVec 64 := BitVec.ofNat 64 72340172838076672

/-- The high bits. -/
def swarM : BitVec 64 := BitVec.ofNat 64 9259542123273814144

/-- The byte `b` in every place of a word. -/
def splat (b : Nat) : BitVec 64 := BitVec.ofNat 64 72340172838076673 * BitVec.ofNat 64 b

end

public section

/-- **A word that passes the test has no zero byte.** -/
theorem no_zero_byte {x : BitVec 64} (h : ((swarK - x) ||| x) &&& swarM = swarM) {j : Nat} (hj : j < 8) :
    x.toNat / 2 ^ (8 * j) % 256 ≠ 0 := fun h0 ↦ by
  have hM : ∀ j < 8, swarM.getLsbD (8 * j + 7) = true := by decide +kernel
  have h1 := congrArg (fun y ↦ y.getLsbD (8 * j + 7)) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, hM j hj, Bool.and_true, Bool.or_eq_true] at h1
  unfold BitVec.getLsbD at h1
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_true_eq,
    BitVec.toNat_sub, show swarK.toNat = 72340172838076672 by decide +kernel] at h1
  have hx := x.isLt
  generalize x.toNat = n at h0 h1 hx
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at h0 h1 hx <;> omega

/-- Every byte of `splat b` is `b`. -/
theorem splat_byte {b j : Nat} (hb : b < 256) (hj : j < 8) : (splat b).toNat / 2 ^ (8 * j) % 256 = b := by
  have h : ∀ b < 256, ∀ j < 8, (splat b).toNat / 2 ^ (8 * j) % 256 = b := by decide +kernel
  exact h b hb j hj

/-- The byte looked for gives a zero byte. -/
theorem xor_byte {u v : BitVec 64} {j : Nat} (h : u.toNat / 2 ^ (8 * j) % 256 = v.toNat / 2 ^ (8 * j) % 256) :
    (u ^^^ v).toNat / 2 ^ (8 * j) % 256 = 0 := by
  rw [BitVec.toNat_xor, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, show 256 = 2 ^ 8 from rfl,
    Nat.xor_mod_two_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 from rfl, h,
    Nat.xor_self]

/-- **The test of a word read** at `off` in region `r`: none of its bytes is `b`. -/
theorem word_free {env : Env} {r off b : Nat} (hb : b < 256)
    (h : ((swarK - (splat b ^^^ env.load r off 8)) ||| (splat b ^^^ env.load r off 8)) &&& swarM = swarM) {j : Nat}
    (hj : j < 8) : ((env.mem0.get? (env.base r + BitVec.ofNat 64 (off + j))).getD 0).toNat ≠ b := fun he ↦ by
  refine no_zero_byte h hj (xor_byte ?_)
  rw [splat_byte hb hj, ← he, ← byteOf_load hj (Nat.le_refl 8), byteOf, UInt8.toNat_ofNat']

/-- The two tests, as the code joins them. -/
theorem both_words {a b m : BitVec 64} (h : a &&& (b &&& m) = m) : a &&& m = m ∧ b &&& m = m := by
  have h1 : ∀ i, (a.getLsbD i && (b.getLsbD i && m.getLsbD i)) = m.getLsbD i := fun i ↦ by
    rw [← BitVec.getLsbD_and, ← BitVec.getLsbD_and, h]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;> rw [BitVec.getLsbD_and] <;> have h2 := h1 i <;>
    revert h2 <;> cases a.getLsbD i <;> cases b.getLsbD i <;> cases m.getLsbD i <;> decide

/-- **Two words that pass**: none of the 16 bytes at region `r` is `b`. -/
theorem block_free {env : Env} {r b : Nat} (hb : b < 256)
    (h : ((swarK - (splat b ^^^ env.load r 8 8)) ||| (splat b ^^^ env.load r 8 8)) &&&
      (((swarK - (splat b ^^^ env.load r 0 8)) ||| (splat b ^^^ env.load r 0 8)) &&& swarM) = swarM) {j : Nat}
    (hj : j < 16) : ((env.mem0.get? (env.base r + BitVec.ofNat 64 j)).getD 0).toNat ≠ b := by
  obtain ⟨h1, h2⟩ := both_words h
  by_cases hj' : j < 8
  · have := word_free hb h2 hj'
    rwa [Nat.zero_add] at this
  · have := word_free hb h1 (j := j - 8) (by omega)
    rwa [show 8 + (j - 8) = j by omega] at this

end

end ProverAsm.Runtime.Topo
