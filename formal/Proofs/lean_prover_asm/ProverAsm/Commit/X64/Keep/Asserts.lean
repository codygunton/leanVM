module

public import ProverAsm.Commit.X64.Keep.NewArgs
public import ProverAsm.Commit.X64.Keep.PlanArith
public import ProverAsm.Contract.Commit.Room

/-!
# The asserts of `commit_keeping` that `CommitPre` meets

From 3267 on the code checks `log_n`, the rate, the message's length and the plan's numbers, and each check has a panic.
Here are the values of the checks: under `CommitPre`'s bounds each passes, but for `log_n ≥ 16`, which the statement
does not ask, and the bound on the window's bytes (`Sized`, in `Keep/Hold.lean`).

- `start_asserts`: the checks before the call of `MerkleBuilder::new`;
- `popcnt_pow`: the block's rows are a power of two;
- `npo_ne`: `next_power_of_two` of at most `2^62` threads does not overflow.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Commit.X64 (rowWordsOf)

public section

/-- A condition that a path takes and that fails. -/
theorem dead {b : Bool} (h : b = true) (d : b = false) : False := by rw [d] at h; exact absurd h (by decide)

theorem eq_self (a : BitVec 64) : CmpOp.apply .eq .W64 a a = true := by simp [CmpOp.apply]

theorem popcnt_pow : ∀ k < 64,
    CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ k))) (BitVec.ofNat 64 1) = true := by
  decide +kernel

/-- **The rounded thread count is not `0`.** -/
theorem npo_ne {n : Nat} (h1 : 1 ≤ n) (h : n ≤ 2 ^ 62) : BitVec.ofNat 64 n.nextPowerOfTwo ≠ 0#64 := by
  have key : ∀ k < 64, BitVec.ofNat 64 (2 ^ k) ≠ 0#64 := by decide +kernel
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · rw [show n = 1 by omega, Nat.nextPowerOfTwo_eq_self Nat.isPowerOfTwo_one]
    decide
  · rw [npo_log h2]
    have := (Nat.log2_lt (n := n - 1) (k := 62) (by omega)).mpr (by omega)
    exact key _ (by omega)

theorem row_ge {n : Nat} (h : n ≤ 64) : n ≤ rowWordsOf n := by
  unfold rowWordsOf
  omega

/-- `new`'s assertions pass on the commitment's arguments. -/
theorem new_args {N nl : Nat} (hN : N ≤ 57) (h1 : 1 ≤ nl) (h64 : nl ≤ 64) :
    ProverAsm.Contract.Commit.Room.NewArgs (2 ^ N) (rowWordsOf nl) nl 64 :=
  ⟨⟨N, rfl, by omega⟩, ⟨h1, row_ge h64, Nat.min_le_right _ _⟩, by omega⟩

section
variable [Kraken.Labels] {env : Env}

theorem lanes1S_eval {L nl : Nat} (h24 : (env.vars 24).toNat = nl * 2 ^ (L - 6)) (h25 : (env.vars 25).toNat = L)
    (hL : 6 ≤ L) (hB : L - 6 < 64) (h1 : 1 ≤ nl) : lanes1S.eval env = BitVec.ofNat 64 (nl - 1) := by
  show BinOp.apply .add .W64 (lanesS.eval env) (BitVec.ofNat 64 18446744073709551615) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  exact add_neg (lanesS_eval h24 h25 hL hB) h1 rfl

omit [Kraken.Labels] in
/-- A left shift that loses no bit. -/
theorem shl_toNat {x c : BitVec 64} {j : Nat} (hc : shiftCount .W64 c = j) (h : x.toNat * 2 ^ j < 2 ^ 64) :
    (BinOp.apply .shl .W64 x c).toNat = x.toNat * 2 ^ j := by
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt h

omit [Kraken.Labels] in
theorem shiftCount_of {c : BitVec 64} {j : Nat} (h : c.toNat % 64 = j) : shiftCount .W64 c = j := by
  rw [shiftCount, toNat_low, show shiftMask Width.W64 = 2 ^ 6 - 1 from rfl,
    show (2 : Nat) ^ Width.W8.bits = 2 ^ 8 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The checks before `new`'s call pass**: the message's length is `n_lanes · 2^(log_n - 6)`, as given and as divided,
the rate is not `0`, and `n_lanes` is in `1..64`. -/
theorem start_asserts {L ρ nl : Nat} (h22 : (env.vars 22).toNat = ρ) (h25 : (env.vars 25).toNat = L)
    (h24 : (env.vars 24).toNat = nl * 2 ^ (L - 6)) (hlen : (env.vars 24).toNat = (env.vars 26).toNat * 2 ^ (L - 6))
    (hL : 6 ≤ L) (hB : L - 6 < 64) (hρ : 1 ≤ ρ) (h1 : 1 ≤ nl) (h64 : nl ≤ 64) :
    (SBool.not (.cmp .eq .W64 (.var 24) (.bin .shl .W64 (.var 26)
      (.un .trunc .W32 (.bin .add .W64 (.var 25) (.lit 58)))))).eval env = false ∧
    (SBool.cmp .eq .W64 (.var 22) (.lit 0)).eval env = false ∧
    (SBool.not (.cmp .eq .W64 (.var 24) (.bin .shl .W64 lanesS blockS))).eval env = false ∧
    (SBool.not (.cmp .ult .W64 lanes1S (.lit 64))).eval env = false := by
  have hlt := (env.vars 24).isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (!CmpOp.apply .eq .W64 (env.vars 24) (BinOp.apply .shl .W64 (env.vars 26)
      (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (env.vars 25) (BitVec.ofNat 64 58))))) = false
    have hc : shiftCount .W64 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (env.vars 25) (BitVec.ofNat 64 58))) =
        L - 6 := by
      refine shiftCount_of ?_
      simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64]
      rw [toNat_ext, toNat_low, BitVec.toNat_add, BitVec.toNat_ofNat, h25,
        show (2 : Nat) ^ Width.W32.bits = 2 ^ 32 from rfl]
      omega
    have e : BinOp.apply .shl .W64 (env.vars 26)
        (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (env.vars 25) (BitVec.ofNat 64 58))) = env.vars 24 :=
      BitVec.eq_of_toNat_eq (by rw [shl_toNat hc (by rw [← hlen]; exact hlt), hlen])
    rw [e, eq_self]
    rfl
  · show CmpOp.apply .eq .W64 (env.vars 22) (BitVec.ofNat 64 0) = false
    simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
    intro h
    rw [h] at h22
    simp at h22
    omega
  · show (!CmpOp.apply .eq .W64 (env.vars 24) (BinOp.apply .shl .W64 (lanesS.eval env) (blockS.eval env))) = false
    have hl := lanesS_eval h24 h25 hL hB
    have hc : shiftCount .W64 (blockS.eval env) = L - 6 := by
      refine shiftCount_of ?_
      rw [blockS_eval h25 hL, BitVec.toNat_ofNat]
      omega
    have e : BinOp.apply .shl .W64 (lanesS.eval env) (blockS.eval env) = env.vars 24 :=
      BitVec.eq_of_toNat_eq (by rw [shl_toNat hc (by rw [hl, ← h24]; exact hlt), hl, h24])
    rw [e, eq_self]
    rfl
  · show (!CmpOp.apply .ult .W64 (lanes1S.eval env) (BitVec.ofNat 64 64)) = false
    rw [lanes1S_eval h24 h25 hL hB h1, ult_nat (by omega) (by decide), decide_eq_true (by omega)]
    rfl

end

end

end ProverAsm.Commit.X64.Keep
