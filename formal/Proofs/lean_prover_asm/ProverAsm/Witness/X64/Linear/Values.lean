module

public import ProverAsm.Witness.X64.Linear.Frame

/-!
# The words `positions::linear` computes

For the words `B` of `a` (`bufOf m0.dmem a`), the model's values of what each loop writes:

- `cw B x z w`: word `w` of `c`'s position `64 x + z`, θ's column parity (`colXor`); `Cw B k` its
  frame word `k = 8 (64 x + z) + w`;
- `dw B X z w`: word `w` of `d`'s position `64 X + z`; `Dw B k` its frame word;
- `outW B n w`: word `w` the store of position `n = 64 lane + z` writes, `a`'s XOR `d`'s.

And the walks' words are these (`cSym_eval`, `dSym_eval`, `fSym_eval`), the stores' words are
`linearB`'s (`linearB_eq`).
-/

namespace ProverAsm.Witness.X64.Linear

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.KeccakGkr.Witness (Buf colXor xorW words linearB linear_at colXor_xorW rhoPiSrc)
open ProverAsm.Witness.X64.Tramp.Round (WordBytes load_of_wordBytes)

@[expose] public section

/-- Word `w` of `c`'s position `64 x + z`: the XOR of `a`'s positions `64 (x + 5 y) + z`. -/
def cw (B : Buf) (x z w : Nat) : UInt64 := colXor xorW (words B) x z w

/-- `c`'s frame word `k = 8 (64 x + z) + w`. -/
def Cw (B : Buf) (k : Nat) : BitVec 64 := (cw B (k / 512) (k / 8 % 64) (k % 8)).toBitVec

/-- Word `w` of `d`'s position `64 X + z`: `c[64 ((X + 4) % 5) + z]` XOR
`c[64 ((X + 1) % 5) + (z + 63) % 64]`. -/
def dw (B : Buf) (X z w : Nat) : UInt64 :=
  cw B ((X + 4) % 5) z w ^^^ cw B ((X + 1) % 5) ((z + 63) % 64) w

/-- `d`'s frame word `k` (from the frame's offset `20480`). -/
def Dw (B : Buf) (k : Nat) : BitVec 64 := (dw B (k / 512) (k / 8 % 64) (k % 8)).toBitVec

/-- Word `w` of the store of position `n = 64 lane + z`: `a`'s position `n` XOR
`d[64 (lane % 5) + z]`. -/
def outW (B : Buf) (n w : Nat) : BitVec 64 := (B (8 * n + w) ^^^ dw B (n / 64 % 5) (n % 64) w).toBitVec

end

public section

theorem Cw_eq (B : Buf) {x z w : Nat} (hz : z < 64) (hw : w < 8) :
    Cw B (8 * (64 * x + z) + w) = (cw B x z w).toBitVec := by
  rw [Cw, show (8 * (64 * x + z) + w) / 512 = x by omega,
    show (8 * (64 * x + z) + w) / 8 % 64 = z by omega, show (8 * (64 * x + z) + w) % 8 = w by omega]

theorem Dw_eq (B : Buf) {X z w : Nat} (hz : z < 64) (hw : w < 8) :
    Dw B (8 * (64 * X + z) + w) = (dw B X z w).toBitVec := by
  rw [Dw, show (8 * (64 * X + z) + w) / 512 = X by omega,
    show (8 * (64 * X + z) + w) / 8 % 64 = z by omega, show (8 * (64 * X + z) + w) % 8 = w by omega]

/-- The column parity's words as `a`'s. -/
theorem cw_eq (B : Buf) (x z w : Nat) :
    cw B x z w = B (8 * (64 * x + z) + w) ^^^ B (8 * (64 * (x + 5) + z) + w) ^^^
      B (8 * (64 * (x + 10) + z) + w) ^^^ B (8 * (64 * (x + 15) + z) + w) ^^^
      B (8 * (64 * (x + 20) + z) + w) := rfl

/-- **The stores' words are `linearB`'s**: word `w` of position `p` is `a`'s position
`rhoPiSrc p` XOR `d`'s. -/
theorem linearB_eq (B v : Buf) {p w : Nat} (hp : p < 1600) (hw : w < 8) :
    linearB B v (8 * p + w) =
      B (8 * rhoPiSrc p + w) ^^^ dw B (rhoPiSrc p / 64 % 5) (rhoPiSrc p % 64) w := by
  simp only [linearB, show (8 * p + w) / 8 = p by omega, show (8 * p + w) % 8 = w by omega]
  rw [linear_at _ _ _ _ hp]
  rfl

section
variable [Kraken.Labels]

/-- `c`'s word, as the walk computes it from `a`'s words at region 0. -/
theorem cSym_eval {env : Env} {B : Buf} {x z w : Nat}
    (hl : ∀ y < 5, env.load 0 (20480 * y + 8 * w) 8 = (B (8 * (64 * (x + 5 * y) + z) + w)).toBitVec) :
    (cSym w).eval env = (cw B x z w).toBitVec := by
  have h0 := hl 0 (by decide)
  have h1 := hl 1 (by decide)
  have h2 := hl 2 (by decide)
  have h3 := hl 3 (by decide)
  have h4 := hl 4 (by decide)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one] at h0 h1 h2 h3 h4
  simp only [cSym, Sym.eval, BinOp.apply, low_W64, ext_W64]
  show env.load 0 (81920 + 8 * w) 8 ^^^ env.load 0 (8 * w) 8 ^^^ env.load 0 (61440 + 8 * w) 8 ^^^
    env.load 0 (40960 + 8 * w) 8 ^^^ env.load 0 (20480 + 8 * w) 8 = _
  rw [show 81920 = 20480 * 4 from rfl, show 61440 = 20480 * 3 from rfl,
    show 40960 = 20480 * 2 from rfl, h0, h4, h3, h2, h1, cw_eq]
  simp only [UInt64.toBitVec_xor, show x + 5 * 2 = x + 10 by omega,
    show x + 5 * 3 = x + 15 by omega, show x + 5 * 4 = x + 20 by omega]
  ac_rfl

/-- `d`'s word, as the walk computes it from `c`'s words in the frame. -/
theorem dSym_eval {env : Env} {B : Buf} {n w : Nat}
    (hl : ∀ x < 5, ∀ z < 64, env.load 0 (4096 * x + 64 * z + 8 * w) 8 = (cw B x z w).toBitVec) :
    (dSym n w).eval env = (dw B (n / 64) (n % 64) w).toBitVec := by
  simp only [dSym, Sym.eval, BinOp.apply, low_W64, ext_W64]
  show env.load 0 _ 8 ^^^ env.load 0 _ 8 = _
  rw [hl _ (by omega) _ (by omega), hl _ (by omega) _ (by omega), dw, UInt64.toBitVec_xor]
  exact BitVec.xor_comm _ _

/-- A store's word, from `a`'s word (region 0) and `d`'s (region 1). -/
theorem fSym_eval {env : Env} {w : Nat} {x y : BitVec 64} (h0 : env.load 0 (8 * w) 8 = x)
    (h1 : env.load 1 (8 * w) 8 = y) : (fSym w).eval env = x ^^^ y := by
  simp only [fSym, Sym.eval, BinOp.apply, low_W64, ext_W64]
  show env.load 0 _ 8 ^^^ env.load 1 _ 8 = _
  rw [h0, h1]

end

end

end ProverAsm.Witness.X64.Linear
