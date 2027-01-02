module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Prods
public import ProverAsm.Model.KeccakGkr.Callees.Basic

/-!
# `to_poly`'s byte tables in a walk (x86-64)

The code adds `PowerBasis::to_poly`'s 24 table entries, entry `v` of byte `j` at `6144 j + 24 v` of the tables, the bytes read from the element's
three words. `tpS e r t n`: the sum of word `t` of the first `n` entries, the element's words the values `e`, the tables region `r`;
`tpS_val`: all 24 entries give `to_poly`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (zext8_toNat tri_toNat)

@[expose] public section

/-- Byte `j` of the element with words `e`. -/
def tpZ (e : Nat → Sym) (j : Nat) : Sym := .un (.zext .W8) .W32 (.bin .shr .W64 (e (j / 8)) (.lit (8 * (j % 8))))

/-- Three times it, the entry's index in words. -/
def tpI (e : Nat → Sym) (j : Nat) : Sym := .bin .add .W64 (tpZ e j) (.bin .mul .W64 (tpZ e j) (.lit 2))

/-- Word `t` of the entry of byte `j`. -/
def tpL (e : Nat → Sym) (r t j : Nat) : Sym := .loadx r (6144 * j + 8 * t) (.bin .mul .W64 (tpI e j) (.lit 8)) 8

/-- The sum of the first `n` entries. -/
def tpS (e : Nat → Sym) (r t : Nat) : Nat → Sym
  | 0 => .lit 0
  | n + 1 => .bin .xor .W64 (tpS e r t n) (tpL e r t n)

end

public section

variable [Kraken.Labels] {env : Env} {e : Nat → Sym} {x : ProverAsm.FieldE.F192}

theorem tpZ_val (hv : ∀ t < 3, (e t).eval env = toLimbs x t) {j : Nat} (hj : j < 24) :
    ((tpZ e j).eval env).toNat = (toLimbs x (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff := by
  show ((UnOp.zext .W8).apply .W32 (BinOp.apply .shr .W64 ((e (j / 8)).eval env) (BitVec.ofNat 64 (8 * (j % 8))))).toNat = _
  have hc : shiftCount .W64 (BitVec.ofNat 64 (8 * (j % 8))) = 8 * (j % 8) :=
    (by decide : ∀ j < 24, shiftCount .W64 (BitVec.ofNat 64 (8 * (j % 8))) = 8 * (j % 8)) j hj
  have hs : ∀ x : BitVec 64, BinOp.apply .shr .W64 x (BitVec.ofNat 64 (8 * (j % 8))) = x >>> (8 * (j % 8)) := fun x ↦ by
    simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, hc]
    rfl
  rw [zext8_toNat, hv _ (by omega), hs]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm

theorem tpI_lt (hv : ∀ t < 3, (e t).eval env = toLimbs x t) {j : Nat} (hj : j < 24) : ((tpI e j).eval env).toNat < 766 := by
  have hz := tpZ_val hv hj
  have hb : (toLimbs x (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have := (tri_toNat (a := (tpZ e j).eval env) (by rw [hz]; exact hb)).1
  show (BinOp.apply .add .W64 ((tpZ e j).eval env) (BinOp.apply .mul .W64 ((tpZ e j).eval env) (BitVec.ofNat 64 2))).toNat < 766
  rw [this, hz]; omega

/-- **The sum of the 24 entries is `to_poly`'s.** -/
theorem tpS_val {r : Nat} {tb : ℕ → ℕ → Limbs} (hv : ∀ t < 3, (e t).eval env = toLimbs x t)
    (ht : ∀ k < 24, ∀ b < 256, ∀ t < 3, env.load r (6144 * k + 24 * b + 8 * t) 8 = tb k b t) :
    ∀ t < 3, (tpS e r t 24).eval env = PowerBasis.toPoly tb x t := by
  have key : ∀ t < 3, ∀ n ≤ 24, (tpS e r t n).eval env = ((List.range n).foldl (fun p k ↦
      xorL p (tb k (((toLimbs x (k / 8)) >>> (8 * (k % 8))).toNat &&& 0xff))) fun _ ↦ 0#64) t := by
    intro t ht3 n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro hn
      have hz := tpZ_val hv (j := n) (by omega)
      have hb256 : (toLimbs x (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
      have hidx : ((Sym.bin .mul .W64 (tpI e n) (.lit 8)).eval env).toNat =
          24 * ((toLimbs x (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff) := by
        rw [← hz]; exact (tri_toNat (by rw [hz]; exact hb256)).2
      have hl : (tpL e r t n).eval env = tb n ((toLimbs x (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff) t := by
        show env.load r (6144 * n + 8 * t + ((Sym.bin .mul .W64 (tpI e n) (.lit 8)).eval env).toNat) 8 = _
        rw [hidx, show 6144 * n + 8 * t + 24 * ((toLimbs x (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff) =
          6144 * n + 24 * ((toLimbs x (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff) + 8 * t by omega]
        exact ht n (by omega) _ hb256 t ht3
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, xorL, ← ih (by omega), ← hl]
      rfl
  exact fun t ht3 ↦ key t ht3 24 (Nat.le_refl _)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
