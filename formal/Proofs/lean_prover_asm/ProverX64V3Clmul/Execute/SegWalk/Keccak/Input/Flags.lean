module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Env
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Contract
public import ProverX64V3Clmul.Execute.SegRun.WordMove
import Mathlib.Tactic.Ring

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: `keccak_input`'s flags argument

Directives 5684 to 5692 pack the flags argument (`inFlagsS`) from the frame's words `FlagsKept`
names: the op's bytes `1` to `4` (the flags' `odd`, `out_odd`, `val`, `state`) in the low 32 bits.
`keccak_input` reads `odd` (byte `0`) and `val` (byte `2`) of it (`FlagsArg`).

- `flagBytes`: the op's `u32` at `1` holds `odd` at bit `0` and `val` at bit `16`;
- `flags_low`: the packed word's low 32 bits are that `u32`;
- `inFlags_arg`: `FlagsArg` of `inFlagsS` at any cut over the frame.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open LeanVM.Semantics (KeccakFlags)

public section

/-- A word's first `n` bytes, then the next `m`. -/
theorem wordOf_split (d : DataMem) (a : BitVec 64) (n m : Nat) :
    wordOf d a (n + m) = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) m := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
  ring

/-- **A word's low bytes**: the first `n` of its `n + m` bytes hold it modulo `256 ^ n`. -/
theorem wordAt_low {d : DataMem} {a : BitVec 64} {n m v : Nat} (h : WordAt d a (n + m) v) :
    WordAt d a n (v % 256 ^ n) := by
  refine ⟨fun i hi ↦ h.1 i (by omega), ?_⟩
  rw [← h.2, wordOf_split, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (ProverAsm.Runtime.wordOf_lt_pow d a n)]

/-- A one-byte word is below `256`. -/
theorem wordOf_one_lt (d : DataMem) (a : BitVec 64) : wordOf d a 1 < 256 := by
  simpa using ProverAsm.Runtime.wordOf_lt_pow d a 1

/-- **The op's flags `u32`**: its byte `0` is `odd`, its byte `2` is `val`. -/
theorem flagBytes {d : DataMem} {a : BitVec 64} {f : KeccakFlags}
    (h : WalkMem.keccakFlagsFields d (a + 1#64) f) :
    wordOf d (a + BitVec.ofNat 64 1) 4 % 256 = f.odd.toNat ∧
      wordOf d (a + BitVec.ofNat 64 1) 4 / 2 ^ 16 % 256 = f.val.toNat := by
  obtain ⟨h0, -, h2, -⟩ := h
  set b := a + BitVec.ofNat 64 1 with hb
  have e1 := wordOf_split d b 1 3
  have e2 := wordOf_split d (b + BitVec.ofNat 64 1) 1 2
  have e3 := wordOf_split d (b + BitVec.ofNat 64 1 + BitVec.ofNat 64 1) 1 1
  have l0 := wordOf_one_lt d b
  have l1 := wordOf_one_lt d (b + BitVec.ofNat 64 1)
  have l2 := wordOf_one_lt d (b + BitVec.ofNat 64 1 + BitVec.ofNat 64 1)
  have l3 := wordOf_one_lt d (b + BitVec.ofNat 64 1 + BitVec.ofNat 64 1 + BitVec.ofNat 64 1)
  have v0 : wordOf d b 1 = f.odd.toNat := h0.2
  have v2 : wordOf d (b + BitVec.ofNat 64 1 + BitVec.ofNat 64 1) 1 = f.val.toNat := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h2.2
  simp only [Nat.reduceAdd, Nat.pow_one] at e1 e2 e3
  rw [e1, e2, e3]
  constructor <;> omega

/-- **The packed word's low 32 bits**: `fw` plus higher bytes shifted past bit `32`. -/
theorem flags_low {fw b1 b2 pbv : Nat} (hfw : fw < 2 ^ 32) (hb1 : b1 < 256) :
    ((BitVec.ofNat 64 pbv <<< 48 ||| ((BitVec.ofNat 64 b2 <<< 40) |||
      (BitVec.ofNat 64 fw + BitVec.ofNat 64 b1 <<< 32))).toNat % 2 ^ 32 = fw) := by
  have e1 : (BitVec.ofNat 64 fw + BitVec.ofNat 64 b1 <<< 32).toNat = fw + b1 * 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_or, BitVec.toNat_or, Nat.or_mod_two_pow, Nat.or_mod_two_pow, e1,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have z1 : BitVec.toNat (BitVec.ofNat 64 pbv) * 2 ^ 48 % 2 ^ 64 % 2 ^ 32 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by decide)) _)
  have z2 : BitVec.toNat (BitVec.ofNat 64 b2) * 2 ^ 40 % 2 ^ 64 % 2 ^ 32 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by decide)) _)
  rw [z1, z2, Nat.zero_or, Nat.zero_or]
  omega

/-- **The flags argument** from its four loads: the `u32` `fw` whose bytes `0` and `2` are `odd`
and `val`, two bytes below `256`, any high word. -/
theorem inFlags_arg_of [Kraken.Labels] {env : Env} {f : KeccakFlags} {fw b1 b2 pbv : Nat}
    (h1320 : env.load 0 1320 8 = BitVec.ofNat 64 fw) (hfw : fw < 2 ^ 32)
    (hodd : fw % 256 = f.odd.toNat) (hval : fw / 2 ^ 16 % 256 = f.val.toNat)
    (h1084 : env.load 0 1084 1 = BitVec.ofNat 64 b1) (hb1 : b1 < 256)
    (h1088 : env.load 0 1088 1 = BitVec.ofNat 64 b2) (hb2 : b2 < 256)
    (h1328 : env.load 0 1328 8 = BitVec.ofNat 64 pbv) :
    FlagsArg (inFlagsS.eval env) f := by
  have ez : ∀ {o b : Nat}, env.load 0 o 1 = BitVec.ofNat 64 b → b < 256 →
      (Sym.un (.zext .W8) .W32 (.load 0 o 1)).eval env = BitVec.ofNat 64 b := fun {o b} h hb ↦ by
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply (.zext .W8) .W32 (env.load 0 o 1)).toNat = _
    rw [h]
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have e : (inFlagsS.eval env).toNat % 2 ^ 32 = fw := by
    show (BinOp.apply .or .W64 (BinOp.apply .shl .W64 (env.load 0 1328 8) (BitVec.ofNat 64 48))
      (BinOp.apply .or .W64
        (BinOp.apply .shl .W64 ((Sym.un (.zext .W8) .W32 (.load 0 1088 1)).eval env)
          (BitVec.ofNat 64 40))
        (BinOp.apply .add .W64 (env.load 0 1320 8)
          (BinOp.apply .shl .W64 ((Sym.un (.zext .W8) .W32 (.load 0 1084 1)).eval env)
            (BitVec.ofNat 64 32))))).toNat % 2 ^ 32 = _
    rw [ez h1088 hb2, ez h1084 hb1, h1320, h1328]
    simp only [BinOp.apply, low_W64, ext_W64, shiftCount, shiftMask]
    exact flags_low hfw hb1
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_setWidth]
    omega
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
