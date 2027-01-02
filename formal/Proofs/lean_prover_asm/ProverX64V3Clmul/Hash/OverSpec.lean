module

public import ProverX64V3Clmul.Hash.Spec
public import ProverX64V3Clmul.Hash.OverWalks

/-!
# The overlay's `reserve_rehash`, x86v3clmul: the contract

`over_ok`: the copy's values. `overRehash_for`: `RehashSpecFor`'s pre and post for the 48-byte entries
of `(u32, Over)`, the hole left alone, for every run.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

public section

/-- `48 x`, as the code computes it. -/
theorem mul48_eval [Kraken.Labels] (env : Env) (x : Sym) :
    (mul48 x).eval env = BitVec.ofNat 64 48 * x.eval env := by
  show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (x.eval env) (BinOp.apply .mul .W64 (x.eval env)
    (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) = _
  generalize x.eval env = X
  have h1 : ∀ y : BitVec 64, BinOp.apply .shl .W64 y (BitVec.ofNat 64 4) = y <<< 4 := fun y => by
    simp only [BinOp.apply, low_W64, ext_W64, ProverX64V3Clmul.Pool.Fixups.shiftCount_lit (show 4 < 64 by decide)]
  have h2 : BinOp.apply .mul .W64 X (BitVec.ofNat 64 2) = X * BitVec.ofNat 64 2 := by
    simp only [BinOp.apply, low_W64, ext_W64]
  rw [h1, h2, add64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, Nat.shiftLeft_eq,
    toNat_lt64 (by decide), toNat_lt64 (by decide)]
  omega

theorem neg64 (x : BitVec 64) : UnOp.apply .neg .W64 x = -x := by
  simp only [UnOp.apply, low_W64, ext_W64]

/-- `a + 48 (-x)` is `a - 48 x`. -/
theorem sub48 (a x : BitVec 64) : a + BitVec.ofNat 64 48 * -x = a - BitVec.ofNat 64 48 * x := by
  rw [BitVec.mul_neg, BitVec.sub_eq_add_neg]

/-- `Fold`'s hash reads the key's low 32 bits. -/
theorem foldHash_u32 (k : Nat) : ProverAsm.Model.Segments.foldHash k =
    ProverAsm.Model.Segments.foldHash (UInt32.ofNat k).toNat := by
  unfold ProverAsm.Model.Segments.foldHash
  rw [UInt32.toNat_ofNat', Nat.mod_mod]

theorem over_ok : over.Ok where
  len k x := by
    have h : (Vector.toList (α := UInt8) (n := 44) x).length = 44 := Vector.length_toList
    show (u32Bytes (UInt32.ofNat k) ++ Vector.toList (α := UInt8) (n := 44) x).length = 48
    rw [List.length_append, h]
    simp [u32Bytes]
  hash_lt k := foldHash_lt _
  hashE env k x h := (hash4_eval h).trans (foldHash_u32 k).symm
  k2 := by decide
  e16 := by decide
  e1 := by decide
  e2 := by decide
  mul := mul48_eval
  mulV x i h := by cases h
  keyA env x y := by
    show BinOp.apply .add .W64 (env.vars 21) ((mul48 (.un .neg .W64 (.bin .add .W64 x (.un .ctz .W32 y)))).eval env) = _
    rw [mul48_eval, add64]
    show _ + _ * UnOp.apply .neg .W64 (BinOp.apply .add .W64 (x.eval env) (UnOp.apply .ctz .W32 (y.eval env))) = _
    rw [neg64, add64, ctz32]
    exact sub48 _ _
  offS env := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 63) ((mul48 (v 22)).eval env))
      (BitVec.ofNat 64 18446744073709551600) = _
    rw [mul48_eval, add64, and64, show (v 22).eval env = env.vars 22 from rfl]
    apply BitVec.eq_of_toNat_eq
    have h := (BitVec.ofNat 64 63 + BitVec.ofNat 64 48 * env.vars 22).isLt
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 18446744073709551600).toNat = 2 ^ 64 - 2 ^ 4 from rfl,
      and_high (s := 4) (k := 64) (by decide) h, BitVec.toNat_add, BitVec.toNat_mul, toNat_lt64 (by decide),
      toNat_lt64 (by decide), BitVec.toNat_ofNat]
    show _ = 48 * ((env.vars 22).toNat + 1) % 2 ^ 64
    have := (env.vars 22).isLt
    omega
  endS env x := by
    show BinOp.apply .add .W64 (env.vars 21) ((mul48 (.un .neg .W64 x)).eval env) = _
    rw [mul48_eval, add64, show (Sym.un .neg .W64 x).eval env = UnOp.apply .neg .W64 (x.eval env) from rfl, neg64]
    exact sub48 _ _
  pool := by decide

variable [Host] {k : Nat} {E : RunCfg} {S : Nat}

/-- **The overlay's `reserve_rehash`**, the hole left alone. -/
theorem overRehash_for {Stp : MachineState → Prop} {B : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsOverClosure0.code k)
    (hE : E.Ok) (hfc : FallibleFor E Stp (2 * B + 2) E.rt S)
    (hfree : ∀ σ n, FreeFn E E.rt S σ n) (hmv : MemmoveFn E S) :
    RehashFor E Stp B over ProverX64V3Clmul.Execute.SegmentsOverClosure0.entryLabel E.rt (S + 112) :=
  rehash_spec over_ok over_walks hp (hp.label (j := 0) rfl) hE hfc hfree hmv

end

end ProverX64V3Clmul.Hash
