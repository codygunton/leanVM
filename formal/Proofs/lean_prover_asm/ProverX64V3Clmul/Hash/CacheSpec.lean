module

public import ProverX64V3Clmul.Hash.Cap.Facts
public import ProverX64V3Clmul.Hash.Spec
public import ProverX64V3Clmul.Hash.CacheWalks

/-!
# The cache's `reserve_rehash`, x86v3clmul: the contract

`cache_ok`: the copy's values. `cacheRehash_for`: `RehashSpecFor`'s pre and post for the 16-byte entries
of `(u64, u32)`, each its 16 bytes, the hole left alone, for every run.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

public section

/-- **An entry's `u64` key, at region 5: its `Fold` hash.** -/
theorem hash8_eval [Kraken.Labels] {env : Env} {k : UInt64} {rest : List UInt8}
    (h : BytesAt env.mem0 (env.base 5) (bytes8 k ++ rest)) : (hash8.eval env).toNat = hash64 k := by
  have hl : ((Sym.load 5 0 8).eval env).toNat = k.toNat := by
    show (env.load 5 0 8).toNat = _
    rw [ProverX64V3Clmul.Mle.EqEval.load_eq_wordOf', show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      wordOf_u64 h, toNat_lt64 k.toNat_lt]
  have hK : (foldK.eval env).toNat = 0x9e3779b97f4a7c15 := rfl
  show (BinOp.apply .xor .W64 (BinOp.apply .mulhi .W64 ((Sym.load 5 0 8).eval env) (foldK.eval env))
    (BinOp.apply .mul .W64 ((Sym.load 5 0 8).eval env) (foldK.eval env))).toNat = _
  have hx : ∀ x y : BitVec 64, BinOp.apply .xor .W64 x y = x ^^^ y := fun x y ↦ by
    simp only [BinOp.apply, low_W64, ext_W64]
  have hm : ∀ x y : BitVec 64, BinOp.apply .mul .W64 x y = x * y := fun x y ↦ by
    simp only [BinOp.apply, low_W64, ext_W64]
  rw [hx, hm, BitVec.toNat_xor, ProverX64V3Clmul.HashCap.mulhi_nat, BitVec.toNat_mul, hl, hK, Nat.xor_comm]
  rfl

theorem cache_ok : cache.Ok where
  len k x := by
    have h : (Vector.toList (α := UInt8) (n := 8) x).length = 8 := Vector.length_toList
    show (bytes8 k ++ Vector.toList (α := UInt8) (n := 8) x).length = 16
    rw [List.length_append, h]
    simp [bytes8]
  hash_lt := hash64_lt
  hashE env k x h := hash8_eval h
  k2 := by decide
  e16 := by decide
  e1 := by decide
  e2 := by decide
  mul env x := shl4 _
  mulV x i h := by cases h
  keyA env x y := by
    show BinOp.apply .sub .W64 (env.vars 21) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (x.eval env)
      (UnOp.apply .ctz .W32 (y.eval env))) (BitVec.ofNat 64 4)) = _
    rw [sub64, shl4, add64, ctz32]
    rfl
  offS env := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 31) (BinOp.apply .shl .W64 (env.vars 22)
      (BitVec.ofNat 64 4))) (BitVec.ofNat 64 18446744073709551600) = _
    rw [shl4, add64, and64]
    apply BitVec.eq_of_toNat_eq
    have h := (BitVec.ofNat 64 31 + BitVec.ofNat 64 16 * env.vars 22).isLt
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 18446744073709551600).toNat = 2 ^ 64 - 2 ^ 4 from rfl,
      and_high (s := 4) (k := 64) (by decide) h, BitVec.toNat_add, BitVec.toNat_mul, toNat_lt64 (by decide),
      toNat_lt64 (by decide), BitVec.toNat_ofNat]
    show _ = 16 * ((env.vars 22).toNat + 1) % 2 ^ 64
    have := (env.vars 22).isLt
    omega
  endS env x := by
    show BinOp.apply .sub .W64 (env.vars 21) (BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 4)) = _
    rw [sub64, shl4]
    rfl
  pool := by decide

variable [Host] {k : Nat} {E : RunCfg} {S : Nat}

/-- **The cache's `reserve_rehash`**, the hole left alone. -/
theorem cacheRehash_for {Stp : MachineState → Prop} {B : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code k)
    (hE : E.Ok) (hfc : FallibleFor E Stp (2 * B + 2) E.rt S) (hfree : ∀ σ n, FreeFn E E.rt S σ n) (hmv : MemmoveFn E S) :
    RehashFor E Stp B cache ProverX64V3Clmul.Execute.ExecuteFoldClosure03.entryLabel E.rt (S + 112) :=
  rehash_spec cache_ok cache_walks hp (hp.label (j := 0) rfl) hE hfc hfree hmv

#guard_axioms cacheRehash_for

end

end ProverX64V3Clmul.Hash
