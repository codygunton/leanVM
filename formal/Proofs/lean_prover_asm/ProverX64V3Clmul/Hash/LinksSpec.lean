module

public import ProverX64V3Clmul.Hash.SpecDef
public import ProverX64V3Clmul.Hash.LinksWalks

/-!
# The links' `reserve_rehash`, x86v3clmul: the contract

`links_ok`: the copy's values. `linksRehash_for`: `LinksRehashSpec`'s pre and post with the hole left
alone, for every run.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

public section

/-- `x << 5` is `32 x`. -/
theorem shl5 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 5) = BitVec.ofNat 64 32 * x := by
  have h1 : BinOp.apply .shl .W64 x (BitVec.ofNat 64 5) = x <<< 5 := by
    simp only [BinOp.apply, low_W64, ext_W64, ProverX64V3Clmul.Pool.Fixups.shiftCount_lit (show 5 < 64 by decide)]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq, toNat_lt64 (by decide), Nat.mul_comm]

/-- The entry's bytes: the key, then the header. -/
theorem enc32_len (k : UInt32) (x : Vector UInt8 28) : (enc32 k x).length = 32 := by
  simp [enc32, u32Bytes]

theorem links_ok : links.Ok where
  len := enc32_len
  hash_lt k := foldHash_lt _
  hashE env k x h := hash4_eval h
  k2 := by decide
  e16 := by decide
  e1 := by decide
  e2 := by decide
  mul env x := shl5 _
  mulV x i h := by cases h
  keyA env x y := by
    show BinOp.apply .sub .W64 (env.vars 21) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (x.eval env)
      (UnOp.apply .ctz .W32 (y.eval env))) (BitVec.ofNat 64 5)) = _
    rw [sub64, shl5, add64, ctz32]
    rfl
  offS env := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 47) (BinOp.apply .shl .W64 (env.vars 22)
      (BitVec.ofNat 64 5))) (BitVec.ofNat 64 18446744073709551584) = _
    rw [shl5, add64, and64]
    apply BitVec.eq_of_toNat_eq
    have h := (BitVec.ofNat 64 47 + BitVec.ofNat 64 32 * env.vars 22).isLt
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 18446744073709551584).toNat = 2 ^ 64 - 2 ^ 5 from rfl,
      and_high (s := 5) (k := 64) (by decide) h, BitVec.toNat_add, BitVec.toNat_mul, toNat_lt64 (by decide),
      toNat_lt64 (by decide), BitVec.toNat_ofNat]
    show _ = 32 * ((env.vars 22).toNat + 1) % 2 ^ 64
    have := (env.vars 22).isLt
    omega
  endS env x := by
    show BinOp.apply .sub .W64 (env.vars 21) (BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 5)) = _
    rw [sub64, shl5]
    rfl
  pool := by decide

variable [Host] {k : Nat} {E : RunCfg} {S : Nat}

/-- **The links' `reserve_rehash`** (`LinksRehashSpec`, the hole left alone). -/
theorem linksRehash_for {Stp : MachineState → Prop} {B : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k)
    (hE : E.Ok) (hfc : FallibleFor E Stp (2 * B + 2) E.rt S)
    (hfree : ∀ σ n, FreeFn E E.rt S σ n) (hmv : MemmoveFn E S) : RehashFor E Stp B links linksRehashLabel E.rt (S + 112) :=
  rehash_spec links_ok links_walks hp (hp.label (j := 0) rfl) hE hfc hfree hmv

end

end ProverX64V3Clmul.Hash
