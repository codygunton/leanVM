module

public import ProverX64V3Clmul.Whir.RunReplica.Checks

/-!
# `run_replica`: the word that the product's loop stores

- `pM_eval`: it is the word of the lower half, plus the sum of the two halves' words times the twiddle.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Field.Lanes (rp red pl ph spill tabV4 red_asm)

public section

variable [Kraken.Labels] {env : Env}

theorem shM_eval {l : Nat} (hl : l < 4) : (shM l).eval env = spill ((hiM l).eval env >>> 60) := by
  have e : ∀ j < 4, (vlaneAt ((List.range 4).map fun l ↦ shr60 (hiM l)) j).eval env = (hiM j).eval env >>> 60 := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> exact shr60_eval _
  rw [shM, shuf_at4 (fun j hj ↦ by rw [e j hj]; exact nib_lt _) hl, e l hl]

theorem pM_eval {l : Nat} (hl : l < 4) {a b t : BitVec 64} (ha : (Sym.load 15 (8 * l) 8).eval env = a) (hb : (Sym.load 16 (8 * l) 8).eval env = b)
    (ht : env.vars 78 = t) : (pM l).eval env = rp (a ^^^ b) t ^^^ b := by
  have hs : (sM l).eval env = b ^^^ a := by
    show BinOp.apply .xor .W64 _ _ = _
    rw [xor64, ha, hb]
  have h1 : (loM l).eval env = pl (b ^^^ a) t := by
    show BinOp.apply .clmul .W64 _ (env.vars 78) = _
    rw [clmul64, hs, ht]
  have h2 : (hiM l).eval env = ph (b ^^^ a) t := by
    show BinOp.apply .clmulhi .W64 _ (env.vars 78) = _
    rw [clmulhi64, hs, ht]
  have h3 := shM_eval (env := env) hl
  rw [h2] at h3
  show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 ((loM l).eval env) ((shM l).eval env)) (BinOp.apply .shl .W64
    (BinOp.apply .xor .W64 (BinOp.apply .add .W64 ((hiM l).eval env) ((hiM l).eval env)) ((hiM l).eval env)) (BitVec.ofNat 64 3)))
    (BinOp.apply .xor .W64 ((Sym.load 16 (8 * l) 8).eval env) (BinOp.apply .xor .W64 (BinOp.apply .add .W64 ((hiM l).eval env) ((hiM l).eval env))
      ((hiM l).eval env))) = _
  rw [h1, h2, h3, hb]
  simp only [xor64, add64, shl64 _ (show 3 < 64 by decide)]
  rw [show rp (a ^^^ b) t = red (pl (b ^^^ a) t) (ph (b ^^^ a) t) by rw [BitVec.xor_comm a b], red_asm]
  ac_rfl

end

end ProverX64V3Clmul.Whir.RunReplica
