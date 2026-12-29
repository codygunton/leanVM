module

public import Elf.X64.Sym.Smart
public import Elf.X64.Sym.Mem
public import ProverAsm.Model.SipHash

import ProverAsm.Heavy

/-!
# The hint map's `insert`: its SipHash-1-3

`insert` hashes the key inline (`.LBB22_2`, 70 instructions): SipHash-1-3 of `write_u32`, as
`ProverAsm.Model.SipHash.sipHash13_u32` schedules it. `rndS` is one SipRound as the code computes
it, register by register, with the executor's own constructors (`mkBin`), and `sipS` the hash: the
keys' and the key's words in, the four rounds, the last one's output without `v0` (`out_sipRound`).

- `insertHash_eq`: `sipS`'s value is `sipHash13` of the keys and the `u32` key, round by round
  (`eval_rndS`, `ac_rfl` for the order of the code's sums).
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.SipHash
open ProverAsm.Runtime.HashTable (u32Bytes)

@[expose] public section

/-- SipHash's four words as symbolic values. -/
abbrev SymQ := Sym × Sym × Sym × Sym

/-- **One SipRound as the code computes it** (`v0` RDI, `v1` RCX, `v2` RAX, `v3` RDX): `add src,
dst` is `mkBin .add src dst`, `xor src, dst` is `mkBin .xor dst src`. -/
def rndS (s : SymQ) : SymQ :=
  let v0 := mkBin .add .W64 s.2.1 s.1
  let v1 := mkBin .xor .W64 (mkBin .rol .W64 s.2.1 (.lit 13)) v0
  let v2 := mkBin .add .W64 s.2.2.2 s.2.2.1
  let v3 := mkBin .xor .W64 (mkBin .rol .W64 s.2.2.2 (.lit 16)) v2
  let v0' := mkBin .rol .W64 v0 (.lit 32)
  let v2' := mkBin .add .W64 v1 v2
  let v0'' := mkBin .add .W64 v3 v0'
  let v1' := mkBin .xor .W64 (mkBin .rol .W64 v1 (.lit 17)) v2'
  let v3' := mkBin .xor .W64 (mkBin .rol .W64 v3 (.lit 21)) v0''
  (v0'', v1', mkBin .rol .W64 v2' (.lit 32), v3')

/-- The state after the key words: `v3` takes the key and `k1` against the constant pre-xored with
the length byte. -/
def initS (k0 k1 key : Sym) : SymQ :=
  (mkBin .xor .W64 (.lit 8317987319222330741) k0, mkBin .xor .W64 (.lit 7237128888997146477) k1,
    mkBin .xor .W64 (.lit 7816392313619706465) k0,
    mkBin .xor .W64 (mkBin .xor .W64 (.lit 8098989879002948979) key) k1)

/-- The message word `4 << 56 | key`. -/
def msgS (key : Sym) : Sym := mkBin .or .W64 (.lit 288230376151711744) key

/-- The last round's output, without `v0` (instructions 72 to 85). -/
def outS (s : SymQ) : Sym :=
  let v0 := mkBin .add .W64 s.2.1 s.1
  let v2 := mkBin .add .W64 s.2.2.2 s.2.2.1
  let v1 := mkBin .xor .W64 (mkBin .rol .W64 s.2.1 (.lit 13)) v0
  let v3 := mkBin .xor .W64 (mkBin .rol .W64 s.2.2.2 (.lit 16)) v2
  let w := mkBin .add .W64 v1 v2
  mkBin .xor .W64 (mkBin .xor .W64 (mkBin .rol .W64 w (.lit 32))
    (mkBin .xor .W64 (mkBin .rol .W64 v3 (.lit 21)) (mkBin .rol .W64 v1 (.lit 17)))) w

/-- **The hash `insert` computes** of the keys `k0`, `k1` and the key. -/
def sipS (k0 k1 key : Sym) : Sym :=
  let s1 := rndS (initS k0 k1 key)
  let s2 : SymQ := (mkBin .xor .W64 s1.1 (msgS key), s1.2.1, mkBin .xor .W64 s1.2.2.1 (.lit 255),
    s1.2.2.2)
  outS (rndS (rndS s2))

end

/-! ## Its value -/

@[expose] public section
variable [Kraken.Labels] (env : Env)

/-- The value of four words. -/
def evalQ (s : SymQ) : SipState := ⟨s.1.eval env, s.2.1.eval env, s.2.2.1.eval env, s.2.2.2.eval env⟩

omit [Kraken.Labels] in
theorem rol_apply (x : BitVec 64) {j : Nat} (hj : j < 64) :
    BinOp.apply .rol .W64 x (BitVec.ofNat 64 j) = x.rotateLeft j := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 j hj]

/-- **A round's value is `sipRound`'s.** -/
theorem eval_rndS (s : SymQ) : evalQ env (rndS s) = sipRound (evalQ env s) := by
  simp only [rndS, evalQ, sipRound, eval_mkBin, Sym.eval, rol_apply _ (show 13 < 64 by decide),
    rol_apply _ (show 16 < 64 by decide), rol_apply _ (show 17 < 64 by decide),
    rol_apply _ (show 21 < 64 by decide), rol_apply _ (show 32 < 64 by decide)]
  simp only [BinOp.apply, low_W64, ext_W64, SipState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_rfl

theorem evalQ_mk (a b c d : Sym) :
    evalQ env (a, b, c, d) = ⟨a.eval env, b.eval env, c.eval env, d.eval env⟩ := rfl

theorem eval_rndS_v0 (s : SymQ) : (rndS s).1.eval env = (sipRound (evalQ env s)).v0 := by
  rw [← eval_rndS]; rfl
theorem eval_rndS_v1 (s : SymQ) : (rndS s).2.1.eval env = (sipRound (evalQ env s)).v1 := by
  rw [← eval_rndS]; rfl
theorem eval_rndS_v2 (s : SymQ) : (rndS s).2.2.1.eval env = (sipRound (evalQ env s)).v2 := by
  rw [← eval_rndS]; rfl
theorem eval_rndS_v3 (s : SymQ) : (rndS s).2.2.2.eval env = (sipRound (evalQ env s)).v3 := by
  rw [← eval_rndS]; rfl

/-- The last round's output without `v0`. -/
theorem eval_outS (s : SymQ) : (outS s).eval env = (sipRound (evalQ env s)).out := by
  rw [out_sipRound]
  simp only [outS, evalQ, eval_mkBin, Sym.eval, rol_apply _ (show 13 < 64 by decide),
    rol_apply _ (show 16 < 64 by decide), rol_apply _ (show 17 < 64 by decide),
    rol_apply _ (show 21 < 64 by decide), rol_apply _ (show 32 < 64 by decide)]
  simp only [BinOp.apply, low_W64, ext_W64]
  generalize s.1.eval env = a, s.2.1.eval env = b, s.2.2.1.eval env = c, s.2.2.2.eval env = d
  rw [BitVec.add_comm b a, BitVec.add_comm d c]
  generalize b.rotateLeft 13 ^^^ (a + b) = x, d.rotateLeft 16 ^^^ (c + d) = y
  rw [BitVec.add_comm x (c + d)]
  generalize c + d + x = w
  ac_rfl

/-- **`insert`'s hash is SipHash-1-3** of the keys and the `u32` key, round by round. -/
theorem insertHash_eq {k0 k1 key : Sym} (k : UInt32) (hk : key.eval env = BitVec.ofNat 64 k.toNat) :
    (sipS k0 k1 key).eval env = sipHash13 (k0.eval env) (k1.eval env) (u32Bytes k) := by
  rw [sipHash13_u32]
  simp only [sipS, eval_outS, eval_rndS, evalQ_mk, eval_rndS_v0, eval_rndS_v1, eval_rndS_v2,
    eval_rndS_v3, initS, msgS, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64, hk]
  rw [BitVec.xor_comm (8317987319222330741#64), BitVec.xor_comm (7237128888997146477#64),
    BitVec.xor_comm (7816392313619706465#64), BitVec.or_comm (288230376151711744#64)]

end

#guard_axioms insertHash_eq

end ProverX64V3Clmul.Shim.Start.Insert
