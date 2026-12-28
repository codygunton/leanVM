module

public import ProverX64V3Clmul.DropGlue.Segment
public import ProverX64V3Clmul.Execute.SegRun.CursorVal
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith

/-!
# `segments::run`'s part a2 (x86-64): the frame and `next_free` of two starts

`start_of(run)`'s frame and `next_free` are one word (ghost 317), read byte by byte from the `Run`'s words 225 and 226
(`runS_eval`). `p.start(k)`'s are the lanes of `at2`'s word 210 plus the step's word 218 times `k - 2`
(`startKS_eval`). `start_cond`: the test of the two words.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (eq64)

@[expose] public section

/-- Two `u32`s in a word. -/
def pair32 (a b : Nat) : BitVec 64 := BitVec.ofNat 64 (a + 2 ^ 32 * b)

/-- `k - 2` in both lanes. -/
def dupS : Sym := .bin .or .W64 (.un .trunc .W32 k2S) (.bin .shl .W64 (.un .trunc .W32 k2S) (.lit 32))

/-- The lanes of the step (218) times `k - 2` (`vpmulld`). -/
def stepS : Sym :=
  .bin .or .W64 (.bin .mul .W32 (.un .trunc .W32 (.var 218)) (.un .trunc .W32 dupS))
    (.bin .shl .W64 (.bin .mul .W32 (.bin .shr .W64 (.var 218) (.lit 32)) (.bin .shr .W64 dupS (.lit 32))) (.lit 32))

/-- **`p.start(k)`'s frame and `next_free`** (`vpaddd`). -/
def startKS : Sym :=
  .bin .or .W64 (.bin .add .W32 (.un .trunc .W32 stepS) (.un .trunc .W32 (.var 210)))
    (.bin .shl .W64 (.bin .add .W32 (.bin .shr .W64 stepS (.lit 32)) (.bin .shr .W64 (.var 210) (.lit 32))) (.lit 32))

/-- Byte `t` of ghost `j`, below the bytes `x`. -/
def byS (j t : Nat) (x : Sym) : Sym := .bin .add .W64 (.un (.bytes t 1) .W64 (.var j)) (.bin .shl .W64 x (.lit 8))

/-- **`start_of(run)`'s frame and `next_free`**, the 8 bytes at the `Run`'s `276`. -/
def runS : Sym :=
  byS 225 4 (byS 225 5 (byS 225 6 (byS 225 7 (byS 226 0 (byS 226 1 (byS 226 2 (.un (.bytes 3 1) .W64 (.var 226))))))))

end

public section

/-! ## Lanes -/

theorem pair_toNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (pair32 a b).toNat = a + 2 ^ 32 * b := by
  rw [pair32, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem pair_inj {a b a' b' : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (ha' : a' < 2 ^ 32) (hb' : b' < 2 ^ 32) :
    pair32 a b = pair32 a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [pair_toNat ha hb, pair_toNat ha' hb'] at h'
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem trunc_pair {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    UnOp.apply .trunc .W32 (pair32 a b) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, pair_toNat ha hb]
  omega

theorem trunc_small {a : Nat} (ha : a < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

theorem shr_pair {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BinOp.apply .shr .W64 (pair32 a b) (BitVec.ofNat 64 32) = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have h32 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h32]
  show ((pair32 a b) >>> 32).toNat = _
  rw [BitVec.toNat_ushiftRight, pair_toNat ha hb, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

theorem or_pair {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BinOp.apply .or .W64 (BitVec.ofNat 64 a) (BinOp.apply .shl .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 32)) =
      pair32 a b := by
  rw [DropGlue.Seg.shl_apply (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_or, pair_toNat ha hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt ha, Nat.add_comm]

theorem mul32 {a b : Nat} (h : a * b < 2 ^ 32) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BinOp.apply .mul .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h]

theorem add32 {a b : Nat} (h : a + b < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

variable [Kraken.Labels] {E : Env}

/-- **`p.start(k)`'s frame and `next_free`** in the ghosts of 1339: `at2`'s `fp`, `nf` and the steps `ds`, `dn`. -/
theorem startKS_eval {fp nf ds dn k : Nat} (h210 : E.vars 210 = pair32 fp nf) (h218 : E.vars 218 = pair32 ds dn)
    (hk : E.vars 220 = BitVec.ofNat 64 k) (k2 : 2 ≤ k) (hk' : k < 2 ^ 32) (h1 : ds < 2 ^ 32) (h2 : dn < 2 ^ 32)
    (h3 : fp + (k - 2) * ds < 2 ^ 32) (h4 : nf + (k - 2) * dn < 2 ^ 32) :
    startKS.eval E = pair32 (fp + (k - 2) * ds) (nf + (k - 2) * dn) := by
  have h3' : ds * (k - 2) < 2 ^ 32 := by rw [Nat.mul_comm]; omega
  have h4' : dn * (k - 2) < 2 ^ 32 := by rw [Nat.mul_comm]; omega
  have hf : fp < 2 ^ 32 := by omega
  have hn : nf < 2 ^ 32 := by omega
  have hq : k - 2 < 2 ^ 32 := by omega
  have ek : k2S.eval E = BitVec.ofNat 64 (k - 2) := by
    show BinOp.apply .add .W64 (E.vars 220) (BitVec.ofNat 64 18446744073709551614) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hk]
    exact sub2_val k2
  have ed : dupS.eval E = pair32 (k - 2) (k - 2) := by
    show BinOp.apply .or .W64 (UnOp.apply .trunc .W32 (k2S.eval E)) (BinOp.apply .shl .W64
      (UnOp.apply .trunc .W32 (k2S.eval E)) (BitVec.ofNat 64 32)) = _
    rw [ek, trunc_small hq, or_pair hq hq]
  have es : stepS.eval E = pair32 (ds * (k - 2)) (dn * (k - 2)) := by
    show BinOp.apply .or .W64 (BinOp.apply .mul .W32 (UnOp.apply .trunc .W32 (E.vars 218)) (UnOp.apply .trunc .W32
      (dupS.eval E))) (BinOp.apply .shl .W64 (BinOp.apply .mul .W32 (BinOp.apply .shr .W64 (E.vars 218) (BitVec.ofNat 64 32))
        (BinOp.apply .shr .W64 (dupS.eval E) (BitVec.ofNat 64 32))) (BitVec.ofNat 64 32)) = _
    rw [ed, h218, trunc_pair h1 h2, trunc_pair hq hq, shr_pair h1 h2, shr_pair hq hq, mul32 h3' h1 hq, mul32 h4' h2 hq,
      or_pair h3' h4']
  show BinOp.apply .or .W64 (BinOp.apply .add .W32 (UnOp.apply .trunc .W32 (stepS.eval E)) (UnOp.apply .trunc .W32
    (E.vars 210))) (BinOp.apply .shl .W64 (BinOp.apply .add .W32 (BinOp.apply .shr .W64 (stepS.eval E) (BitVec.ofNat 64 32))
      (BinOp.apply .shr .W64 (E.vars 210) (BitVec.ofNat 64 32))) (BitVec.ofNat 64 32)) = _
  rw [es, h210, trunc_pair h3' h4', trunc_pair hf hn, shr_pair h3' h4', shr_pair hf hn, Nat.mul_comm (k - 2),
    Nat.mul_comm (k - 2), Nat.add_comm fp, Nat.add_comm nf, add32 (by rw [Nat.mul_comm]; omega),
    add32 (by rw [Nat.mul_comm]; omega), or_pair (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm]; omega)]

/-- A byte below others. -/
theorem byS_eval {j t y v : Nat} {x : Sym} (hj : (E.vars j).toNat = v) (hx : x.eval E = BitVec.ofNat 64 y) :
    (byS j t x).eval E = BitVec.ofNat 64 (v / 2 ^ (8 * t) % 2 ^ (8 * 1) + 2 ^ 8 * y) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 ((E.vars j).toNat / 2 ^ (8 * t) % 2 ^ (8 * 1)))
    (BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 8)) = _
  rw [hj, hx, DropGlue.Seg.shl_apply (by decide), DropGlue.Seg.add_apply]

/-- **`start_of(run)`'s frame and `next_free`** in the ghosts of 1134. -/
theorem runS_eval {pc fp nf y : Nat} (h225 : E.vars 225 = pair32 pc fp) (h226 : E.vars 226 = pair32 nf y)
    (h1 : pc < 2 ^ 32) (h2 : fp < 2 ^ 32) (h3 : nf < 2 ^ 32) (h4 : y < 2 ^ 32) : runS.eval E = pair32 fp nf := by
  have e1 : (E.vars 225).toNat = pc + 2 ^ 32 * fp := by rw [h225, pair_toNat h1 h2]
  have e2 : (E.vars 226).toNat = nf + 2 ^ 32 * y := by rw [h226, pair_toNat h3 h4]
  have e0 : (Sym.un (.bytes 3 1) .W64 (.var 226)).eval E =
      BitVec.ofNat 64 ((nf + 2 ^ 32 * y) / 2 ^ (8 * 3) % 2 ^ (8 * 1)) := by
    rw [← e2]
    rfl
  rw [runS, byS_eval e1 (byS_eval e1 (byS_eval e1 (byS_eval e1 (byS_eval e2 (byS_eval e2 (byS_eval e2 e0)))))), pair32]
  refine congrArg (BitVec.ofNat 64) ?_
  omega

/-- **The test of the two starts' words** (1339). -/
theorem start_cond {f f' n n' : Nat} {c : Bool} (h : E.vars 317 = pair32 f n) (h' : startKS.eval E = pair32 f' n')
    (h1 : f < 2 ^ 32) (h2 : n < 2 ^ 32) (h3 : f' < 2 ^ 32) (h4 : n' < 2 ^ 32)
    (hc : (SBool.not (.cmp .eq .W64 (.var 317) startKS)).eval E = c) : (f = f' ∧ n = n') ↔ c = false := by
  have e : (SBool.not (.cmp .eq .W64 (.var 317) startKS)).eval E = !(E.vars 317 == startKS.eval E) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval]
  rw [← hc, e, h, h', Bool.not_eq_false', beq_iff_eq, pair_inj h1 h2 h3 h4]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
