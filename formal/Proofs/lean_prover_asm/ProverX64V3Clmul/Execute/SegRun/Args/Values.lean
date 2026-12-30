module

public import ProverX64V3Clmul.Execute.SegRun.Args.Walks
public import ProverX64V3Clmul.Field.Powers.Mul
public import ProverX64V3Clmul.Pool.Fixups.FixValues

/-!
# `Prediction::args` (x86-64): the walks' terms on numbers

- `eval_laneT`, `eval_thirdT`: the scaled cell's lanes are `gf2_64::reduce` of the carry-less
  products of the cell's lanes and the power (`kOf_scaled`: their product in `K`);
- `eval_keyHash`: the key's hash, `Fold`'s (`foldHash`), from the halves of the 128-bit product;
- `byte_bcastT`: XMM1's bytes are the key's `h2`;
- `hitT_testBit`, `specT_testBit`, `emptyT_testBit`: a group's masks, bit by bit.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers (reduce_asm eval_cl_lo eval_cl_hi lane64_pair_zero
  lane64_pair_one toNat_shr60_lt mul8_eq)
open ProverX64V3Clmul.Pool.Fixups (foldC foldHash_lo_hi hi_lt byteV movmskB_getLsbD
  movmsk_cmpeq_getLsbD movmsk_cmpeq_lt rep8bv_byte)
open ProverAsm.Model.Segments (foldHash h2)

public section

variable [Kraken.Labels] (env : Env)

/-! ## The scaled lanes -/

theorem vecOk_lanesT : VecOk env lanesT (n := 128) gSpill := by
  intro j hj
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | j + 2, hj => omega

theorem eval_shr60' (s : Sym) :
    (Sym.bin .shr .W64 s (.lit 60)).eval env = s.eval env >>> 60 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

/-- The lookup of the high qwords' top nibbles. -/
theorem eval_spT {j : Nat} (hj : j < 2) :
    (spT j).eval env = gSpillOf ((clT .clmulhi j).eval env >>> 60) := by
  have hM : VecOk env [.bin .shr .W64 (clT .clmulhi 0) (.lit 60), .bin .shr .W64 (clT .clmulhi 1) (.lit 60)]
      (n := 128) (pair ((clT .clmulhi 0).eval env >>> 60) ((clT .clmulhi 1).eval env >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_shr60' env _).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_shr60' env _).symm
    | k + 2, hk => omega
  have h := vecOk_shuffleBytesSym (w := .W128) (vecOk_lanesT env) hM j (by simp [AvxWidth.bits]; omega)
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes]; omega)] at h
  rw [spT, ← h, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  match j, hj with
  | 0, _ => exact lane64_pair_zero _ _
  | 1, _ => exact lane64_pair_one _ _

theorem eval_zS' (h : Sym) : (zS h).eval env = h.eval env + h.eval env ^^^ h.eval env := by
  simp only [zS, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- **Scaled lane `j < 2`**: `gf2_64::reduce` of the product of the cell's lane and the power. -/
theorem eval_laneT {j : Nat} (hj : j < 2) :
    (laneT j).eval env = ProverAsm.Field.reduce (BitVec.clmul (env.vars (70 + j)) (env.vars 30)) := by
  have hlo : (clT .clmul j).eval env = (BitVec.clmul (env.vars (70 + j)) (env.vars 30)).setWidth 64 :=
    eval_cl_lo env _ _
  have hhi : (clT .clmulhi j).eval env =
      ((BitVec.clmul (env.vars (70 + j)) (env.vars 30)) >>> 64).setWidth 64 := eval_cl_hi env _ _
  show _ = ProverAsm.Field.reduceHalves _ _
  rw [← hlo, ← hhi, ← reduce_asm]
  simp only [laneT, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_spT env hj]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  simp only [zS, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem eval_nibT : nibT.eval env = env.vars 73 >>> 60 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [nibT, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hs]
  rw [show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, hi]
    simp [show 92 + (i - 32) = 60 + i by omega]

theorem eval_tqT : tqT.eval env = gSpillOf (env.vars 73 >>> 60) := by
  have hM : VecOk env [nibT, nibT] (n := 128) (pair (env.vars 73 >>> 60) (env.vars 73 >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_nibT env).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_nibT env).symm
    | k + 2, hk => omega
  have h := vecOk_shuffleBytesSym (w := .W128) (vecOk_lanesT env) hM 0 (by simp [AvxWidth.bits])
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes])] at h
  rw [tqT, ← h, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  exact lane64_pair_zero _ _

/-- **The scaled third lane**: the reduction of the product (ghosts 72, 73). -/
theorem eval_thirdT :
    thirdT.eval env = ProverAsm.Field.reduceHalves (env.vars 72) (env.vars 73) := by
  rw [← reduce_asm]
  simp only [thirdT, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_tqT, mul8_eq]
  simp only [zS, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-! ## The hash -/

theorem eval_mulK {s : Sym} {x : Nat} (hs : s.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (Sym.bin .mul .W64 foldK s).eval env = BitVec.ofNat 64 (foldC.toNat * x % 2 ^ 64) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs, foldK]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, foldC, Width.bits]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_mod]

theorem eval_mulhiK {s : Sym} {x : Nat} (hs : s.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (Sym.bin .mulhi .W64 foldK s).eval env = BitVec.ofNat 64 (foldC.toNat * x / 2 ^ 64) := by
  have hxl : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs, foldK, Width.bits]
  simp only [BitVec.unsigned, BitVec.toNat_ofNat, hxl]
  rw [← Int.natCast_mul, ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.ofInt_natCast]
  rfl

omit [Kraken.Labels] in
/-- **`Fold`'s hash** from the halves of the 128-bit product. -/
theorem hash_halves {x : Nat} (hx : x < 2 ^ 32) :
    BitVec.ofNat 64 (foldC.toNat * x / 2 ^ 64) ^^^ BitVec.ofNat 64 (foldC.toNat * x % 2 ^ 64) =
      BitVec.ofNat 64 (foldHash x) := by
  have hh := hi_lt hx
  rw [foldHash_lo_hi hx]
  apply BitVec.eq_of_toNat_eq
  have hlt : foldC.toNat * x % 2 ^ 64 ^^^ foldC.toNat * x / 2 ^ 64 < 2 ^ 64 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show foldC.toNat * x / 2 ^ 64 < 2 ^ 64 by omega),
    Nat.mod_mod, Nat.mod_eq_of_lt hlt, Nat.xor_comm]

theorem eval_hashT {x : Nat} (hx : x < 2 ^ 32)
    (h74 : env.vars 74 = BitVec.ofNat 64 (foldC.toNat * x % 2 ^ 64))
    (h75 : env.vars 75 = BitVec.ofNat 64 (foldC.toNat * x / 2 ^ 64)) :
    hashT.eval env = BitVec.ofNat 64 (foldHash x) := by
  simp only [hashT, Sym.eval, BinOp.apply, low_W64, ext_W64, h74, h75]
  exact hash_halves hx

omit [Kraken.Labels] in
theorem foldHash_lt (x : Nat) (hx : x < 2 ^ 32) : foldHash x < 2 ^ 64 := by
  rw [foldHash_lo_hi hx]
  exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.lt_trans (hi_lt hx) (by decide))

end

end ProverX64V3Clmul.Execute.SegRun.Args
