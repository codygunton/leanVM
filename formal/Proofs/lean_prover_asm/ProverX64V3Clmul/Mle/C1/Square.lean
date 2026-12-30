module

public import ProverX64V3Clmul.Mle.C1.SquareStatement
public import ProverX64V3Clmul.Mle.C1.Scalar
public import ProverX64V3Clmul.Pool.GPowers.SeedModel
public import ProverAsm.FieldLanes64.Tactic
public import ProverAsm.Runtime.LibcWitness.Steps
public import Elf.X64.Sym.VecMem

/-!
# C1.02, the scalar square of the prover

`c102ScalarSquare`: `C102ScalarSquare`. `quad_spec` runs the 61 directives by Kraken's semantics; the limbs that they leave are the interleaved squares of the seeds' model (`GPowers.sqAsm`), and `toE_square` gives the field's square.
-/

namespace ProverX64V3Clmul.Mle.C1

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqE ProverAsm.FieldLanes64.SeqEBase
  ProverAsm.FieldLanes64.Tactic Deployment.C1
open NativeRustcX64
open ProverX64V3Clmul.Mle.EqEval (get_xmm lane_get_xmm regs_get_low)

public section

theorem imm_32 : ((Int64.toBitVec 32).take 8).toNat = 32 := rfl
theorem imm_61 : ((Int64.toBitVec 61).take 8).toNat = 61 := rfl
theorem imm_60' : ((Int64.toBitVec 60).take 8).toNat = 60 := rfl
theorem imm_4 : ((Int64.toBitVec 4).take 8).toNat = 4 := rfl

theorem take_32_8 : (BitVec.take (32 : BitVec 64) 8).toNat = 32 := rfl
theorem take_61_8 : (BitVec.take (61 : BitVec 64) 8).toNat = 61 := rfl
theorem take_4_8 : (BitVec.take (4 : BitVec 64) 8).toNat = 4 := rfl

open ProverX64V3Clmul.Pool.GPowers (sqAsm sqV pdep_eq sqAsm_eq sqAsm_eq_reduceHalves mul8_eq add_self_eq)

theorem even_lit : (6148914691236517205 : BitVec 64) = evenBits := rfl

theorem ushr (x : BitVec 64) (n : Nat) : BitVec.ushiftRight x n = x >>> n := rfl

theorem noOdd (x : BitVec 64) :
    ∀ j, j % 2 = 1 → (BitVec.pdep x evenBits).getLsbD j = false := fun j hj => by
  rw [pdep_eq, getLsbD_pdep_evenBits]
  simp [hj]

/-- The assembly's square of an `xor` of two spreads. -/
theorem sqAsm_xor (b c : BitVec 64) :
    sqAsm (BitVec.pdep b evenBits ^^^ BitVec.pdep c evenBits)
      (BitVec.pdep (b >>> 32) evenBits ^^^ BitVec.pdep (c >>> 32) evenBits) =
      square64 b ^^^ square64 c := by
  rw [← sqAsm_eq b, ← sqAsm_eq c]
  have no : ∀ j, j % 2 = 1 →
      (BitVec.pdep (b >>> 32) evenBits ^^^ BitVec.pdep (c >>> 32) evenBits).getLsbD j = false :=
    fun j hj => by rw [BitVec.getLsbD_xor, noOdd _ j hj, noOdd _ j hj]; rfl
  rw [sqAsm_eq_reduceHalves no, sqAsm_eq_reduceHalves (noOdd _), sqAsm_eq_reduceHalves (noOdd _)]
  simp only [ProverAsm.Field.reduceHalves, BitVec.ushiftRight_xor_distrib,
    BitVec.shiftLeft_xor_distrib]
  ac_rfl

theorem sq_c0 (a b c : BitVec 64) : (square ⟨a, b, c⟩).c0 = square64 a := rfl
theorem sq_c1 (a b c : BitVec 64) : (square ⟨a, b, c⟩).c1 = square64 c := rfl
theorem sq_c2 (a b c : BitVec 64) : (square ⟨a, b, c⟩).c2 = square64 b ^^^ square64 c :=
  reduce_xor _ _

theorem quad_length : quadSquare.length = 61 := by decide

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- `quadSquare` on three limbs in the stack's frame: RSI, RDI and RCX hold the square's limbs. -/
theorem quad_spec [Kraken.Labels] (n : Fin 61 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (i0 i1 i2 iv : Int)
    (hl0 : Mem.loadInt s.dmem (s.regs.get64 .rsp + (1680 : BitVec 64)) 8 = some i0)
    (hl1 : Mem.loadInt s.dmem (s.regs.get64 .rsp + (1688 : BitVec 64)) 8 = some i1)
    (hl2 : Mem.loadInt s.dmem (s.regs.get64 .rsp + (1696 : BitVec 64)) 8 = some i2)
    (hv : Mem.loadInt s.dmem (s.regs.get64 .rsp + (1680 : BitVec 64)) 16 = some iv)
    (hal : isAligned 16 (s.regs.get64 .rsp + (1680 : BitVec 64)) = true)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      regs.get64 .rsi = (square ⟨BitVec.ofInt 64 i0, BitVec.ofInt 64 i1, BitVec.ofInt 64 i2⟩).c0 →
      regs.get64 .rdi = (square ⟨BitVec.ofInt 64 i0, BitVec.ofInt 64 i1, BitVec.ofInt 64 i2⟩).c1 →
      regs.get64 .rcx = (square ⟨BitVec.ofInt 64 i0, BitVec.ofInt 64 i1, BitVec.ofInt 64 i2⟩).c2 →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk quadSquare (List.ofFn n)) s pc ret).All post := by
  simp only [quadSquare, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
    List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  simp only [Reg64s.get64] at hl0 hl1 hl2 hv hal
  field_loop (fail) (field_step_e [hl0, hl1, hl2, hv, hal, ShiftCountExpr.interpMasked, ShiftCountExpr.interp, imm_32, imm_61, imm_60', imm_4, take_32_8, take_61_8, take_4_8, take_60_8,
    Nat.reduceAnd, Nat.reduceBEq, Nat.reduceLT,
    Nat.reduceSub])
  rw [Directives.interp]
  refine hpost _ _ _ ?_ ?_ ?_
  · simp only [Reg64s.get64, sq_c0]
    refine Eq.trans ?_ (sqAsm_eq _)
    rw [even_lit]
    simp only [sqAsm, sqV, mul8_eq, add_self_eq, ushr]
    all_goals ac_rfl
  · simp only [Reg64s.get64, sq_c1]
    refine Eq.trans ?_ (sqAsm_eq _)
    rw [even_lit]
    simp only [sqAsm, sqV, mul8_eq, add_self_eq, ushr]
    all_goals ac_rfl
  · simp only [Reg64s.get64, sq_c2]
    refine Eq.trans ?_ (sqAsm_xor _ _)
    rw [even_lit]
    simp only [sqAsm, sqV, mul8_eq, add_self_eq, ushr]
    all_goals ac_rfl

/-- The address `rsp + a + b` as `rsp + (a + b)`. -/
theorem addr_add' (r : BitVec 64) (a b c : BitVec 64) (h : a + b = c) : r + a + b = r + c := by
  rw [BitVec.add_assoc, h]

/-- **The scalar square**, on the placed `quadSquare`. -/
theorem c102ScalarSquare [Host] : C102ScalarSquare := by
  intro k i m a hp hi p hnw hp16 w0 w1 w2
  obtain ⟨i0, hl0, hc0⟩ := ProverAsm.Runtime.LibcWitness.loadInt_word (a := p) (v := a.c0) w0
  obtain ⟨i1, hl1, hc1⟩ := ProverAsm.Runtime.LibcWitness.loadInt_word (a := p + 8#64) (v := a.c1) w1
  obtain ⟨i2, hl2, hc2⟩ := ProverAsm.Runtime.LibcWitness.loadInt_word (a := p + 16#64) (v := a.c2) w2
  have e0 : p = m.regs.get64 .rsp + (1680 : BitVec 64) := rfl
  have e1 : p + 8#64 = m.regs.get64 .rsp + (1688 : BitVec 64) := addr_add' _ _ _ _ (by decide)
  have e2 : p + 16#64 = m.regs.get64 .rsp + (1696 : BitVec 64) := addr_add' _ _ _ _ (by decide)
  rw [e1] at hl1
  rw [e2] at hl2
  rw [e0] at hl0
  have hv : Mem.loadInt m.dmem (m.regs.get64 .rsp + (1680 : BitVec 64)) 16 = some (i0 + 256 ^ 8 * i1) :=
    NativeRustcX64.Sym.loadInt_append hl0 (by
      rw [addr_add' _ _ _ _ (by decide : (1680 : BitVec 64) + BitVec.ofNat 64 8 = 1688)]
      exact hl1)
  have hal : isAligned 16 (m.regs.get64 .rsp + (1680 : BitVec 64)) = true := by
    have h : (m.regs.get64 .rsp + (1680 : BitVec 64)).toNat % 16 = 0 := hp16
    unfold isAligned
    rw [h]
    rfl
  have hk : quadSquare.IsInfixAt Host.prog (k + i) :=
    hi.trans_of hp.1 (List.ne_nil_of_length_pos (by rw [quad_length]; decide)) rfl
  refine eventually_of_directives hk ?_
  rw [quad_length, sizesFrom_eq_ofFn]
  have hfold := foldl_sizesFrom hk
  rw [quad_length, sizesFrom_eq_ofFn] at hfold
  refine quad_spec _ m _ _ _ i0 i1 i2 _ hl0 hl1 hl2 hv hal fun regs z sf h1 h2 h3 => ?_
  simp only [Kraken.Effects.All]
  rw [hfold]
  refine ⟨rfl, trivial, ?_⟩
  rw [hc0, hc1, hc2] at h1 h2 h3
  show (F192.mk (regs.get64 .rsi) (regs.get64 .rdi) (regs.get64 .rcx)).toE = _
  rw [h1, h2, h3]
  exact toE_square a

end

end ProverX64V3Clmul.Mle.C1
