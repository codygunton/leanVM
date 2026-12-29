module

public import ProverX64V3Clmul.Mle.C1.FusedSquareStatement
public import ProverX64V3Clmul.Mle.C1.Square
public import ProverX64V3Clmul.Mle.C1.FusedSquareUnique

/-!
# C1.02, the fused scalar square of the prover

`c102FusedSquare`: `C102FusedSquare`.
-/

namespace ProverX64V3Clmul.Mle.C1

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqE ProverAsm.FieldLanes64.SeqEBase
  ProverAsm.FieldLanes64.Tactic Deployment.C1
open NativeRustcX64
open ProverX64V3Clmul.Mle.EqEval (get_xmm lane_get_xmm regs_get_low)
open ProverX64V3Clmul.Pool.GPowers (sqAsm sqV pdep_eq sqAsm_eq sqAsm_eq_reduceHalves mul8_eq add_self_eq)

public section

/-- The 64 instructions between the anchors of the fused square, as `prove_layer` has them. -/
def fusedProg : Program := ⸨prog|
  movabsq $6148914691236517205, %r11
  pdepq %r11, %r8, %rdx
  movq %r8, %r10
  movq %rax, %rsi
  shrq $32, %rsi
  pdepq %r11, %rsi, %rdi
  movq %rdi, %r9
  shrq $61, %r9
  movq %rdi, %rsi
  shrq $60, %rsi
  orq %r9, %rsi
  xorq %rdi, %rsi
  movq %rsi, %r9
  shlq $4, %r9
  xorq %r8, %r9
  xorq %rcx, %r8
  vmovq %r8, %xmm1
  vmovq %rax, %xmm2
  movq %r11, %r12
  pdepq %r11, %rcx, %r11
  movq %rcx, %r8
  shrq $32, %r8
  pdepq %r12, %r8, %r14
  shrq $32, %r10
  pdepq %r12, %r10, %r10
  movq %r14, %r12
  shrq $61, %r12
  movq %r14, %r8
  shrq $60, %r8
  orq %r12, %r8
  xorq %r14, %r8
  leaq (%r8,%r8), %r14
  xorq %r11, %r14
  leaq (,%r8,8), %r11
  movq %r8, %r12
  shlq $4, %r12
  xorq %r11, %r12
  xorq %r14, %r12
  leaq (%rsi,%rsi), %r11
  leaq (,%rsi,8), %r14
  xorq %r14, %r11
  xorq %rdi, %r10
  movq %r10, %r14
  shrq $61, %r14
  movq %r10, %rdi
  shrq $60, %rdi
  orq %r14, %rdi
  movabsq $6148914691236517205, %r14
  pdepq %r14, %rax, %r14
  xorq %r14, %rdx
  xorq %r10, %rdi
  leaq (%rdi,%rdi), %r10
  xorq %rdx, %r10
  leaq (,%rdi,8), %rdx
  xorq %rdi, %rax
  shlq $4, %rdi
  xorq %rdx, %rdi
  xorq %r10, %rdi
  xorq %rcx, %r8
  xorq %r12, %r8
  xorq %r11, %r9
  xorq %r14, %rsi
  xorq %r9, %rsi
  xorq %rax, %rdi⸩

theorem fusedProg_eq : fusedProg =
    (ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code.drop 3224).take 64 := by decide +kernel

theorem fusedProg_length : fusedProg.length = 64 := by decide

theorem xor_lc (a b c : BitVec 64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- The fused square's 64 directives: `r8, rsi, rdi` the square of `(c0, c1, c2)` plus `(c0, c1, c2)`. -/
theorem fused_spec [Kraken.Labels] (n : Fin 64 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (c0 c1 c2 : BitVec 64)
    (h0 : s.regs.get (⸨reg| %rcx ⸩) = c0) (h1 : s.regs.get (⸨reg| %r8 ⸩) = c1)
    (h2 : s.regs.get (⸨reg| %rax ⸩) = c2)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      regs.get64 .r8 = (square ⟨c0, c1, c2⟩).c0 ^^^ c0 →
      regs.get64 .rsi = (square ⟨c0, c1, c2⟩).c1 ^^^ c1 →
      regs.get64 .rdi = (square ⟨c0, c1, c2⟩).c2 ^^^ c2 →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk fusedProg (List.ofFn n)) s pc ret).All post := by
  simp -failIfUnchanged only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits,
    take_drop_zero, drop_zero_64, take_64_self] at h0 h1 h2
  simp only [fusedProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
    List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  field_loop (fail) (field_step_e [h0, h1, h2, ShiftCountExpr.interpMasked, ShiftCountExpr.interp,
    imm_32, imm_61, imm_60', imm_4, take_32_8, take_61_8, take_4_8, take_60_8,
    Nat.reduceAnd, Nat.reduceBEq, Nat.reduceLT, Nat.reduceSub])
  rw [Directives.interp]
  refine hpost _ _ _ ?_ ?_ ?_
  · simp only [Reg64s.get64, sq_c0]
    rw [← sqAsm_eq, even_lit]
    simp only [sqAsm, sqV, mul8_eq, add_self_eq, ushr]
    all_goals simp only [BitVec.xor_assoc, BitVec.xor_comm, xor_lc, BitVec.or_comm]
  · simp only [Reg64s.get64, sq_c1]
    rw [← sqAsm_eq, even_lit]
    simp only [sqAsm, sqV, mul8_eq, add_self_eq, ushr]
    all_goals simp only [BitVec.xor_assoc, BitVec.xor_comm, xor_lc, BitVec.or_comm]
  · simp only [Reg64s.get64, sq_c2]
    rw [← sqAsm_xor, even_lit]
    simp only [sqAsm, sqV, mul8_eq, add_self_eq, ushr]
    all_goals ac_rfl

/-- **The fused scalar square**, on the placed body. -/
theorem c102FusedSquare [Host] : C102FusedSquare := by
  intro k i m a hp hat hrcx hr8 hrax
  have hi : i = 3224 := fusedFirst_unique hat.1
  subst hi
  have hk : fusedProg.IsInfixAt Host.prog (k + 3224) := by
    rw [fusedProg_eq]
    exact hp.1.slice' 3224 64 (by decide +kernel)
  refine eventually_of_directives hk ?_
  rw [fusedProg_length, sizesFrom_eq_ofFn]
  have hfold := foldl_sizesFrom hk
  rw [fusedProg_length, sizesFrom_eq_ofFn] at hfold
  refine fused_spec _ m _ _ _ a.c0 a.c1 a.c2 ((regs_get_low _ _).trans hrcx)
    ((regs_get_low _ _).trans hr8) ((regs_get_low _ _).trans hrax) fun regs z sf h1 h2 h3 => ?_
  simp only [Kraken.Effects.All]
  rw [hfold]
  refine ⟨rfl, trivial, ?_⟩
  show (F192.mk (regs.get64 .r8) (regs.get64 .rsi) (regs.get64 .rdi)).toE = _
  rw [h1, h2, h3]
  show (F192.add (square a) a).toE = _
  rw [toE_add, toE_square]

end

end ProverX64V3Clmul.Mle.C1
