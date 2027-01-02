module

public import ProverX64V3Clmul.Whir.Project.Body.Alloc
public import ProverX64V3Clmul.Whir.Project.Body.Checks2
public import ProverX64V3Clmul.Whir.Project.Body.Checks3
import all ProverX64V3Clmul.Whir.Project.Body.Checks1
import all ProverX64V3Clmul.Whir.Project.Body.Checks2
import all ProverX64V3Clmul.Whir.Project.Body.Checks3

/-!
# The closure of `Terms::project`: what the setup's leaves hold

The registers and the zeros at the leaves of the walks around the allocations, each by computation: `cntA`, `cntB` are the numbers of turns of a fill's two loops, for the number of elements in
ghost `i`.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

public section

/-- The turns of eight, times eight, and the turns of one. -/
@[expose] def cntA (i : Nat) : Sym := .bin .and .W64 (.bin .add .W64 (.var i) (.lit 18446744073709551615)) (.lit 18446744073709551608)
@[expose] def cntB (i : Nat) : Sym := .bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.var i) (.lit 18446744073709551615))) (.lit 7)
@[expose] def sz24 (i : Nat) : Sym := .bin .add .W64 (.bin .mul .W64 (.var i) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var i) (.lit 8)) (.lit 2))

theorem s83_eq : s83 = [(66, .bin .add .W64 (.var 28) (.bin .shl .W64 (.bin .mul .W64 (.var 30) (.var 60)) (.lit 3)))] := by decide +kernel
theorem v83 : W83.S1.reg .rdi = some (sz24 65) := by decide +kernel
theorem v104 : rv W104.S3 .rax = cntB 65 ∧ rv W104.S4 .rdx = cntA 65 ∧ rv W104.S4 .rax = cntB 65 := by decide +kernel
theorem v204 : W204.S1.reg .rdi = some (.bin .shl .W64 (.var 31) (.lit 5)) := by decide +kernel
theorem v217 : rv W217.S2 .rax = cntB 31 ∧ rv W217.S3 .rdx = cntA 31 ∧ rv W217.S3 .rax = cntB 31 := by decide +kernel
theorem v361 : wat W361.S0 0 312 = .bin .add .W64 (.var 66) (.bin .mul .W64 (.bin .shl .W64 (.var 62) (.lit 10)) (.lit 8)) := by decide +kernel
theorem v4033 : rv W4033.S2 .rdx = cntA 53 ∧ rv W4033.S2 .rax = cntB 53 := by decide +kernel

theorem z165 : zeros W165.S0 24 3 1 = true := by decide +kernel
theorem z204 : zeros W204.S1 24 3 1 = true := by decide +kernel
theorem z256 : zeros W256.S0 32 1 1 = true := by decide +kernel
theorem z295 : zeros W295.S0 8 1 1 = true := by decide +kernel
theorem z361 : zeros W361.S0 24 3 1 = true := by decide +kernel
theorem z4102 : zeros W4102.S0 24 3 1 = true := by decide +kernel

theorem rN : N177.S0.reg .rdi = some (.lit 8) ∧ N264.S0.reg .rdi = some (.lit 8) ∧ N4899.S0.reg .rdi = some (.lit 8) ∧ N4906.S0.reg .rdi = some (.lit 8) ∧
    N4915.S0.reg .rdi = some (.lit 8) ∧ N4017.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-! ## Numbers of turns, and tests for null -/

section
variable [Kraken.Labels] {E : Env} {i N : Nat}

theorem cntA_eval (h : (E.vars i).toNat = N) (h1 : 1 ≤ N) : ((cntA i).eval E).toNat = (N - 1) / 8 * 8 := by
  have hN := (E.vars i).isLt
  rw [nv_eval _ (by unfold cntA; num_simp; omega)]
  unfold cntA; num_simp
  rw [h, and8 (by omega), BitVec.toNat_ofNat]; omega

theorem cntB_eval (h : (E.vars i).toNat = N) (h1 : 1 ≤ N) : ((cntB i).eval E).toNat = (N - 1) % 8 := by
  have hN := (E.vars i).isLt
  rw [nv_eval _ (by unfold cntB; num_simp; omega)]
  unfold cntB; num_simp
  rw [h, trunc7, BitVec.toNat_ofNat]; omega

theorem sz24_eval (h : (E.vars i).toNat = N) (h1 : 24 * N < 2 ^ 64) : ((sz24 i).eval E).toNat = 24 * N := by
  rw [nv_eval _ (by unfold sz24; num_simp)]
  unfold sz24; num_simp
  rw [h, BitVec.toNat_ofNat]; omega

/-- A register is null. -/
@[expose] def nullS (j : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)

theorem nullS_eval (j : Nat) : (nullS j).eval E = decide (E.vars j = 0) := by
  show (SBool.cmp .eq .W64 _ _).eval E = _
  rw [ChunkWalk.ev_eq]
  show decide (BinOp.apply .and .W64 (E.vars j) (E.vars j) = BitVec.ofNat 64 0) = _
  rw [ChunkWalk.and64, BitVec.and_self]; rfl

end

end

end ProverX64V3Clmul.Whir.Project.Body
