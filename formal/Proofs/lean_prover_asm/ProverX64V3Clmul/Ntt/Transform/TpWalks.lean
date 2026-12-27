module

public import ProverX64V3Clmul.Ntt.Transform.TpCuts
public import ProverX64V3Clmul.Ntt.Transform.Tls1
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.TpCuts
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`: the walks from the transpose's call of `__tls_get_addr` to its dispatch's edges

| walk | from | leaves |
| --- | --- | --- |
| `w290` | 290 | the callee's entry |
| `w291` | 291 | 418 (fewer than two tasks), 418 (one thread), 305 |
| `w418` | 418 | 425 (no task), 424 |

`w291` has no leaf at 1497 (`IN_TASK` set) nor at 1609 (`TOPOLOGY`'s `Once` word nonzero): `c291k` knows both words `0`,
and the executor folds the two tests.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-! ## The call -/

sym_walk w290 := run AdditiveNttF64Transform.code jt [291] c290r.i c290r.S

theorem w290_0 : callOk2 [] [(.rax, 30)] [] c290r c291 7 w290.S0 limF [] [] = true := by
  decide +kernel

theorem w290_cov : (c290r.dirty ++ limF ++ []).all (covered [] (exOf [(.rax, 30)] []) c290r c291) = true := by
  decide +kernel

/-- RSP and RDI at the callee's entry. -/
theorem w290_regs : w290.S0.reg .rsp = some (.ptr 0 0) ∧
    w290.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) := by
  decide +kernel

/-- `c290`'s state reads neither of the ghosts `44`, `45` and `46`, nor the return address. -/
theorem c290_free : stFree (some 44) c290.S = true ∧ stFree (some 45) c290.S = true ∧
    stFree (some 46) c290.S = true ∧ stFree none c290.S = true := by
  decide +kernel

/-- `c290r`'s registers are `c290`'s, and RBX, R13 and R15. -/
theorem c290r_reg (r : Reg64) : c290r.S.reg r =
    if r = .rbx then some (.var 46) else if r = .r13 then some (.var 44) else if r = .r15 then some (.var 45)
      else c290.S.reg r := by
  cases r <;> decide +kernel

/-- RSP before and after the call, and RAX after it. -/
theorem c291_regs : c290r.S.reg .rsp = some (.ptr 0 8) ∧ c291.S.reg .rsp = some (.ptr 0 8) ∧
    c291.S.reg .rax = some (.var 30) := by
  decide +kernel

/-- The callee-saved registers before and after the call, each a ghost. -/
theorem c291_saved : (c290r.S.reg .rbx = some (.var 46) ∧ c291.S.reg .rbx = some (.var 46)) ∧
    (c290r.S.reg .rbp = some (.var 25) ∧ c291.S.reg .rbp = some (.var 25)) ∧
    (c290r.S.reg .r12 = some (.var 2) ∧ c291.S.reg .r12 = some (.var 2)) ∧
    (c290r.S.reg .r13 = some (.var 44) ∧ c291.S.reg .r13 = some (.var 44)) ∧
    (c290r.S.reg .r14 = some (.var 31) ∧ c291.S.reg .r14 = some (.var 31)) ∧
    c290r.S.reg .r15 = some (.var 45) ∧ c291.S.reg .r15 = some (.var 45) := by
  decide +kernel

/-- The transpose's call site. -/
theorem site290 : TlsSite c290r c291 291 w290.S0 :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, w290, w290_0, w290_cov, w290_regs.1, w290_regs.2⟩

/-! ## The `IN_TASK` byte's region -/

/-- The edge that names `IN_TASK`'s address. -/
def σ291 : List (Nat × Sym) := [(81, itS)]

theorem c291b_ok : edgeOk2 σ291 c291 c291b 7 c291.S limF = true := by
  decide +kernel

theorem c291b_cov : (c291.dirty ++ limF).all (covered σ291 [] c291 c291b) = true := by
  decide +kernel

theorem c291b_inh : inherits σ291 [] c291.toCut c291b.toCut 7 = true := by
  decide +kernel

/-! ## The dispatch's head -/

sym_walk w291 := run AdditiveNttF64Transform.code jt [305, 418, 1497, 1609] c291k.i c291k.S

theorem w291_0 : edgeOk2 [] c291k c418 8 w291.S0 dirtyG = true := by
  decide +kernel

theorem w291_1 : edgeOk2 [] c291k c418 8 w291.S1 dirtyG = true := by
  decide +kernel

theorem w291_2 : edgeOk2 [] c291k c305 8 w291.S1 dirtyG = true := by
  decide +kernel

theorem w291_cov : (c291k.dirty ++ dirtyG).all (covered [] [] c291k c418) = true ∧
    (c291k.dirty ++ dirtyG).all (covered [] [] c291k c305) = true := by
  decide +kernel

/-! ## The inline path -/

sym_walk w418 := run AdditiveNttF64Transform.code jt [424, 425] c418.i c418.S

theorem w418_1 : edgeOk2 [] c418 c424 8 w418.S1 dirtyG = true := by
  decide +kernel

theorem w418_cov : (c418.dirty ++ dirtyG).all (covered [] [] c418 c424) = true := by
  decide +kernel

/-- Directive 424 is the call of the transpose's task closure, the function in its vtable's `call` slot. -/
theorem code_424 : AdditiveNttF64Transform.code[424]? =
    some (.instr (.regular .W64 .W64 (.call (.rel (.sub
      (.label ((ProverAsm.Statement.Commit.X64.transformVtables.lookup
        ProverAsm.Statement.Commit.X64.transposeLaneMajorVtableLabel).getD ""))
      .after_current_instruction))))) := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
