module

public import ProverAsm.Prove.Exec.G6.Base
public meta import ProverAsm.Prove.Exec.G6.Base
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverAsm.Prove.Exec.G6.Claims
public meta import ProverAsm.Prove.Exec.G6.Claims

/-!
# `cpu::prove_execution`, piece G7: `Witness::prove`'s call

From `Witness::from_committed`'s return (directive 6327, assembly line 106712) to `Witness::prove`'s return
(6335, line 106721): `Witness::prove(2640, &witness at 480, &ps at 960, window, its length, &output at 1712)`, the
window and its length in R12 and R14 (G6d's `c6327`). One walk, no branch.

`Witness::prove` writes the opening (`2640`, `48` bytes), the `ProverState` (`960`, `288` bytes) and the witness
(`480`, `88` bytes). After it R15 is `960(%rsp)`'s address and RBX `q_keccak`'s offset (`into_pcs_claims`' argument).
-/

namespace ProverAsm.Prove.Exec.G7

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Prove.Exec.G6

set_option Elab.async false

@[expose] public section

/-- **`Witness::prove`'s return** (6335): R15 the `ProverState`'s address, RBX the offset. -/
def c6335 : Cut2 := mk 6335 [(.r15, .ptr 0 968), (.rbx, .var 98), (.rbp, .var 103)]

/-- What `Witness::prove` writes: the witness, the `ProverState`, the opening. -/
def proveW : List (Nat × Nat × Nat) := [(0, 488, 576), (0, 968, 1256), (0, 2648, 2696)]

sym_walk w6327 := run code [] [6335] Claims.c6327.i Claims.c6327.S

theorem w6327_ok : (leavesOf w6327).all (fun lf => match lf.stop with
    | .call _ 6335 => callOk2 [] [] [] Claims.c6327 c6335 15 lf.S Claims.c6327.dirty proveW []
    | _ => false) = true := by
  decide +kernel

end

end ProverAsm.Prove.Exec.G7
