module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts3
public import ProverX64V3Clmul.Execute.ExecOnce.Walks0
public meta import ProverX64V3Clmul.Execute.ExecOnce.Cuts3
public meta import ProverX64V3Clmul.Execute.ExecOnce.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd

/-!
# `execute_once` (x86-64): the walk from `p231` to `__tls_get_addr`'s call

`wP231` from `p231` (run P1i, `explore-execonce-p1i.txt`): one leaf, the call of
`__tls_get_addr@PLT` (243) returning to `tlsC` (244), with RDI `IN_TASK`'s `tls_index`
(`…IN_TASK…@TLSLD`, the GOT's module and offset pair), RSP the frame's base, and the job's
captures written (`ExecOnce.Cuts3`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce

set_option Elab.async false

sym_walk wP231 := run code jt cuts3 p231.i p231.S

public section

/-- `IN_TASK`'s `tls_index` label (the GOT's module and offset pair `__tls_get_addr` reads). -/
@[expose] def inTaskTlsldLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- The call's edge: `__tls_get_addr`'s result in RAX (ghost 51). -/
theorem ok_p231 : callOk2 [] [(.rax, 51)] [] p231 tlsC 10 wP231.S0 lim0 [] [] = true := by
  decide +kernel

/-- `__tls_get_addr`'s call from `p231`: RSP the frame's base, RDI `IN_TASK`'s `tls_index`. -/
theorem tls_call :
    wP231.S0.reg .rsp = some (.ptr 0 0) ∧ wP231.S0.reg .rdi = some (.label inTaskTlsldLabel) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce
