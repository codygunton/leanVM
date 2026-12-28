module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts1
public import ProverX64V3Clmul.Execute.ExecOnce.Walks0
public meta import ProverX64V3Clmul.Execute.ExecOnce.Cuts1
public meta import ProverX64V3Clmul.Execute.ExecOnce.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd

/-!
# `execute_once` (x86-64): the walks of P1's first buffers from their cuts (`ExecOnce.Cuts1`)

Each walk's leaves, taken branch first:

- `wOk1` from `ok` (`σOk`: ghosts 31 and 36): `S0` `n = 0`, to `sz`; `S1` `calloc(4 n, 1)`;
- `wCalRet` from `calRet`: `S0` a block, to `sz`; `S1` null, `handle_error` (100);
- `wSz` from `sz`: `S0` `32 h` fits, to `mal`; `S1` capacity overflow, `handle_error` (119);
- `wMal` from `mal`: `S0` `h = 0`, to `hloop`; `S1` `malloc(32 h)`;
- `wMalRet` from `malRet`: `S0` null, `handle_error` (119); `S1` a block, to `hloop`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce

set_option Elab.async false

sym_walk wOk1 := run code jt cuts1 ok.i ok.S
sym_walk wCalRet := run code jt cuts1 calRet.i calRet.S
sym_walk wSz := run code jt cuts1 sz.i sz.S
sym_walk wMal := run code jt cuts1 mal.i mal.S
sym_walk wMalRet := run code jt cuts1 malRet.i malRet.S

public section

/-- `n`, the ops' length, read from the program; the clamp of `main_frame` (ghost 36). -/
@[expose] def σOk : List (Nat × Sym) := [(31, .load 2 16 8), (36, clampS)]

/-- `h`, the hint map's items, read from the program. -/
@[expose] def σH : List (Nat × Sym) := [(33, .load 2 96 8)]

theorem ok_ok1 :
    edgeOk2 (σOk ++ [(32, .lit 4)]) ok sz 10 wOk1.S0 lim0 = true ∧
    callOk2 σOk [(.rax, 32)] [] ok calRet 10 wOk1.S1 lim0 [] [] = true := by
  decide +kernel

theorem ok_calRet : edgeOk2 [] calRet sz 10 wCalRet.S0 lim0 = true := by
  decide +kernel

theorem ok_sz : edgeOk2 σH sz mal 10 wSz.S0 lim0 = true := by
  decide +kernel

theorem ok_mal :
    edgeOk2 [(34, .lit 8), (35, .lit 0)] mal hloop 10 wMal.S0 lim0 = true ∧
    callOk2 [] [(.rax, 34)] [] mal malRet 10 wMal.S1 lim0 [] [] = true := by
  decide +kernel

theorem ok_malRet : edgeOk2 [(35, .var 33)] malRet hloop 10 wMalRet.S1 lim0 = true := by
  decide +kernel

/-! ## The calls' arguments -/

/-- `calloc(4 n, 1)`'s call from `ok`. -/
theorem cal_call :
    wOk1.S1.reg .rsp = some (.ptr 0 0) ∧
    wOk1.S1.reg .rdi = some (.bin .mul .W64 (.load 2 16 8) (.lit 4)) ∧
    wOk1.S1.reg .rsi = some (.lit 1) := by
  decide +kernel

/-- `malloc(32 h)`'s call from `mal`. -/
theorem mal_call : wMal.S1.reg .rsp = some (.ptr 0 0) ∧ wMal.S1.reg .rdi = some h32S := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce
