module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts7
public import ProverX64V3Clmul.Execute.ExecOnce.Walks0
public meta import ProverX64V3Clmul.Execute.ExecOnce.Cuts7
public meta import ProverX64V3Clmul.Execute.ExecOnce.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd

/-!
# `execute_once` (x86-64): the walks after `DBG_PROF`'s lookup (`ExecOnce.Cuts7`)

- `wv1153` from `c1153` (`Walks6`'s `wk1153`, again here for the checks of its leaf): one leaf, the
  lookup's call (`call_c1153`), to `c1193`, the result's two words the ghosts 171 and 172;
- `wv1193` from `c1193`: `S0` at 1291 under `tagZero`, dead; `S1` to `c1202`;
- `wv1202` from `c1202`: `S0` at 1305 under `tagZero`, dead; `S1` to `c1216` under `nicheLe`, and at
  1213 under its negation, dead.

`ExecOnce.EnvStep` refutes the dead leaves.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce

set_option Elab.async false

sym_walk wv1153 := run code jt cuts7 c1153.i c1153.S
sym_walk wv1193 := run code jt cuts7 c1193.i c1193.S
sym_walk wv1202 := run code jt cuts7 c1202.i c1202.S

public section

/-- The lookup's call edge, its writes and its frame's cover. -/
theorem ok_c1153 :
    callOk2 [] [] envRes c1153 c1193 12 wv1153.S0 lim0 [(0, 216, 248)] [] = true ∧
    writesWithin wv1153.S0 envLim = true ∧
    (c1153.dirty ++ lim0 ++ [(0, 216, 248)]).all (covered [] (exOf [] envRes) c1153 c1193) = true := by
  decide +kernel

/-- The lookup's call: RSP the frame's base, the result's place, the key and its length. -/
theorem call_c1153 :
    wv1153.S0.reg .rsp = some (.ptr 0 0) ∧ wv1153.S0.reg .rdi = some (.ptr 0 216) ∧
    wv1153.S0.reg .rsi = some (.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.456") ∧
    wv1153.S0.reg .rdx = some (.lit 8) := by
  decide +kernel

/-- `c1193`'s edge (`wv1193`). -/
theorem ok_c1193 :
    edgeOk2 σArg c1193 c1202 12 wv1193.S1 lim0 = true ∧ writesWithin wv1193.S1 envLim = true := by
  decide +kernel

/-- `c1202`'s edge (`wv1202`). -/
theorem ok_c1202 :
    edgeOk2 σFlag c1202 c1216 12 wv1202.S1 lim0 = true ∧ writesWithin wv1202.S1 envLim = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce
