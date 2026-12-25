module

public import ProverAsm.Bus.X64.Table.C.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Table.C.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# `table_sumcheck::prove`: `C`'s walks, serial part

The symbolic walks of `C` (`C/Cuts.lean`), from `c0` to the sends' loop's head `c8`, each stopping
at `C.stops`, and their leaf checks.
-/

namespace ProverAsm.Bus.X64.Table.C

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.TableSumcheckProve

set_option Elab.async false

@[expose] public section

sym_walk wkC0 := run code jumpTargets stops c0.i c0.S
sym_walk wkC1 := run code jumpTargets stops c1.i c1.S
sym_walk wkC2 := run code jumpTargets stops c2.i c2.S
sym_walk wkLh := run code jumpTargets stops lh.i lh.S
sym_walk wkLh0 := run code jumpTargets stops lh0.i lh0.S
sym_walk wkC4 := run code jumpTargets stops c4.i c4.S
sym_walk wkC5 := run code jumpTargets stops c5.i c5.S
sym_walk wkC6 := run code jumpTargets stops c6.i c6.S
sym_walk wkC7 := run code jumpTargets stops c7.i c7.S

theorem okC0 : walkOk callee refuted c0 tgts (run code jumpTargets stops c0.i c0.S) = true := by
  decide +kernel
theorem okC1 : walkOk callee refuted c1 tgts (run code jumpTargets stops c1.i c1.S) = true := by
  decide +kernel
theorem okC2 : walkOk callee refuted c2 tgts (run code jumpTargets stops c2.i c2.S) = true := by
  decide +kernel
theorem okLh : walkOk callee refuted lh tgts (run code jumpTargets stops lh.i lh.S) = true := by
  decide +kernel
theorem okLh0 : walkOk callee refuted lh0 tgts (run code jumpTargets stops lh0.i lh0.S) = true := by
  decide +kernel
theorem okC4 : walkOk callee refuted c4 tgts (run code jumpTargets stops c4.i c4.S) = true := by
  decide +kernel
theorem okC5 : walkOk callee refuted c5 tgts (run code jumpTargets stops c5.i c5.S) = true := by
  decide +kernel
theorem okC6 : walkOk callee refuted c6 tgts (run code jumpTargets stops c6.i c6.S) = true := by
  decide +kernel
theorem okC7 : walkOk callee refuted c7 tgts (run code jumpTargets stops c7.i c7.S) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Table.C
