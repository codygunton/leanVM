module

public import ProverAsm.Bus.X64.Table.E.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Table.E.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# `table_sumcheck::prove`: `E`'s walks

The symbolic walks of `E` (`E/Cuts.lean`), from `e0` to the rounds' loop's head `rh`, each stopping
at `E.stops`.
-/

namespace ProverAsm.Bus.X64.Table.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.TableSumcheckProve

set_option Elab.async false

@[expose] public section

sym_walk wkE0 := run code jumpTargets stops e0.i e0.S
sym_walk wkE1 := run code jumpTargets stops e1.i e1.S
sym_walk wkE2 := run code jumpTargets stops e2.i e2.S
sym_walk wkZ8 := run code jumpTargets stops z8.i z8.S
sym_walk wkZ1 := run code jumpTargets stops z1.i z1.S
sym_walk wkZl := run code jumpTargets stops zl.i zl.S
sym_walk wkE3 := run code jumpTargets stops e3.i e3.S

theorem okE0 : walkOk callee refuted e0 tgts (run code jumpTargets stops e0.i e0.S) = true := by
  decide +kernel
theorem okE1 : walkOk callee refutedE1 e1 [e2] (run code jumpTargets stops e1.i e1.S) = true := by
  decide +kernel
theorem okE2 : walkOk callee refuted e2 tgts (run code jumpTargets stops e2.i e2.S) = true := by
  decide +kernel
theorem okZ8 : walkOk callee refuted z8 tgts (run code jumpTargets stops z8.i z8.S) = true := by
  decide +kernel
theorem okZ1 : walkOk callee refuted z1 tgts (run code jumpTargets stops z1.i z1.S) = true := by
  decide +kernel
theorem okZl : walkOk callee refuted zl tgts (run code jumpTargets stops zl.i zl.S) = true := by
  decide +kernel
theorem okE3 : walkOk callee refuted e3 tgts (run code jumpTargets stops e3.i e3.S) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Table.E
