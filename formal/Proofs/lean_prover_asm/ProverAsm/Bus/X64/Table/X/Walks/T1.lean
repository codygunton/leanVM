module

public import ProverAsm.Bus.X64.Table.X.Edge
public import ProverAsm.Bus.X64.Table.X.Refute
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Table.X.Edge
public meta import ProverAsm.Bus.X64.Table.X.Refute
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# `X`'s walks for table 1

Per cut `c` of `cuts 1`, the walk `w<c>_1` and the check of its leaves (`e<c>_1`, `walkX`): every
leaf at a cut of `tgts 1` passes `edgeOk2`, every call leaf `callOk2` and returns to the cut's
`ret`, every other leaf is at a refuted stop or a call of a stop entry; and (`r<c>_1`, `refOk`)
every leaf at a refuted stop takes that stop's condition first. Decided on the compiled walks.
-/

namespace ProverAsm.Bus.X64.Table.X

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk w2148_1 := run code jumpTargets stops (x2148 1).i (x2148 1).S
sym_walk w2154_1 := run code jumpTargets stops (x2154 1).i (x2154 1).S
sym_walk w2156_1 := run code jumpTargets stops (x2156 1).i (x2156 1).S
sym_walk w2179_1 := run code jumpTargets stops (x2179 1).i (x2179 1).S
sym_walk w2197_1 := run code jumpTargets stops (x2197 1).i (x2197 1).S
sym_walk w2202_1 := run code jumpTargets stops (x2202 1).i (x2202 1).S
sym_walk w2235_1 := run code jumpTargets stops (x2235 1).i (x2235 1).S
sym_walk w2797_1 := run code jumpTargets stops (x2797 1).i (x2797 1).S
sym_walk w2805_1 := run code jumpTargets stops (x2805 1).i (x2805 1).S
sym_walk w2816_1 := run code jumpTargets stops (x2816 1).i (x2816 1).S
sym_walk w2270_1 := run code jumpTargets stops (x2270 1).i (x2270 1).S
sym_walk w2275_1 := run code jumpTargets stops (x2275 1).i (x2275 1).S
sym_walk w2277_1 := run code jumpTargets stops (x2277 1).i (x2277 1).S
sym_walk w2287_1 := run code jumpTargets stops (x2287 1).i (x2287 1).S
sym_walk w2885_1 := run code jumpTargets stops (x2885 1).i (x2885 1).S

theorem e2148_1 : walkX (x2148 1) (tgts 1) (run code jumpTargets stops (x2148 1).i (x2148 1).S) = true := by
  decide +kernel

theorem e2154_1 : walkX (x2154 1) (tgts 1) (run code jumpTargets stops (x2154 1).i (x2154 1).S) = true := by
  decide +kernel

theorem e2156_1 : walkX (x2156 1) (tgts 1) (run code jumpTargets stops (x2156 1).i (x2156 1).S) = true := by
  decide +kernel

theorem e2179_1 : walkX (x2179 1) (tgts 1) (run code jumpTargets stops (x2179 1).i (x2179 1).S) = true := by
  decide +kernel

theorem e2197_1 : walkX (x2197 1) (tgts 1) (run code jumpTargets stops (x2197 1).i (x2197 1).S) = true := by
  decide +kernel

theorem e2202_1 : walkX (x2202 1) (tgts 1) (run code jumpTargets stops (x2202 1).i (x2202 1).S) = true := by
  decide +kernel

theorem e2235_1 : walkX (x2235 1) (tgts 1) (run code jumpTargets stops (x2235 1).i (x2235 1).S) = true := by
  decide +kernel

theorem e2797_1 : walkX (x2797 1) (tgts 1) (run code jumpTargets stops (x2797 1).i (x2797 1).S) = true := by
  decide +kernel

theorem e2805_1 : walkX (x2805 1) (tgts 1) (run code jumpTargets stops (x2805 1).i (x2805 1).S) = true := by
  decide +kernel

theorem e2816_1 : walkX (x2816 1) (tgts 1) (run code jumpTargets stops (x2816 1).i (x2816 1).S) = true := by
  decide +kernel

theorem e2270_1 : walkX (x2270 1) (tgts 1) (run code jumpTargets stops (x2270 1).i (x2270 1).S) = true := by
  decide +kernel

theorem e2275_1 : walkX (x2275 1) (tgts 1) (run code jumpTargets stops (x2275 1).i (x2275 1).S) = true := by
  decide +kernel

theorem e2277_1 : walkX (x2277 1) (tgts 1) (run code jumpTargets stops (x2277 1).i (x2277 1).S) = true := by
  decide +kernel

theorem e2287_1 : walkX (x2287 1) (tgts 1) (run code jumpTargets stops (x2287 1).i (x2287 1).S) = true := by
  decide +kernel

theorem e2885_1 : walkX (x2885 1) (tgts 1) (run code jumpTargets stops (x2885 1).i (x2885 1).S) = true := by
  decide +kernel

theorem r2148_1 : refOk (run code jumpTargets stops (x2148 1).i (x2148 1).S) = true := by
  decide +kernel

theorem r2154_1 : refOk (run code jumpTargets stops (x2154 1).i (x2154 1).S) = true := by
  decide +kernel

theorem r2156_1 : refOk (run code jumpTargets stops (x2156 1).i (x2156 1).S) = true := by
  decide +kernel

theorem r2179_1 : refOk (run code jumpTargets stops (x2179 1).i (x2179 1).S) = true := by
  decide +kernel

theorem r2197_1 : refOk (run code jumpTargets stops (x2197 1).i (x2197 1).S) = true := by
  decide +kernel

theorem r2202_1 : refOk (run code jumpTargets stops (x2202 1).i (x2202 1).S) = true := by
  decide +kernel

theorem r2235_1 : refOk (run code jumpTargets stops (x2235 1).i (x2235 1).S) = true := by
  decide +kernel

theorem r2797_1 : refOk (run code jumpTargets stops (x2797 1).i (x2797 1).S) = true := by
  decide +kernel

theorem r2805_1 : refOk (run code jumpTargets stops (x2805 1).i (x2805 1).S) = true := by
  decide +kernel

theorem r2816_1 : refOk (run code jumpTargets stops (x2816 1).i (x2816 1).S) = true := by
  decide +kernel

theorem r2270_1 : refOk (run code jumpTargets stops (x2270 1).i (x2270 1).S) = true := by
  decide +kernel

theorem r2275_1 : refOk (run code jumpTargets stops (x2275 1).i (x2275 1).S) = true := by
  decide +kernel

theorem r2277_1 : refOk (run code jumpTargets stops (x2277 1).i (x2277 1).S) = true := by
  decide +kernel

theorem r2287_1 : refOk (run code jumpTargets stops (x2287 1).i (x2287 1).S) = true := by
  decide +kernel

theorem r2885_1 : refOk (run code jumpTargets stops (x2885 1).i (x2885 1).S) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Table.X
