module

public import ProverAsm.Bus.X64.Table.X.Edge
public import ProverAsm.Bus.X64.Table.X.Refute
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Table.X.Edge
public meta import ProverAsm.Bus.X64.Table.X.Refute
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# `X`'s walks for table 0

Per cut `c` of `cuts 0`, the walk `w<c>_0` and the check of its leaves (`e<c>_0`, `walkX`): every
leaf at a cut of `tgts 0` passes `edgeOk2`, every call leaf `callOk2` and returns to the cut's
`ret`, every other leaf is at a refuted stop or a call of a stop entry; and (`r<c>_0`, `refOk`)
every leaf at a refuted stop takes that stop's condition first. Decided on the compiled walks.
-/

namespace ProverAsm.Bus.X64.Table.X

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk w2148_0 := run code jumpTargets stops (x2148 0).i (x2148 0).S
sym_walk w2154_0 := run code jumpTargets stops (x2154 0).i (x2154 0).S
sym_walk w2156_0 := run code jumpTargets stops (x2156 0).i (x2156 0).S
sym_walk w2179_0 := run code jumpTargets stops (x2179 0).i (x2179 0).S
sym_walk w2197_0 := run code jumpTargets stops (x2197 0).i (x2197 0).S
sym_walk w2202_0 := run code jumpTargets stops (x2202 0).i (x2202 0).S
sym_walk w2235_0 := run code jumpTargets stops (x2235 0).i (x2235 0).S
sym_walk w2797_0 := run code jumpTargets stops (x2797 0).i (x2797 0).S
sym_walk w2805_0 := run code jumpTargets stops (x2805 0).i (x2805 0).S
sym_walk w2816_0 := run code jumpTargets stops (x2816 0).i (x2816 0).S
sym_walk w2270_0 := run code jumpTargets stops (x2270 0).i (x2270 0).S
sym_walk w2275_0 := run code jumpTargets stops (x2275 0).i (x2275 0).S
sym_walk w2277_0 := run code jumpTargets stops (x2277 0).i (x2277 0).S
sym_walk w2287_0 := run code jumpTargets stops (x2287 0).i (x2287 0).S
sym_walk w2885_0 := run code jumpTargets stops (x2885 0).i (x2885 0).S

theorem e2148_0 : walkX (x2148 0) (tgts 0) (run code jumpTargets stops (x2148 0).i (x2148 0).S) = true := by
  decide +kernel

theorem e2154_0 : walkX (x2154 0) (tgts 0) (run code jumpTargets stops (x2154 0).i (x2154 0).S) = true := by
  decide +kernel

theorem e2156_0 : walkX (x2156 0) (tgts 0) (run code jumpTargets stops (x2156 0).i (x2156 0).S) = true := by
  decide +kernel

theorem e2179_0 : walkX (x2179 0) (tgts 0) (run code jumpTargets stops (x2179 0).i (x2179 0).S) = true := by
  decide +kernel

theorem e2197_0 : walkX (x2197 0) (tgts 0) (run code jumpTargets stops (x2197 0).i (x2197 0).S) = true := by
  decide +kernel

theorem e2202_0 : walkX (x2202 0) (tgts 0) (run code jumpTargets stops (x2202 0).i (x2202 0).S) = true := by
  decide +kernel

theorem e2235_0 : walkX (x2235 0) (tgts 0) (run code jumpTargets stops (x2235 0).i (x2235 0).S) = true := by
  decide +kernel

theorem e2797_0 : walkX (x2797 0) (tgts 0) (run code jumpTargets stops (x2797 0).i (x2797 0).S) = true := by
  decide +kernel

theorem e2805_0 : walkX (x2805 0) (tgts 0) (run code jumpTargets stops (x2805 0).i (x2805 0).S) = true := by
  decide +kernel

theorem e2816_0 : walkX (x2816 0) (tgts 0) (run code jumpTargets stops (x2816 0).i (x2816 0).S) = true := by
  decide +kernel

theorem e2270_0 : walkX (x2270 0) (tgts 0) (run code jumpTargets stops (x2270 0).i (x2270 0).S) = true := by
  decide +kernel

theorem e2275_0 : walkX (x2275 0) (tgts 0) (run code jumpTargets stops (x2275 0).i (x2275 0).S) = true := by
  decide +kernel

theorem e2277_0 : walkX (x2277 0) (tgts 0) (run code jumpTargets stops (x2277 0).i (x2277 0).S) = true := by
  decide +kernel

theorem e2287_0 : walkX (x2287 0) (tgts 0) (run code jumpTargets stops (x2287 0).i (x2287 0).S) = true := by
  decide +kernel

theorem e2885_0 : walkX (x2885 0) (tgts 0) (run code jumpTargets stops (x2885 0).i (x2885 0).S) = true := by
  decide +kernel

theorem r2148_0 : refOk (run code jumpTargets stops (x2148 0).i (x2148 0).S) = true := by
  decide +kernel

theorem r2154_0 : refOk (run code jumpTargets stops (x2154 0).i (x2154 0).S) = true := by
  decide +kernel

theorem r2156_0 : refOk (run code jumpTargets stops (x2156 0).i (x2156 0).S) = true := by
  decide +kernel

theorem r2179_0 : refOk (run code jumpTargets stops (x2179 0).i (x2179 0).S) = true := by
  decide +kernel

theorem r2197_0 : refOk (run code jumpTargets stops (x2197 0).i (x2197 0).S) = true := by
  decide +kernel

theorem r2202_0 : refOk (run code jumpTargets stops (x2202 0).i (x2202 0).S) = true := by
  decide +kernel

theorem r2235_0 : refOk (run code jumpTargets stops (x2235 0).i (x2235 0).S) = true := by
  decide +kernel

theorem r2797_0 : refOk (run code jumpTargets stops (x2797 0).i (x2797 0).S) = true := by
  decide +kernel

theorem r2805_0 : refOk (run code jumpTargets stops (x2805 0).i (x2805 0).S) = true := by
  decide +kernel

theorem r2816_0 : refOk (run code jumpTargets stops (x2816 0).i (x2816 0).S) = true := by
  decide +kernel

theorem r2270_0 : refOk (run code jumpTargets stops (x2270 0).i (x2270 0).S) = true := by
  decide +kernel

theorem r2275_0 : refOk (run code jumpTargets stops (x2275 0).i (x2275 0).S) = true := by
  decide +kernel

theorem r2277_0 : refOk (run code jumpTargets stops (x2277 0).i (x2277 0).S) = true := by
  decide +kernel

theorem r2287_0 : refOk (run code jumpTargets stops (x2287 0).i (x2287 0).S) = true := by
  decide +kernel

theorem r2885_0 : refOk (run code jumpTargets stops (x2885 0).i (x2885 0).S) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Table.X
