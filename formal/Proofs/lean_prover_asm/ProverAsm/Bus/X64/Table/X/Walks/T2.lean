module

public import ProverAsm.Bus.X64.Table.X.Edge
public import ProverAsm.Bus.X64.Table.X.Refute
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Table.X.Edge
public meta import ProverAsm.Bus.X64.Table.X.Refute
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# `X`'s walks for table 2

Per cut `c` of `cuts 2`, the walk `w<c>_2` and the check of its leaves (`e<c>_2`, `walkX`): every
leaf at a cut of `tgts 2` passes `edgeOk2`, every call leaf `callOk2` and returns to the cut's
`ret`, every other leaf is at a refuted stop or a call of a stop entry; and (`r<c>_2`, `refOk`)
every leaf at a refuted stop takes that stop's condition first. Decided on the compiled walks.
-/

namespace ProverAsm.Bus.X64.Table.X

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk w2148_2 := run code jumpTargets stops (x2148 2).i (x2148 2).S
sym_walk w2154_2 := run code jumpTargets stops (x2154 2).i (x2154 2).S
sym_walk w2156_2 := run code jumpTargets stops (x2156 2).i (x2156 2).S
sym_walk w2179_2 := run code jumpTargets stops (x2179 2).i (x2179 2).S
sym_walk w2197_2 := run code jumpTargets stops (x2197 2).i (x2197 2).S
sym_walk w2202_2 := run code jumpTargets stops (x2202 2).i (x2202 2).S
sym_walk w2235_2 := run code jumpTargets stops (x2235 2).i (x2235 2).S
sym_walk w2797_2 := run code jumpTargets stops (x2797 2).i (x2797 2).S
sym_walk w2805_2 := run code jumpTargets stops (x2805 2).i (x2805 2).S
sym_walk w2816_2 := run code jumpTargets stops (x2816 2).i (x2816 2).S
sym_walk w2270_2 := run code jumpTargets stops (x2270 2).i (x2270 2).S
sym_walk w2275_2 := run code jumpTargets stops (x2275 2).i (x2275 2).S
sym_walk w2277_2 := run code jumpTargets stops (x2277 2).i (x2277 2).S
sym_walk w2287_2 := run code jumpTargets stops (x2287 2).i (x2287 2).S
sym_walk w2885_2 := run code jumpTargets stops (x2885 2).i (x2885 2).S

theorem e2148_2 : walkX (x2148 2) (tgts 2) (run code jumpTargets stops (x2148 2).i (x2148 2).S) = true := by
  decide +kernel

theorem e2154_2 : walkX (x2154 2) (tgts 2) (run code jumpTargets stops (x2154 2).i (x2154 2).S) = true := by
  decide +kernel

theorem e2156_2 : walkX (x2156 2) (tgts 2) (run code jumpTargets stops (x2156 2).i (x2156 2).S) = true := by
  decide +kernel

theorem e2179_2 : walkX (x2179 2) (tgts 2) (run code jumpTargets stops (x2179 2).i (x2179 2).S) = true := by
  decide +kernel

theorem e2197_2 : walkX (x2197 2) (tgts 2) (run code jumpTargets stops (x2197 2).i (x2197 2).S) = true := by
  decide +kernel

theorem e2202_2 : walkX (x2202 2) (tgts 2) (run code jumpTargets stops (x2202 2).i (x2202 2).S) = true := by
  decide +kernel

theorem e2235_2 : walkX (x2235 2) (tgts 2) (run code jumpTargets stops (x2235 2).i (x2235 2).S) = true := by
  decide +kernel

theorem e2797_2 : walkX (x2797 2) (tgts 2) (run code jumpTargets stops (x2797 2).i (x2797 2).S) = true := by
  decide +kernel

theorem e2805_2 : walkX (x2805 2) (tgts 2) (run code jumpTargets stops (x2805 2).i (x2805 2).S) = true := by
  decide +kernel

theorem e2816_2 : walkX (x2816 2) (tgts 2) (run code jumpTargets stops (x2816 2).i (x2816 2).S) = true := by
  decide +kernel

theorem e2270_2 : walkX (x2270 2) (tgts 2) (run code jumpTargets stops (x2270 2).i (x2270 2).S) = true := by
  decide +kernel

theorem e2275_2 : walkX (x2275 2) (tgts 2) (run code jumpTargets stops (x2275 2).i (x2275 2).S) = true := by
  decide +kernel

theorem e2277_2 : walkX (x2277 2) (tgts 2) (run code jumpTargets stops (x2277 2).i (x2277 2).S) = true := by
  decide +kernel

theorem e2287_2 : walkX (x2287 2) (tgts 2) (run code jumpTargets stops (x2287 2).i (x2287 2).S) = true := by
  decide +kernel

theorem e2885_2 : walkX (x2885 2) (tgts 2) (run code jumpTargets stops (x2885 2).i (x2885 2).S) = true := by
  decide +kernel

theorem r2148_2 : refOk (run code jumpTargets stops (x2148 2).i (x2148 2).S) = true := by
  decide +kernel

theorem r2154_2 : refOk (run code jumpTargets stops (x2154 2).i (x2154 2).S) = true := by
  decide +kernel

theorem r2156_2 : refOk (run code jumpTargets stops (x2156 2).i (x2156 2).S) = true := by
  decide +kernel

theorem r2179_2 : refOk (run code jumpTargets stops (x2179 2).i (x2179 2).S) = true := by
  decide +kernel

theorem r2197_2 : refOk (run code jumpTargets stops (x2197 2).i (x2197 2).S) = true := by
  decide +kernel

theorem r2202_2 : refOk (run code jumpTargets stops (x2202 2).i (x2202 2).S) = true := by
  decide +kernel

theorem r2235_2 : refOk (run code jumpTargets stops (x2235 2).i (x2235 2).S) = true := by
  decide +kernel

theorem r2797_2 : refOk (run code jumpTargets stops (x2797 2).i (x2797 2).S) = true := by
  decide +kernel

theorem r2805_2 : refOk (run code jumpTargets stops (x2805 2).i (x2805 2).S) = true := by
  decide +kernel

theorem r2816_2 : refOk (run code jumpTargets stops (x2816 2).i (x2816 2).S) = true := by
  decide +kernel

theorem r2270_2 : refOk (run code jumpTargets stops (x2270 2).i (x2270 2).S) = true := by
  decide +kernel

theorem r2275_2 : refOk (run code jumpTargets stops (x2275 2).i (x2275 2).S) = true := by
  decide +kernel

theorem r2277_2 : refOk (run code jumpTargets stops (x2277 2).i (x2277 2).S) = true := by
  decide +kernel

theorem r2287_2 : refOk (run code jumpTargets stops (x2287 2).i (x2287 2).S) = true := by
  decide +kernel

theorem r2885_2 : refOk (run code jumpTargets stops (x2885 2).i (x2885 2).S) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Table.X
