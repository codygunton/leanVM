module

public import ProverAsm.Bus.X64.Table.X.Edge
public import ProverAsm.Bus.X64.Table.X.Refute
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Table.X.Edge
public meta import ProverAsm.Bus.X64.Table.X.Refute
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# `X`'s walks for table 3

Per cut `c` of `cuts 3`, the walk `w<c>_3` and the check of its leaves (`e<c>_3`, `walkX`): every
leaf at a cut of `tgts 3` passes `edgeOk2`, every call leaf `callOk2` and returns to the cut's
`ret`, every other leaf is at a refuted stop or a call of a stop entry; and (`r<c>_3`, `refOk`)
every leaf at a refuted stop takes that stop's condition first. Decided on the compiled walks.
-/

namespace ProverAsm.Bus.X64.Table.X

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk w2148_3 := run code jumpTargets stops (x2148 3).i (x2148 3).S
sym_walk w2154_3 := run code jumpTargets stops (x2154 3).i (x2154 3).S
sym_walk w2156_3 := run code jumpTargets stops (x2156 3).i (x2156 3).S
sym_walk w2179_3 := run code jumpTargets stops (x2179 3).i (x2179 3).S
sym_walk w2197_3 := run code jumpTargets stops (x2197 3).i (x2197 3).S
sym_walk w2202_3 := run code jumpTargets stops (x2202 3).i (x2202 3).S
sym_walk w2235_3 := run code jumpTargets stops (x2235 3).i (x2235 3).S
sym_walk w2797_3 := run code jumpTargets stops (x2797 3).i (x2797 3).S
sym_walk w2805_3 := run code jumpTargets stops (x2805 3).i (x2805 3).S
sym_walk w2816_3 := run code jumpTargets stops (x2816 3).i (x2816 3).S
sym_walk w2270_3 := run code jumpTargets stops (x2270 3).i (x2270 3).S
sym_walk w2275_3 := run code jumpTargets stops (x2275 3).i (x2275 3).S
sym_walk w2277_3 := run code jumpTargets stops (x2277 3).i (x2277 3).S
sym_walk w2287_3 := run code jumpTargets stops (x2287 3).i (x2287 3).S
sym_walk w2885_3 := run code jumpTargets stops (x2885 3).i (x2885 3).S

theorem e2148_3 : walkX (x2148 3) (tgts 3) (run code jumpTargets stops (x2148 3).i (x2148 3).S) = true := by
  decide +kernel

theorem e2154_3 : walkX (x2154 3) (tgts 3) (run code jumpTargets stops (x2154 3).i (x2154 3).S) = true := by
  decide +kernel

theorem e2156_3 : walkX (x2156 3) (tgts 3) (run code jumpTargets stops (x2156 3).i (x2156 3).S) = true := by
  decide +kernel

theorem e2179_3 : walkX (x2179 3) (tgts 3) (run code jumpTargets stops (x2179 3).i (x2179 3).S) = true := by
  decide +kernel

theorem e2197_3 : walkX (x2197 3) (tgts 3) (run code jumpTargets stops (x2197 3).i (x2197 3).S) = true := by
  decide +kernel

theorem e2202_3 : walkX (x2202 3) (tgts 3) (run code jumpTargets stops (x2202 3).i (x2202 3).S) = true := by
  decide +kernel

theorem e2235_3 : walkX (x2235 3) (tgts 3) (run code jumpTargets stops (x2235 3).i (x2235 3).S) = true := by
  decide +kernel

theorem e2797_3 : walkX (x2797 3) (tgts 3) (run code jumpTargets stops (x2797 3).i (x2797 3).S) = true := by
  decide +kernel

theorem e2805_3 : walkX (x2805 3) (tgts 3) (run code jumpTargets stops (x2805 3).i (x2805 3).S) = true := by
  decide +kernel

theorem e2816_3 : walkX (x2816 3) (tgts 3) (run code jumpTargets stops (x2816 3).i (x2816 3).S) = true := by
  decide +kernel

theorem e2270_3 : walkX (x2270 3) (tgts 3) (run code jumpTargets stops (x2270 3).i (x2270 3).S) = true := by
  decide +kernel

theorem e2275_3 : walkX (x2275 3) (tgts 3) (run code jumpTargets stops (x2275 3).i (x2275 3).S) = true := by
  decide +kernel

theorem e2277_3 : walkX (x2277 3) (tgts 3) (run code jumpTargets stops (x2277 3).i (x2277 3).S) = true := by
  decide +kernel

theorem e2287_3 : walkX (x2287 3) (tgts 3) (run code jumpTargets stops (x2287 3).i (x2287 3).S) = true := by
  decide +kernel

theorem e2885_3 : walkX (x2885 3) (tgts 3) (run code jumpTargets stops (x2885 3).i (x2885 3).S) = true := by
  decide +kernel

theorem r2148_3 : refOk (run code jumpTargets stops (x2148 3).i (x2148 3).S) = true := by
  decide +kernel

theorem r2154_3 : refOk (run code jumpTargets stops (x2154 3).i (x2154 3).S) = true := by
  decide +kernel

theorem r2156_3 : refOk (run code jumpTargets stops (x2156 3).i (x2156 3).S) = true := by
  decide +kernel

theorem r2179_3 : refOk (run code jumpTargets stops (x2179 3).i (x2179 3).S) = true := by
  decide +kernel

theorem r2197_3 : refOk (run code jumpTargets stops (x2197 3).i (x2197 3).S) = true := by
  decide +kernel

theorem r2202_3 : refOk (run code jumpTargets stops (x2202 3).i (x2202 3).S) = true := by
  decide +kernel

theorem r2235_3 : refOk (run code jumpTargets stops (x2235 3).i (x2235 3).S) = true := by
  decide +kernel

theorem r2797_3 : refOk (run code jumpTargets stops (x2797 3).i (x2797 3).S) = true := by
  decide +kernel

theorem r2805_3 : refOk (run code jumpTargets stops (x2805 3).i (x2805 3).S) = true := by
  decide +kernel

theorem r2816_3 : refOk (run code jumpTargets stops (x2816 3).i (x2816 3).S) = true := by
  decide +kernel

theorem r2270_3 : refOk (run code jumpTargets stops (x2270 3).i (x2270 3).S) = true := by
  decide +kernel

theorem r2275_3 : refOk (run code jumpTargets stops (x2275 3).i (x2275 3).S) = true := by
  decide +kernel

theorem r2277_3 : refOk (run code jumpTargets stops (x2277 3).i (x2277 3).S) = true := by
  decide +kernel

theorem r2287_3 : refOk (run code jumpTargets stops (x2287 3).i (x2287 3).S) = true := by
  decide +kernel

theorem r2885_3 : refOk (run code jumpTargets stops (x2885 3).i (x2885 3).S) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Table.X
