module

public import ProverAsm.Bus.X64.Table.X.Edge
public import ProverAsm.Bus.X64.Table.X.Refute
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Table.X.Edge
public meta import ProverAsm.Bus.X64.Table.X.Refute
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# `X`'s walks for table 4

Per cut `c` of `cuts 4`, the walk `w<c>_4` and the check of its leaves (`e<c>_4`, `walkX`): every
leaf at a cut of `tgts 4` passes `edgeOk2`, every call leaf `callOk2` and returns to the cut's
`ret`, every other leaf is at a refuted stop or a call of a stop entry; and (`r<c>_4`, `refOk`)
every leaf at a refuted stop takes that stop's condition first. Decided on the compiled walks.
-/

namespace ProverAsm.Bus.X64.Table.X

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk w2148_4 := run code jumpTargets stops (x2148 4).i (x2148 4).S
sym_walk w2154_4 := run code jumpTargets stops (x2154 4).i (x2154 4).S
sym_walk w2156_4 := run code jumpTargets stops (x2156 4).i (x2156 4).S
sym_walk w2179_4 := run code jumpTargets stops (x2179 4).i (x2179 4).S
sym_walk w2197_4 := run code jumpTargets stops (x2197 4).i (x2197 4).S
sym_walk w2202_4 := run code jumpTargets stops (x2202 4).i (x2202 4).S
sym_walk w2235_4 := run code jumpTargets stops (x2235 4).i (x2235 4).S
sym_walk w2797_4 := run code jumpTargets stops (x2797 4).i (x2797 4).S
sym_walk w2805_4 := run code jumpTargets stops (x2805 4).i (x2805 4).S
sym_walk w2816_4 := run code jumpTargets stops (x2816 4).i (x2816 4).S
sym_walk w2270_4 := run code jumpTargets stops (x2270 4).i (x2270 4).S
sym_walk w2275_4 := run code jumpTargets stops (x2275 4).i (x2275 4).S
sym_walk w2277_4 := run code jumpTargets stops (x2277 4).i (x2277 4).S
sym_walk w2287_4 := run code jumpTargets stops (x2287 4).i (x2287 4).S
sym_walk w2885_4 := run code jumpTargets stops (x2885 4).i (x2885 4).S

theorem e2148_4 : walkX (x2148 4) (tgts 4) (run code jumpTargets stops (x2148 4).i (x2148 4).S) = true := by
  decide +kernel

theorem e2154_4 : walkX (x2154 4) (tgts 4) (run code jumpTargets stops (x2154 4).i (x2154 4).S) = true := by
  decide +kernel

theorem e2156_4 : walkX (x2156 4) (tgts 4) (run code jumpTargets stops (x2156 4).i (x2156 4).S) = true := by
  decide +kernel

theorem e2179_4 : walkX (x2179 4) (tgts 4) (run code jumpTargets stops (x2179 4).i (x2179 4).S) = true := by
  decide +kernel

theorem e2197_4 : walkX (x2197 4) (tgts 4) (run code jumpTargets stops (x2197 4).i (x2197 4).S) = true := by
  decide +kernel

theorem e2202_4 : walkX (x2202 4) (tgts 4) (run code jumpTargets stops (x2202 4).i (x2202 4).S) = true := by
  decide +kernel

theorem e2235_4 : walkX (x2235 4) (tgts 4) (run code jumpTargets stops (x2235 4).i (x2235 4).S) = true := by
  decide +kernel

theorem e2797_4 : walkX (x2797 4) (tgts 4) (run code jumpTargets stops (x2797 4).i (x2797 4).S) = true := by
  decide +kernel

theorem e2805_4 : walkX (x2805 4) (tgts 4) (run code jumpTargets stops (x2805 4).i (x2805 4).S) = true := by
  decide +kernel

theorem e2816_4 : walkX (x2816 4) (tgts 4) (run code jumpTargets stops (x2816 4).i (x2816 4).S) = true := by
  decide +kernel

theorem e2270_4 : walkX (x2270 4) (tgts 4) (run code jumpTargets stops (x2270 4).i (x2270 4).S) = true := by
  decide +kernel

theorem e2275_4 : walkX (x2275 4) (tgts 4) (run code jumpTargets stops (x2275 4).i (x2275 4).S) = true := by
  decide +kernel

theorem e2277_4 : walkX (x2277 4) (tgts 4) (run code jumpTargets stops (x2277 4).i (x2277 4).S) = true := by
  decide +kernel

theorem e2287_4 : walkX (x2287 4) (tgts 4) (run code jumpTargets stops (x2287 4).i (x2287 4).S) = true := by
  decide +kernel

theorem e2885_4 : walkX (x2885 4) (tgts 4) (run code jumpTargets stops (x2885 4).i (x2885 4).S) = true := by
  decide +kernel

theorem r2148_4 : refOk (run code jumpTargets stops (x2148 4).i (x2148 4).S) = true := by
  decide +kernel

theorem r2154_4 : refOk (run code jumpTargets stops (x2154 4).i (x2154 4).S) = true := by
  decide +kernel

theorem r2156_4 : refOk (run code jumpTargets stops (x2156 4).i (x2156 4).S) = true := by
  decide +kernel

theorem r2179_4 : refOk (run code jumpTargets stops (x2179 4).i (x2179 4).S) = true := by
  decide +kernel

theorem r2197_4 : refOk (run code jumpTargets stops (x2197 4).i (x2197 4).S) = true := by
  decide +kernel

theorem r2202_4 : refOk (run code jumpTargets stops (x2202 4).i (x2202 4).S) = true := by
  decide +kernel

theorem r2235_4 : refOk (run code jumpTargets stops (x2235 4).i (x2235 4).S) = true := by
  decide +kernel

theorem r2797_4 : refOk (run code jumpTargets stops (x2797 4).i (x2797 4).S) = true := by
  decide +kernel

theorem r2805_4 : refOk (run code jumpTargets stops (x2805 4).i (x2805 4).S) = true := by
  decide +kernel

theorem r2816_4 : refOk (run code jumpTargets stops (x2816 4).i (x2816 4).S) = true := by
  decide +kernel

theorem r2270_4 : refOk (run code jumpTargets stops (x2270 4).i (x2270 4).S) = true := by
  decide +kernel

theorem r2275_4 : refOk (run code jumpTargets stops (x2275 4).i (x2275 4).S) = true := by
  decide +kernel

theorem r2277_4 : refOk (run code jumpTargets stops (x2277 4).i (x2277 4).S) = true := by
  decide +kernel

theorem r2287_4 : refOk (run code jumpTargets stops (x2287 4).i (x2287 4).S) = true := by
  decide +kernel

theorem r2885_4 : refOk (run code jumpTargets stops (x2885 4).i (x2885 4).S) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Table.X
