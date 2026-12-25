module

public import ProverAsm.Bus.X64.Table.X.Edge
public import ProverAsm.Bus.X64.Table.X.Refute
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Table.X.Edge
public meta import ProverAsm.Bus.X64.Table.X.Refute
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# `X`'s walks for table 5

Per cut `c` of `cuts 5`, the walk `w<c>_5` and the check of its leaves (`e<c>_5`, `walkX`): every
leaf at a cut of `tgts 5` passes `edgeOk2`, every call leaf `callOk2` and returns to the cut's
`ret`, every other leaf is at a refuted stop or a call of a stop entry; and (`r<c>_5`, `refOk`)
every leaf at a refuted stop takes that stop's condition first. Decided on the compiled walks.
-/

namespace ProverAsm.Bus.X64.Table.X

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk w2148_5 := run code jumpTargets stops (x2148 5).i (x2148 5).S
sym_walk w2154_5 := run code jumpTargets stops (x2154 5).i (x2154 5).S
sym_walk w2156_5 := run code jumpTargets stops (x2156 5).i (x2156 5).S
sym_walk w2179_5 := run code jumpTargets stops (x2179 5).i (x2179 5).S
sym_walk w2197_5 := run code jumpTargets stops (x2197 5).i (x2197 5).S
sym_walk w2202_5 := run code jumpTargets stops (x2202 5).i (x2202 5).S
sym_walk w2235_5 := run code jumpTargets stops (x2235 5).i (x2235 5).S
sym_walk w2797_5 := run code jumpTargets stops (x2797 5).i (x2797 5).S
sym_walk w2805_5 := run code jumpTargets stops (x2805 5).i (x2805 5).S
sym_walk w2816_5 := run code jumpTargets stops (x2816 5).i (x2816 5).S
sym_walk w2270_5 := run code jumpTargets stops (x2270 5).i (x2270 5).S
sym_walk w2275_5 := run code jumpTargets stops (x2275 5).i (x2275 5).S
sym_walk w2277_5 := run code jumpTargets stops (x2277 5).i (x2277 5).S
sym_walk w2287_5 := run code jumpTargets stops (x2287 5).i (x2287 5).S
sym_walk w2885_5 := run code jumpTargets stops (x2885 5).i (x2885 5).S

theorem e2148_5 : walkX (x2148 5) (tgts 5) (run code jumpTargets stops (x2148 5).i (x2148 5).S) = true := by
  decide +kernel

theorem e2154_5 : walkX (x2154 5) (tgts 5) (run code jumpTargets stops (x2154 5).i (x2154 5).S) = true := by
  decide +kernel

theorem e2156_5 : walkX (x2156 5) (tgts 5) (run code jumpTargets stops (x2156 5).i (x2156 5).S) = true := by
  decide +kernel

theorem e2179_5 : walkX (x2179 5) (tgts 5) (run code jumpTargets stops (x2179 5).i (x2179 5).S) = true := by
  decide +kernel

theorem e2197_5 : walkX (x2197 5) (tgts 5) (run code jumpTargets stops (x2197 5).i (x2197 5).S) = true := by
  decide +kernel

theorem e2202_5 : walkX (x2202 5) (tgts 5) (run code jumpTargets stops (x2202 5).i (x2202 5).S) = true := by
  decide +kernel

theorem e2235_5 : walkX (x2235 5) (tgts 5) (run code jumpTargets stops (x2235 5).i (x2235 5).S) = true := by
  decide +kernel

theorem e2797_5 : walkX (x2797 5) (tgts 5) (run code jumpTargets stops (x2797 5).i (x2797 5).S) = true := by
  decide +kernel

theorem e2805_5 : walkX (x2805 5) (tgts 5) (run code jumpTargets stops (x2805 5).i (x2805 5).S) = true := by
  decide +kernel

theorem e2816_5 : walkX (x2816 5) (tgts 5) (run code jumpTargets stops (x2816 5).i (x2816 5).S) = true := by
  decide +kernel

theorem e2270_5 : walkX (x2270 5) (tgts 5) (run code jumpTargets stops (x2270 5).i (x2270 5).S) = true := by
  decide +kernel

theorem e2275_5 : walkX (x2275 5) (tgts 5) (run code jumpTargets stops (x2275 5).i (x2275 5).S) = true := by
  decide +kernel

theorem e2277_5 : walkX (x2277 5) (tgts 5) (run code jumpTargets stops (x2277 5).i (x2277 5).S) = true := by
  decide +kernel

theorem e2287_5 : walkX (x2287 5) (tgts 5) (run code jumpTargets stops (x2287 5).i (x2287 5).S) = true := by
  decide +kernel

theorem e2885_5 : walkX (x2885 5) (tgts 5) (run code jumpTargets stops (x2885 5).i (x2885 5).S) = true := by
  decide +kernel

theorem r2148_5 : refOk (run code jumpTargets stops (x2148 5).i (x2148 5).S) = true := by
  decide +kernel

theorem r2154_5 : refOk (run code jumpTargets stops (x2154 5).i (x2154 5).S) = true := by
  decide +kernel

theorem r2156_5 : refOk (run code jumpTargets stops (x2156 5).i (x2156 5).S) = true := by
  decide +kernel

theorem r2179_5 : refOk (run code jumpTargets stops (x2179 5).i (x2179 5).S) = true := by
  decide +kernel

theorem r2197_5 : refOk (run code jumpTargets stops (x2197 5).i (x2197 5).S) = true := by
  decide +kernel

theorem r2202_5 : refOk (run code jumpTargets stops (x2202 5).i (x2202 5).S) = true := by
  decide +kernel

theorem r2235_5 : refOk (run code jumpTargets stops (x2235 5).i (x2235 5).S) = true := by
  decide +kernel

theorem r2797_5 : refOk (run code jumpTargets stops (x2797 5).i (x2797 5).S) = true := by
  decide +kernel

theorem r2805_5 : refOk (run code jumpTargets stops (x2805 5).i (x2805 5).S) = true := by
  decide +kernel

theorem r2816_5 : refOk (run code jumpTargets stops (x2816 5).i (x2816 5).S) = true := by
  decide +kernel

theorem r2270_5 : refOk (run code jumpTargets stops (x2270 5).i (x2270 5).S) = true := by
  decide +kernel

theorem r2275_5 : refOk (run code jumpTargets stops (x2275 5).i (x2275 5).S) = true := by
  decide +kernel

theorem r2277_5 : refOk (run code jumpTargets stops (x2277 5).i (x2277 5).S) = true := by
  decide +kernel

theorem r2287_5 : refOk (run code jumpTargets stops (x2287 5).i (x2287 5).S) = true := by
  decide +kernel

theorem r2885_5 : refOk (run code jumpTargets stops (x2885 5).i (x2885 5).S) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Table.X
