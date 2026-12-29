module

public import ProverAsm.Runtime.X64.Topology.ValueDef
public import Elf.X64.Sym.ReplaceLow

/-!
# Part of `Values` (x86-64)

Declarations of `ProverAsm.Runtime.X64.Topology.HashSet.Values`:
`ne64`, `zero64`.
-/

namespace ProverAsm.Runtime.Topo.HashSet

open NativeRustcX64 NativeRustcX64.Sym

public section

section
variable [Kraken.Labels] {env : Env} {a b : Sym} {c : SBool}

/-- A nonzero test. -/
theorem zero64 (h : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval env = true) : a.eval env = 0 :=
  and64.symm.trans (of_decide_eq_true (eq64.symm.trans h))

theorem ne64 (h : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval env = false) : a.eval env ≠ 0 :=
  fun h0 ↦ of_decide_eq_false (eq64.symm.trans h) (and64.trans h0)

end

end

end ProverAsm.Runtime.Topo.HashSet
