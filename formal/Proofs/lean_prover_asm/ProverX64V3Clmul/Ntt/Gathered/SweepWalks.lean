module

public import ProverX64V3Clmul.Ntt.Gathered.SweepSite
public import ProverX64V3Clmul.Ntt.Gathered.ScrCuts
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Gathered.SweepSite
public meta import ProverX64V3Clmul.Ntt.Gathered.ScrCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0

/-!
# `GatheredPass::run`'s closure: the walks of the inlined `run_layers`

The layers' head (`.L…_129`), the loops over a sweep's blocks (`.L…_132`, `.L…_136`, `.L…_140`) and their calls'
returns, checked by the kernel (`cRl`).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Ntt.RunClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The cuts of the inlined `run_layers`. -/
def rlCuts : List Nat := [1029, 1083, 1116, 1150, 1203]

sym_walk w1029 := run code jt rlCuts 1029 rlS
sym_walk w1083 := run code jt rlCuts (rlHead 3) rlS
sym_walk w1088 := run code jt rlCuts (rlRet 3) rlS
sym_walk w1116 := run code jt rlCuts (rlHead 2) rlS
sym_walk w1121 := run code jt rlCuts (rlRet 2) rlS
sym_walk w1150 := run code jt rlCuts (rlHead 1) rlS
sym_walk w1155 := run code jt rlCuts (rlRet 1) rlS

/-- **The walks of the inlined `run_layers`.** -/
theorem cRl : RlCode code jt rlCuts where
  layer := ⟨_, w1029, by decide +kernel⟩
  blk := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨_, w1150, by decide +kernel⟩, ⟨_, w1116, by decide +kernel⟩, ⟨_, w1083, by decide +kernel⟩⟩
  back := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨_, w1155, by decide +kernel⟩, ⟨_, w1121, by decide +kernel⟩, ⟨_, w1088, by decide +kernel⟩⟩

end

end ProverX64V3Clmul.Ntt.Gathered
