module

public import ProverX64V3Clmul.Whir.Project.Body.Fill
public import ProverX64V3Clmul.Whir.Project.Body.Checks1
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Body.Checks1
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the code of its fills

`fillQ`: the loop that clears the pending dots, `24` bytes an element. `fillC`: the one that clears the folds' tags, `32` bytes an element. Each is an instance of `FillCode`, so `FillCode.run` runs it.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

sym_walk W124 := run code jl0 cutsS c124.i c124.S
sym_walk W148 := run code jl0 cutsS c148.i c148.S
sym_walk W236 := run code jl0 cutsS c236.i c236.S
sym_walk W251 := run code jl0 cutsS c251.i c251.S

end

public section

theorem fillQ_e : (edgeC 11984 (σ8 24) c124 c124 W124.S0 [(33, 0, 8 * 24)] = true ∧ edgeC 11984 (σ8 24) c124 c165 W124.S1 [(33, 0, 8 * 24)] = true ∧
    edgeC 11984 (σ8 24) c124 c148 W124.S1 [(33, 0, 8 * 24)] = true ∧ edgeC 11984 (σ1 24) c148 c148 W148.S0 [(33, 0, 24)] = true ∧ edgeC 11984 (σ1 24) c148 c165 W148.S0 [(33, 0, 24)] = true) ∧
    zeros W124.S0 24 3 8 = true ∧ zeros W124.S1 24 3 8 = true ∧ zeros W124.S1 24 3 8 = true ∧ zeros W148.S0 24 3 1 = true ∧ zeros W148.S0 24 3 1 = true := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem fillC_e : (edgeC 11984 (σ8 32) c236 c236 W236.S0 [(33, 0, 8 * 32)] = true ∧ edgeC 11984 (σ8 32) c236 c256 W236.S1 [(33, 0, 8 * 32)] = true ∧
    edgeC 11984 (σ8 32) c236 c251 W236.S1 [(33, 0, 8 * 32)] = true ∧ edgeC 11984 (σ1 32) c251 c251 W251.S0 [(33, 0, 32)] = true ∧ edgeC 11984 (σ1 32) c251 c256 W251.S0 [(33, 0, 32)] = true) ∧
    zeros W236.S0 32 1 8 = true ∧ zeros W236.S1 32 1 8 = true ∧ zeros W236.S1 32 1 8 = true ∧ zeros W251.S0 32 1 1 = true ∧ zeros W251.S0 32 1 1 = true := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The pending dots are cleared.** -/
noncomputable def fillQ : FillCode 24 3 w264 c124 c148 c165 where
  jt := jl0
  cuts := cutsS
  S80 := W124.S0
  S8E := W124.S1
  S81 := W124.S1
  S11 := W148.S0
  S1E := W148.S0
  w8 := W124
  w1 := W148
  s8 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  s1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  sE := ⟨rfl, rfl, rfl, rfl, rfl⟩
  al := ⟨rfl, rfl, rfl⟩
  e := fillQ_e.1
  o := fillQ_e.2
  sz := by decide

/-- **The folds' tags are cleared.** -/
noncomputable def fillC : FillCode 32 1 w219 c236 c251 c256 where
  jt := jl0
  cuts := cutsS
  S80 := W236.S0
  S8E := W236.S1
  S81 := W236.S1
  S11 := W251.S0
  S1E := W251.S0
  w8 := W236
  w1 := W251
  s8 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  s1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  sE := ⟨rfl, rfl, rfl, rfl, rfl⟩
  al := ⟨rfl, rfl, rfl⟩
  e := fillC_e.1
  o := fillC_e.2
  sz := by decide

end

end ProverX64V3Clmul.Whir.Project.Body
