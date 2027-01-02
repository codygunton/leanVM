module

public import ProverX64V3Clmul.Whir.Project.Body.Checks1
public import ProverX64V3Clmul.Whir.Project.Body.Fills
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Body.Checks1
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the code from the sweeps to the row

The walks of the row's allocation and its fill (`W…`, `fillR`), and the kernel's checks of the edges (`e…`, `n…`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

/-- The jumps of the row's code and their targets. -/
def jl1 : List (Nat × Nat) := [
  (4015, 4024), (4023, 4919), (4027, 4046), (4038, 4051), (4039, 4017), (4045, 4711), (4053, 4097), (4061, 4088), (4085, 4066), (4087, 4102), (4095, 4090), (4096, 4102),
  (4101, 4106)]

/-- The cuts of the row: also the places that no run reaches. -/
def cutsQ : List Nat := cutsR ++ [4016, 4017, 4046, 4097]

sym_walk W4007 := run code jl1 cutsQ c4007.i c4007.S
sym_walk W4033 := run code jl1 cutsQ c4033.i c4033.S
sym_walk N4017 := run code jl1 cutsS (cN 4017 4023 [(.r13, .lit 8)]).i (cN 4017 4023 [(.r13, .lit 8)]).S
sym_walk W4066 := run code jl1 cutsQ c4066.i c4066.S
sym_walk W4090 := run code jl1 cutsQ c4090.i c4090.S
sym_walk W4102 := run code jl1 cutsQ c4102.i c4102.S

end

public section

theorem e4007 : callC 11984 [] [(.rax, 75)] c4007 c4033 W4007.S1 [] [] = true ∧ W4007.S1.reg .rsp = some (.ptr 0 0) ∧ W4007.S1.reg .rdi = some n53 ∧ W4007.S1.reg .rsi = some (.lit 8) := by decide +kernel
theorem e4033 : edgeC 11984 (sFill W4033.S2 75) c4033 c4066 W4033.S2 = true := by decide +kernel
theorem n4033 : edgeC 11984 [] c4033 (cN 4017 4023 [(.r13, .lit 8)]) W4033.S3 = true := by decide +kernel
theorem e4102 : callC 11984 [] [] c4102 c4114 W4102.S0 [(33, 0, 24)] [(0, 0, 8)] = true ∧ W4102.S0.reg .rsp = some (.ptr 0 0) ∧ W4102.S0.reg .rdi = some (.var 73) ∧
    W4102.S0.reg .rsi = some (.lit 1) ∧ W4102.S0.reg .rdx = some (.var 74) ∧ W4102.S0.reg .rcx = some (.lit 1) ∧ W4102.S0.reg .r8 = some (.var 71) ∧ W4102.S0.reg .r9 = some (.lit 64) := by
  decide +kernel

theorem fillR_e : (edgeC 11984 (σ8 24) c4066 c4066 W4066.S0 [(33, 0, 8 * 24)] = true ∧ edgeC 11984 (σ8 24) c4066 c4102 W4066.S1 [(33, 0, 8 * 24)] = true ∧
    edgeC 11984 (σ8 24) c4066 c4090 W4066.S1 [(33, 0, 8 * 24)] = true ∧ edgeC 11984 (σ1 24) c4090 c4090 W4090.S0 [(33, 0, 24)] = true ∧
    edgeC 11984 (σ1 24) c4090 c4102 W4090.S0 [(33, 0, 24)] = true) ∧
    zeros W4066.S0 24 3 8 = true ∧ zeros W4066.S1 24 3 8 = true ∧ zeros W4066.S1 24 3 8 = true ∧ zeros W4090.S0 24 3 1 = true ∧ zeros W4090.S0 24 3 1 = true := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The row is cleared.** -/
noncomputable def fillR : FillCode 24 3 fx c4066 c4090 c4102 where
  jt := jl1
  cuts := cutsQ
  S80 := W4066.S0
  S8E := W4066.S1
  S81 := W4066.S1
  S11 := W4090.S0
  S1E := W4090.S0
  w8 := W4066
  w1 := W4090
  s8 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  s1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  sE := ⟨rfl, rfl, rfl, rfl, rfl⟩
  al := ⟨rfl, rfl, rfl⟩
  e := fillR_e.1
  o := fillR_e.2
  sz := by decide

end

end ProverX64V3Clmul.Whir.Project.Body
