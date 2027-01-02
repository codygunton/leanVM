module

public import ProverX64V3Clmul.Whir.Project.Body.Alloc
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Calls
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.BasisProjectionProjection
import ProverAsm.Heavy

/-!
# The drop of a `Projection`: its code

The cuts after each of the first four calls of `free`; the fifth is a jump. Region `1`: the GOT slot of `free`; region `2`: the value, `120` bytes of the caller's frame. Ghosts: `20` to `24` the
places of the five blocks, `25` to `29` the capacities of the five `Vec`s.
-/

namespace ProverX64V3Clmul.Whir.Project.Drop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.BasisProjectionProjection

set_option Elab.async false

@[expose] public section

def Ld : Walk.Lay where
  F := 16
  ro := [(18, 8)]
  labs := [(gotLabel "free", 1)]
  words := [⟨0, 16, 8, .var 16⟩, ⟨1, 0, 8, .label "free"⟩] ++ (List.range 5).flatMap fun i ↦ [⟨2, 24 * i, 8, .var (25 + i)⟩, ⟨2, 24 * i + 8, 8, .var (20 + i)⟩]

def savedR : List (Reg64 × Sym) := [(.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
def d0 : Cut2 := Ld.cut 0 [] [] [(19, 120)] ([(.rsp, .ptr 0 16), (.rdi, .ptr 2 0), (.rbx, .var 1)] ++ savedR) [] (ret := 7)
def dC (i r : Nat) : Cut2 := Ld.cut i [] [] [(19, 120)] ([(.rsp, .ptr 0 8), (.rbx, .ptr 2 0)] ++ savedR) [⟨0, 8, 8, .var 1⟩] (ret := r)

def jlD : List (Nat × Nat) := [(4, 7), (9, 12), (14, 17), (19, 22), (24, 28)]
def cutsD : List Nat := [7, 12, 17, 22, 28]

sym_walk w0 := run code jlD cutsD d0.i d0.S
sym_walk w7 := run code jlD cutsD (dC 7 12).i (dC 7 12).S
sym_walk w12 := run code jlD cutsD (dC 12 17).i (dC 12 17).S
sym_walk w17 := run code jlD cutsD (dC 17 22).i (dC 17 22).S
sym_walk w22 := run code jlD cutsD (dC 22 0).i (dC 22 0).S

end

public section

theorem k0 : callC 16 [] [] d0 (dC 7 12) w0.S1 [] [] = true ∧ w0.S1.reg .rsp = some (.ptr 0 0) ∧ w0.S1.reg .rdi = some (.var 20) := by decide +kernel
theorem k7 : callC 16 [] [] (dC 7 12) (dC 12 17) w7.S1 [] [] = true ∧ w7.S1.reg .rsp = some (.ptr 0 0) ∧ w7.S1.reg .rdi = some (.var 21) := by decide +kernel
theorem k12 : callC 16 [] [] (dC 12 17) (dC 17 22) w12.S1 [] [] = true ∧ w12.S1.reg .rsp = some (.ptr 0 0) ∧ w12.S1.reg .rdi = some (.var 22) := by decide +kernel
theorem k17 : callC 16 [] [] (dC 17 22) (dC 22 0) w17.S1 [] [] = true ∧ w17.S1.reg .rsp = some (.ptr 0 0) ∧ w17.S1.reg .rdi = some (.var 23) := by decide +kernel
theorem k22 : w22.S1.reg .rsp = some (.ptr 0 16) ∧ w22.S1.reg .rdi = some (.var 24) ∧ (∀ r : Reg64, calleeSaved r = true → w22.S1.reg r = some (.var r.idx)) ∧
    w22.S1.mem = [] := by
  refine ⟨by decide +kernel, by decide +kernel, fun r hr ↦ ?_, by decide +kernel⟩
  cases r <;> first | exact absurd hr (by decide) | decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Drop
