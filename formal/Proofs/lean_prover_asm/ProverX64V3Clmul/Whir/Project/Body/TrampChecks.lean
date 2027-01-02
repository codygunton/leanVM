module

public import ProverX64V3Clmul.Whir.Project.Body.Enter
public import ProverX64V3Clmul.Whir.Project.Body.Close
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Calls
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure0
import ProverAsm.Heavy

/-!
# The job of `Terms::project`: its trampoline's code

The cuts at a task (`tT`) and at the closure's return (`tB`). Regions `1`, `2`, `3`: the data's word, the trampoline's closure and the output's word; region `4` at `tB`: the task's place in the output.
Ghosts: `18` to `20` the regions' places, `21` the closure `f`, `22` the output, `23`, `24` the claim's tasks; `25` the task, `26` its place's offset, `27` the next task,
`31` the task's place.
-/

namespace ProverX64V3Clmul.Whir.Project.Tramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.BasisTermsClosure0

set_option Elab.async false

@[expose] public section

def Lt : Walk.Lay where
  F := 80
  ro := [(18, 8), (19, 16), (20, 8)]
  words := [⟨0, 80, 8, .var 16⟩, ⟨1, 0, 8, .var 19⟩, ⟨2, 0, 8, .var 20⟩, ⟨2, 8, 8, .var 21⟩, ⟨3, 0, 8, .var 22⟩]

def pushT : List Write := [⟨0, 72, 8, .var 7⟩, ⟨0, 64, 8, .var 15⟩, ⟨0, 56, 8, .var 14⟩, ⟨0, 48, 8, .var 13⟩, ⟨0, 40, 8, .var 12⟩, ⟨0, 32, 8, .var 1⟩]
def regT : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .var 24), (.r12, .var 26), (.r14, .ptr 0 8), (.r15, .var 19)]
def alT : List (Sym × Nat × Int) := [(.var 19, 2, 0), (.var 20, 3, 0)]

def t0 : Cut2 := Lt.cut 0 [] [] [] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0), (.rsi, .var 23), (.rdx, .var 24), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
  [] [] alT
def tT : Cut2 := Lt.cut 17 [] [] [] (regT ++ [(.rdx, .var 25)]) pushT [] alT (ret := 24)
def tB : Cut2 := Lt.cut 24 [] [] [(31, 24)] (regT ++ [(.rbp, .var 22), (.r13, .var 27)]) pushT []
  (alT ++ [(.bin .add .W64 (.var 22) (.var 26), 4, 0)])

/-- `tB` before the task's place is a region of its own. -/
def tR : Cut2 := Lt.cut 24 [] [] [] (regT ++ [(.rbp, .var 22), (.r13, .var 27)]) pushT [] alT

def jlT : List (Nat × Nat) := [(10, 32), (31, 17)]
def cutsT : List Nat := [17, 24]

sym_walk w0 := run code jlT cutsT t0.i t0.S
sym_walk wT := run code jlT cutsT tT.i tT.S
sym_walk wB := run code jlT cutsT tB.i tB.S

end

public section

theorem e0 : edgeC 80 [(25, .var 23), (26, Body.sz24 23)] t0 tT w0.S1 = true := by decide +kernel
theorem eT : callC 80 [(27, .bin .add .W64 (.var 25) (.lit 1)), (31, .bin .add .W64 (.var 22) (.var 26))] [] tT tR wT.S0 [] [(0, 0, 32)] = true ∧ wT.S0.reg .rsp = some (.ptr 0 0) ∧
    wT.S0.reg .rdi = some (.ptr 0 8) ∧ wT.S0.reg .rsi = some (.var 21) ∧ wT.S0.reg .rdx = some (.var 25) := by decide +kernel
theorem rB : recutOk tR tB [] [] = true := by decide +kernel
theorem eB : edgeC 80 [(25, .var 27), (26, .bin .add .W64 (.lit 24) (.var 26))] tB tT wB.S0 [(4, 0, 24)] = true := by decide +kernel
theorem xB : exitOk 80 tB.toCut wB.S1 (.var 16) [(0, 0, 80), (4, 0, 24)] = true := by decide +kernel
theorem zB : ∀ S ∈ [wB.S0, wB.S1], wal S 4 = true ∧ ∀ i < 3, wok S 4 (8 * i) = true ∧ wat S 4 (8 * i) = .load 0 (8 + 8 * i) 8 := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Tramp
