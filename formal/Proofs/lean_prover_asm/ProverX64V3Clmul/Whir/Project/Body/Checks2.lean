module

public import ProverX64V3Clmul.Whir.Project.Body.Checks1
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Body.Checks1
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the code of the setup's allocations

The walks between the allocations (`W…`), the kernel's checks of the edges (`e…`), and the ways to the exits after a refused allocation (`n…`, `N…`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

sym_walk W165 := run code jl0 cutsP c165.i c165.S
sym_walk W191 := run code jl0 cutsP c191.i c191.S
sym_walk W198 := run code jl0 cutsP c198.i c198.S
sym_walk W204 := run code jl0 cutsP c204.i c204.S
sym_walk W217 := run code jl0 cutsP c217.i c217.S
sym_walk W256 := run code jl0 cutsP c256.i c256.S
sym_walk W289 := run code jl0 cutsP c289.i c289.S
sym_walk W295 := run code jl0 cutsP c295.i c295.S
sym_walk W299 := run code jl0 cutsP c299.i c299.S
sym_walk W361 := run code jl0 cutsP c361.i c361.S
sym_walk N177 := run code jl0 cutsS (cN 177 180 r8).i (cN 177 180 r8).S
sym_walk N264 := run code jl0 cutsS (cN 264 267 r8).i (cN 264 267 r8).S
sym_walk N4899 := run code jl0 cutsS (cN 4899 4903).i (cN 4899 4903).S
sym_walk N4906 := run code jl0 cutsS (cN 4906 4910).i (cN 4906 4910).S
sym_walk N4915 := run code jl0 cutsS (cN 4915 4919).i (cN 4915 4919).S

end

public section

theorem e165 : callC 11984 [] [(.rax, 71)] c165 c191 W165.S0 [(33, 0, 24)] [] = true ∧ W165.S0.reg .rsp = some (.ptr 0 0) ∧ W165.S0.reg .rdi = some (.lit 1536) := by decide +kernel
theorem e191 : edgeC 11984 [(110, .bin .add .W64 (.var 71) (.lit 1512))] c191 c198 W191.S1 = true := by decide +kernel
theorem e198 : callC 11984 [] [] c198 c204 W198.S0 [(33, 0, 24)] [] = true ∧ W198.S0.reg .rsp = some (.ptr 0 0) ∧ W198.S0.reg .rdi = some (.var 71) ∧
    W198.S0.reg .rdx = some (.lit 1512) ∧ W198.S0.reg .rsi = some (.lit 0) := by decide +kernel
theorem e204 : callC 11984 [] [(.rax, 72)] c204 c217 W204.S1 [(33, 0, 24)] [] = true ∧ W204.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem e217a : edgeC 11984 [(110, .var 72)] c217 c256 W217.S1 = true := by decide +kernel
theorem e217b : edgeC 11984 (sFill W217.S2 72) c217 c251 W217.S2 = true := by decide +kernel
theorem e217c : edgeC 11984 (sFill W217.S3 72) c217 c236 W217.S3 = true := by decide +kernel
theorem e256 : callC 11984 [] [(.rax, 73)] c256 c289 W256.S0 [(33, 0, 32)] [] = true ∧ W256.S0.reg .rsp = some (.ptr 0 0) ∧ W256.S0.reg .rdi = some (.lit 1544) := by decide +kernel
theorem e289 : edgeC 11984 [] c289 c295 W289.S1 = true := by decide +kernel
theorem e295 : callC 11984 [] [(.rax, 74)] c295 c299 W295.S0 [(33, 0, 8)] [] = true ∧ W295.S0.reg .rsp = some (.ptr 0 0) ∧ W295.S0.reg .rdi = some (.lit 24) := by decide +kernel
theorem e299 : edgeC 11984 [] c299 c361 W299.S0 = true := by decide +kernel
theorem e361 : callC 11984 [(76, wat W361.S0 0 312)] [] c361 c3316 W361.S0 [(33, 0, 24)] [(0, 3744, 11936)] = true ∧ W361.S0.reg .rsp = some (.ptr 0 0) ∧
    W361.S0.reg .rdi = some (.ptr 0 3744) ∧ W361.S0.reg .rdx = some (.lit 8192) ∧ W361.S0.reg .rsi = some (.lit 0) := by decide +kernel
theorem n191 : edgeC 11984 [] c191 (cN 177 180 r8) W191.S0 = true := by decide +kernel
theorem n217 : edgeC 11984 [] c217 (cN 4906 4910) W217.S0 = true := by decide +kernel
theorem n289 : edgeC 11984 [] c289 (cN 264 267 r8) W289.S0 = true := by decide +kernel
theorem n299 : edgeC 11984 [] c299 (cN 4915 4919) W299.S1 = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Body
