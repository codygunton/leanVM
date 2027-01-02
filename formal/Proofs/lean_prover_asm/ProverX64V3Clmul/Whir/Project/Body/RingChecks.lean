module

public import ProverX64V3Clmul.Whir.Project.Body.PjKit
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Body.Jumps
public meta import ProverX64V3Clmul.Whir.Project.Body.PjKit
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the code of a sweep's pass over the ring, but a block's fold

The walks from `c3546` to `c3362` (`R…`), and the kernel's checks of their edges (`h…`) and stores.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

sym_walk R3546 := run code jl cutsY c3546.i c3546.S
sym_walk R3560 := run code jl cutsY c3560.i c3560.S
sym_walk R3564 := run code jl cutsY c3564.i c3564.S
sym_walk R3567 := run code jl cutsY c3567.i c3567.S
sym_walk R3575 := run code jl cutsY c3575.i c3575.S
sym_walk R3581 := run code jl cutsY c3581.i c3581.S
sym_walk R3554 := run code jl cutsY c3554.i c3554.S

def wS : Sym := .bin .add .W64 (.var 76) (.bin .mul .W64 (.bin .shl .W64 (.var 118) (.lit 10)) (.lit 8))
def r3581 : List (Nat × Sym) := [(111, el 58 (.bin .add .W64 (.var 62) (.var 118)))]
def n3581 : List (Nat × Sym) := [(110, .bin .add .W64 (.var 118) (.lit 1))]
def r3644 : List (Nat × Sym) := n3581 ++ [(145, wS)]

end

public section

theorem h3546 : edgeC 11984 [(118, .var 115)] c3546 c3560 R3546.S0 = true := by decide +kernel
theorem h3560 : edgeC 11984 [] c3560 c3567 R3560.S0 = true ∧ edgeC 11984 [(127, .bin .add .W64 (.var 68) (.var 118))] c3560 c3564 R3560.S0 = true := by decide +kernel
theorem h3564 : edgeC 11984 r3581 c3564 c3581 R3564.S0 = true ∧ edgeC 11984 [] c3564 c3567 R3564.S0 = true := by decide +kernel
theorem h3567 : callC 11984 [] [] c3567 c3575 R3567.S0 [] [(0, 0, 8)] = true ∧ R3567.S0.reg .rsp = some (.ptr 0 0) ∧ R3567.S0.reg .rdi = some (.var 73) ∧ R3567.S0.reg .rsi = some (.lit 1) ∧
    R3567.S0.reg .rdx = some (.var 74) ∧ R3567.S0.reg .rcx = some (.lit 1) ∧ R3567.S0.reg .r8 = some (.var 71) ∧ R3567.S0.reg .r9 = some (.lit 64) := by decide +kernel
theorem h3575 : edgeC 11984 r3581 c3575 c3581 R3575.S0 = true := by decide +kernel
theorem h3581 : edgeC 11984 n3581 c3581 c3554 R3581.S1 = true ∧ edgeC 11984 n3581 c3581 c3554 R3581.S2 [(35, 0, 24)] = true ∧ edgeC 11984 r3644 c3581 (c3644 0) R3581.S5 [(35, 0, 24)] = true := by decide +kernel
theorem h3554 : edgeC 11984 [] c3554 c3362 R3554.S0 = true ∧ edgeC 11984 [(118, .var 110)] c3554 c3560 R3554.S0 = true := by decide +kernel
/-- **The mass grows** by the block's entry of `e_hi`. -/
theorem m3581 : wal R3581.S2 35 = true ∧ wal R3581.S5 35 = true ∧ ∀ l < 3, (wok R3581.S2 35 (8 * l) = true ∧ acEq 1 (wat R3581.S2 35 (8 * l)) (xo (.load 35 (8 * l) 8) (.load 33 (8 * l) 8)) = true) ∧
    wok R3581.S5 35 (8 * l) = true ∧ acEq 1 (wat R3581.S5 35 (8 * l)) (xo (.load 35 (8 * l) 8) (.load 33 (8 * l) 8)) = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Body
