module

public import ProverX64V3Clmul.Whir.Project.Body.Cuts3
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Body.Cuts3
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the code of the setup

The walks up to the sweeps (`W…`), the ghosts that each edge sets (`s…`), and the kernel's checks of the edges (`e…`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

/-- Kraken's numbering of the closure's directives: the walks' jump table. -/
abbrev jt : List (Nat × Nat) := jumpTable code

sym_walk W0 := run code jt cutsS c0.i c0.S
sym_walk WQf := run code jt cutsS (cQ false).i (cQ false).S
sym_walk WQt := run code jt cutsS (cQ true).i (cQ true).S
sym_walk W56 := run code jt cutsS c56.i c56.S
sym_walk W74 := run code jt cutsS c74.i c74.S
sym_walk W83 := run code jt cutsS c83.i c83.S
sym_walk W104 := run code jt cutsS c104.i c104.S
sym_walk W165 := run code jt cutsS c165.i c165.S
sym_walk W191 := run code jt cutsS c191.i c191.S
sym_walk W204 := run code jt cutsS c204.i c204.S
sym_walk W217 := run code jt cutsS c217.i c217.S
sym_walk W256 := run code jt cutsS c256.i c256.S
sym_walk W289 := run code jt cutsS c289.i c289.S
sym_walk W295 := run code jt cutsS c295.i c295.S
sym_walk W299 := run code jt cutsS c299.i c299.S
sym_walk W361 := run code jt cutsS c361.i c361.S

/-- The value of a register at a leaf. -/
def rv (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

def sQ (S : SState) : List (Nat × Sym) := [(62, rv S .r14), (63, rv S .r9), (69, rv S .rdx)]
def s56 (S : SState) : List (Nat × Sym) := [(67, rv S .rbx), (68, wat S 0 424)]
def s74 : List (Nat × Sym) := [(64, rv W74.S0 .rcx), (65, rv W74.S0 .rsi)]
def s83 : List (Nat × Sym) := [(66, rv W83.S4 .r15)]
def sFill (S : SState) (j : Nat) : List (Nat × Sym) := [(110, .var j), (111, rv S .rdx), (112, rv S .rax)]

end

public section

theorem e0t : edgeC 11984 [] c0 (cD true) W0.S1 = true := by decide +kernel
theorem e0f : edgeC 11984 [] c0 (cD false) W0.S2 = true := by decide +kernel
theorem dv : ∀ b : Bool, ProjectClosure0.code[(cD b).i]? = some (divDir (if b then .W32 else .W64) .rcx) ∧ edgeC 11984 [] (cD b) (cQ b) (afterDiv 60 61 (cD b).S) = true ∧ stFree (some 60) (cD b).S = true ∧
    stFree (some 61) (cD b).S = true ∧ (cD b).S.reg .rdx = some (.lit 0) ∧ (cD b).S.reg .rax = some (if b then .un .trunc .W32 (.var 24) else .var 24) ∧
    (cD b).S.reg .rcx = some (.var 25) ∧ (cQ b).i = (cD b).i + 1 ∧ (cD b).rs.all (fun p ↦ p.1 != 60 && p.1 != 61) = true := by
  intro b; cases b <;> decide +kernel
theorem eQf : edgeC 11984 (sQ WQf.S3) (cQ false) c56 WQf.S3 = true := by decide +kernel
theorem eQt : edgeC 11984 (sQ WQt.S3) (cQ true) c56 WQt.S3 = true := by decide +kernel
theorem e56a : edgeC 11984 (s56 W56.S0) c56 c74 W56.S0 = true := by decide +kernel
theorem e56b : edgeC 11984 (s56 W56.S1) c56 c74 W56.S1 = true := by decide +kernel
theorem e56c : edgeC 11984 (s56 W56.S2) c56 c74 W56.S1 = true := by decide +kernel
theorem e74 : edgeC 11984 s74 c74 c83 W74.S0 = true := by decide +kernel
theorem e83 : callC 11984 s83 [(.rax, 70)] c83 c104 W83.S4 [] [] = true ∧ W83.S4.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem e104a : edgeC 11984 [(110, .var 70)] c104 c165 W104.S2 = true := by decide +kernel
theorem e104b : edgeC 11984 (sFill W104.S3 70) c104 c148 W104.S3 = true := by decide +kernel
theorem e104c : edgeC 11984 (sFill W104.S4 70) c104 c124 W104.S4 = true := by decide +kernel
theorem e165 : callC 11984 [] [(.rax, 71)] c165 c191 W165.S0 [(33, 0, 24)] [] = true ∧ W165.S0.reg .rsp = some (.ptr 0 0) ∧ W165.S0.reg .rdi = some (.lit 1536) := by decide +kernel
theorem e191 : callC 11984 [(110, .bin .add .W64 (.var 71) (.lit 1512))] [] c191 c204 W191.S1 [] [] = true ∧ W191.S1.reg .rsp = some (.ptr 0 0) ∧ W191.S1.reg .rdi = some (.var 71) ∧
    W191.S1.reg .rdx = some (.lit 1512) ∧ W191.S1.reg .rsi = some (.lit 0) := by decide +kernel
theorem e204 : callC 11984 [] [(.rax, 72)] c204 c217 W204.S0 [(33, 0, 24)] [] = true ∧ W204.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem e217a : edgeC 11984 [(110, .var 72)] c217 c256 W217.S1 = true := by decide +kernel
theorem e217b : edgeC 11984 (sFill W217.S2 72) c217 c251 W217.S2 = true := by decide +kernel
theorem e217c : edgeC 11984 (sFill W217.S3 72) c217 c236 W217.S3 = true := by decide +kernel
theorem e256 : callC 11984 [] [(.rax, 73)] c256 c289 W256.S0 [(33, 0, 32)] [] = true ∧ W256.S0.reg .rsp = some (.ptr 0 0) ∧ W256.S0.reg .rdi = some (.lit 1544) := by decide +kernel
theorem e289 : edgeC 11984 [] c289 c295 W289.S1 = true := by decide +kernel
theorem e295 : callC 11984 [] [(.rax, 74)] c295 c299 W295.S0 [(33, 0, 8)] [] = true ∧ W295.S0.reg .rsp = some (.ptr 0 0) ∧ W295.S0.reg .rdi = some (.lit 24) := by decide +kernel
theorem e299 : edgeC 11984 [] c299 c361 W299.S0 = true := by decide +kernel
theorem e361 : callC 11984 [(76, wat W361.S0 0 312)] [] c361 c3316 W361.S0 [(33, 0, 24)] [(0, 3744, 11936)] = true ∧ W361.S0.reg .rsp = some (.ptr 0 0) ∧
    W361.S0.reg .rdi = some (.ptr 0 3744) ∧ W361.S0.reg .rdx = some (.lit 8192) ∧ W361.S0.reg .rsi = some (.lit 0) := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Body
