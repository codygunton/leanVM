module

public import ProverX64V3Clmul.Whir.Project.Body.Cuts3
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Body.Cuts3
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the code of the setup

The walks from the entry to the first loop (`W…`), the ghosts that each edge sets (`s…`), and the kernel's checks of the edges (`e…`). The blocks that end in a panic or in the exit after a
refused allocation are cuts of their own (`cutsP`, `cN`), so that a walk's calls have one return address.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

/-- The jumps of the setup and their targets. A walk takes any table as a hint and checks each target; the kernel would need 80 s for `jumpTable` of this code in each walk with a jump. -/
def jl0 : List (Nat × Nat) := [
  (15, 4896), (20, 25), (24, 29), (44, 4763), (53, 4758), (55, 4758), (63, 66), (65, 69), (68, 74), (84, 86), (101, 155), (108, 4899), (110, 160), (119, 146),
  (143, 124), (145, 165), (153, 148), (154, 165), (159, 111), (164, 169), (175, 181), (180, 4919), (187, 268), (195, 4903), (197, 208), (212, 275), (218, 4906),
  (224, 256), (232, 251), (247, 236), (249, 256), (255, 251), (261, 283), (267, 4919), (273, 198), (274, 208), (282, 262), (285, 305), (290, 4911), (294, 311),
  (303, 359), (304, 4915), (310, 367), (318, 337), (333, 322), (335, 342), (341, 337), (349, 4915), (400, 3310), (4895, 4919), (4905, 177), (4910, 4919), (4914, 264)]

/-- The cuts of the setup: also the places where the code goes when a check fails, when a number is zero, and when an allocation is refused. -/
def cutsP : List Nat := cutsS ++ [85, 155, 275, 4758, 4763, 4899, 4906, 4915]

/-- The way to the exit after a refused allocation: the place, the return address of the exit's call, and the registers that the code set before. -/
def cN (i r : Nat) (R : List (Reg64 × Sym) := []) : Cut2 := cut i [] [] [] R [] (ret := r)
def r8 : List (Reg64 × Sym) := [(.rdi, .lit 8)]

sym_walk W0 := run code jl0 cutsP c0.i c0.S
sym_walk WQf := run code jl0 cutsP (cQ false).i (cQ false).S
sym_walk WQt := run code jl0 cutsP (cQ true).i (cQ true).S
sym_walk W56 := run code jl0 cutsP c56.i c56.S
sym_walk W74 := run code jl0 cutsP c74.i c74.S
sym_walk W83 := run code jl0 cutsP c83.i c83.S
sym_walk W104 := run code jl0 cutsP c104.i c104.S

/-- The value of a register at a leaf. -/
def rv (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

def sQ (S : SState) : List (Nat × Sym) := [(62, rv S .r14), (63, rv S .r9), (69, rv S .rdx)]
def s56 (S : SState) : List (Nat × Sym) := [(67, rv S .rbx), (68, wat S 0 424)]
def s74 : List (Nat × Sym) := [(64, rv W74.S0 .rcx), (65, rv W74.S0 .rsi)]
def s83 : List (Nat × Sym) := [(66, rv W83.S1 .r15)]
def sFill (S : SState) (j : Nat) : List (Nat × Sym) := [(110, .var j), (111, rv S .rdx), (112, rv S .rax)]

end

public section

theorem e0t : edgeC 11984 [] c0 (cD true) W0.S1 = true := by decide +kernel
theorem e0f : edgeC 11984 [] c0 (cD false) W0.S2 = true := by decide +kernel
theorem dv : ∀ b : Bool, ProjectClosure0.code[(cD b).i]? = some (divDir (if b then .W32 else .W64) .rcx) ∧ edgeC 11984 [] (cD b) (cQ b) (afterDiv 60 61 (cD b).S) = true ∧ stFree (some 60) (cD b).S = true ∧
    stFree (some 61) (cD b).S = true ∧ (cD b).S.reg .rdx = some (.lit 0) ∧ (cD b).S.reg .rax = some (if b then .un .trunc .W32 (.var 24) else .var 24) ∧
    (cD b).S.reg .rcx = some (.var 25) ∧ (cQ b).i = (cD b).i + 1 ∧ (cD b).rs.all (fun p ↦ p.1 != 60 && p.1 != 61) = true := by
  intro b; cases b <;> decide +kernel
theorem eQf : edgeC 11984 (sQ WQf.S2) (cQ false) c56 WQf.S2 = true := by decide +kernel
theorem eQt : edgeC 11984 (sQ WQt.S2) (cQ true) c56 WQt.S2 = true := by decide +kernel
theorem e56a : edgeC 11984 (s56 W56.S0) c56 c74 W56.S0 = true := by decide +kernel
theorem e56b : edgeC 11984 (s56 W56.S1) c56 c74 W56.S1 = true := by decide +kernel
theorem e74 : edgeC 11984 s74 c74 c83 W74.S0 = true := by decide +kernel
theorem e83 : callC 11984 s83 [(.rax, 70)] c83 c104 W83.S1 [] [] = true ∧ W83.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem e104a : edgeC 11984 [(110, .var 70)] c104 c165 W104.S2 = true := by decide +kernel
theorem e104b : edgeC 11984 (sFill W104.S3 70) c104 c148 W104.S3 = true := by decide +kernel
theorem e104c : edgeC 11984 (sFill W104.S4 70) c104 c124 W104.S4 = true := by decide +kernel
theorem n104 : edgeC 11984 [] c104 (cN 4899 4903) W104.S0 = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Body
