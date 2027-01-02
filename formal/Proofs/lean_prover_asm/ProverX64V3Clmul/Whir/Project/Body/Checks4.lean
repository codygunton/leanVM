module

public import ProverX64V3Clmul.Whir.Project.Body.Checks1
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Body.Checks1
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the code between the sweeps

The walks from the setup to the first sweep and from a sweep to the next (`W…`), and the kernel's checks of their edges (`e…`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

/-- The jumps between the sweeps and their targets. -/
def jl2 : List (Nat × Nat) := [(3323, 4007), (3361, 3370), (3369, 4007)]

sym_walk W3316 := run code jl2 cutsS c3316.i c3316.S
sym_walk W3362 := run code jl2 cutsS c3362.i c3362.S

/-- `c3370` from the setup, with the number of blocks and the ring's place as the code computes them. -/
def c3370b : Cut2 := cut 3370 [] [] [] (rT ++ [(.rdx, .var 113), (.rcx, .var 114)]) (loc 88 (.var 112) :: loc 120 (.var 111) :: sw.filter fun w ↦ !(Nat.beq w.off 96 || Nat.beq w.off 128)) vC

def s3316 : List (Nat × Sym) := [(111, .bin .add .W64 (.lit 18446744073709551496) (.var 35)), (112, .bin .shr .W64 (.var 69) (.lit 10)), (113, .bin .shr .W64 (.bin .add .W64 (.bin .shr .W64 (.var 69) (.lit 10)) (.lit 31)) (.lit 5)), (114, .lit 32), (115, .lit 0)]
def s3362 : List (Nat × Sym) := [(113, .bin .sub .W64 (.var 113) (.lit 1)), (114, .bin .add .W64 (.lit 32) (.var 114)), (115, .bin .add .W64 (.lit 32) (.var 115))]

end

public section

theorem e3316 : edgeC 11984 s3316 c3316 c3370b W3316.S1 = true := by decide +kernel
theorem r3370 : recutOk c3370b c3370 [] [(0, 96), (0, 128)] = true := by decide +kernel
theorem e3362a : edgeC 11984 s3362 c3362 c3370 W3362.S0 = true := by decide +kernel
theorem e3362b : edgeC 11984 [] c3362 c4007 W3362.S0 = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Body
