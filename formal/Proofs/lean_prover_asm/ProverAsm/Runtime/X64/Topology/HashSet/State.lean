module

public import Elf.X64.Sym.Walk

/-!
# The symbolic state of the hash set's walks

Region 0 is the frame, then the ranges a walk writes, then those it only reads.
-/

namespace ProverAsm.Runtime.Topo.HashSet

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **A walk's state**: the regions' sizes (`ro` the read-only ones) and what is known of the registers. -/
def wst (sizes ro : List Nat) (regs : List (Reg64 × Sym)) (labs : List (Label × Nat) := [])
    (kn : List Write := []) (al : List (Sym × Nat × Int) := []) (bd : List (Sym × Nat) := []) : SState :=
  { init sizes regs labs bd al with roRegions := ro, known := kn }

/-- Region `r` is aligned to 16 bytes. -/
def al16 (r : Nat) : Sym × Nat := (.bin .and .W64 (.ptr r 0) (.lit 15), 1)

/-- `x + y`. -/
def addS (x y : Sym) : Sym := .bin .add .W64 x y

end

end ProverAsm.Runtime.Topo.HashSet
