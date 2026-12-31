module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public import Bridge.ProverAsm.Statement.Runtime.Setup

/-!
# The symbolic state of the read functions' walks

Regions: `0` the function's frame, `1` the `Vec` it grows (24 bytes), `2` `OS_FUNCTIONS`; read only, `3` and `4` the
GOT slots of `read` and `__errno_location`, `5` std's OS-error table, then the walk's own.
-/

namespace ProverAsm.Runtime.Topo.Read

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.HashSet

@[expose] public section

/-- The regions' labels. -/
def ioLabs : List (Label × Nat) :=
  [(hrkOsFunctions, 2), (gotLabel "read", 3), (gotLabel "__errno_location", 4), (hrkOsTable, 5)]

/-- What the code finds there: two functions of the C library, and `is_interrupted` in the table. -/
def ioKn : List Write :=
  [⟨3, 0, 8, .label "read"⟩, ⟨4, 0, 8, .label "__errno_location"⟩, ⟨5, 16, 8, .label hrkIsInterrupted⟩]

/-- **A walk's state**, for a frame of `F` bytes: `ys` the sizes of the walk's own regions, `lx` their labels, `kx` more
known words. -/
def iocut (F : Nat) (ys : List Nat) (regs : List (Reg64 × Sym)) (lx : List (Label × Nat) := [])
    (kx : List Write := []) : SState :=
  wst ((F + 8) :: 24 :: 8 :: 8 :: 8 :: 24 :: ys) (List.range' 3 (ys.length + 3)) regs (ioLabs ++ lx) (ioKn ++ kx)

end

end ProverAsm.Runtime.Topo.Read
