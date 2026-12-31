module

public import Elf.X64.Sym.Walk
public import ProverAsm.Runtime.X64.Topology.Stat.Contract

/-!
# The symbolic state of the walks of `Topology/Stat`

Regions: `0` the frame and the return address; the function's result, if it has one; `OS_FUNCTIONS`, 8 bytes, and
`STATX_SAVED_STATE`, one byte; a window on a heap block, if there is one; then what the code only reads: five GOT slots
of the C library, std's table, `exists`' jump table, `decode_error_kind`'s table, the constant message, the empty path,
three GOT slots of the runtime's; last the thread's `errno`, after a call of `__errno_location`.

`statx`'s slot holds `.var 0`: the function's address, or `0`.
-/

namespace ProverAsm.Runtime.Topo.Stat

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The path of no bytes that `buffer_capacity_required` hands to `try_statx`. -/
def emptyPath : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.126"

/-- The read-only regions' labels and sizes. -/
def roL : List (Label × Nat) :=
  [(gotLabel "__errno_location", 8), (gotLabel "stat64", 8), (gotLabel "fstat64", 8), (gotLabel "lseek64", 8),
    (gotLabel "statx", 8), (hrkOsTable, 24), (".LJTI1108_0", 16), (decodeKindTable, 122), (nulMsgLabel, 24),
    (emptyPath, 1), (gotLabel "memcpy", 8), (gotLabel "free", 8), (gotLabel "syscall", 8)]

/-- The labels, `o` the region of `OS_FUNCTIONS` and `n` the first read-only one. -/
def labs (o n : Nat) : List (Label × Nat) :=
  [(hrkOsFunctions, o), (statxStateLabel, o + 1), (gotLabel "__errno_location", n), (gotLabel "stat64", n + 1),
    (gotLabel "fstat64", n + 2), (gotLabel "lseek64", n + 3), (gotLabel "statx", n + 4), (hrkOsTable, n + 5),
    (".LJTI1108_0", n + 6), (decodeKindTable, n + 7), (nulMsgLabel, n + 8), (emptyPath, n + 9),
    (gotLabel "memcpy", n + 10), (gotLabel "free", n + 11), (gotLabel "syscall", n + 12)]

/-- What the read-only regions hold. -/
def roKn (n : Nat) : List Write :=
  [⟨n, 0, 8, .label "__errno_location"⟩, ⟨n + 1, 0, 8, .label "stat64"⟩, ⟨n + 2, 0, 8, .label "fstat64"⟩,
    ⟨n + 3, 0, 8, .label "lseek64"⟩, ⟨n + 4, 0, 8, .var 0⟩, ⟨n + 5, 8, 8, .label decodeKindLabel⟩,
    ⟨n + 10, 0, 8, .label "memcpy"⟩, ⟨n + 11, 0, 8, .label "free"⟩, ⟨n + 12, 0, 8, .label "syscall"⟩]

/-- **A walk's state**: a frame of `F` bytes, the sizes of the result and of the window, `errno` if `e`. -/
def stS (F : Nat) (out win : List Nat) (regs : List (Reg64 × Sym)) (bounds : List (Sym × Nat) := [])
    (kn : List Write := []) (e : Bool := false) : SState :=
  { init ((F + 8) :: ((out ++ [8, 1]) ++ win) ++ (roL.map (·.2) ++ if e then [4] else [])) regs
      (labs (out.length + 1) (out.length + win.length + 3)) bounds [] with
    known := kn ++ roKn (out.length + win.length + 3)
    roRegions := List.range' (out.length + win.length + 3) (13 + if e then 1 else 0) }

/-- The error of a code that the code reads in `errno`, region `r`. -/
def errOf (r : Nat) : Sym :=
  .bin .or .W64 (.bin .shl .W64 (.un (.sext .W32) .W64 (.load r 0 4)) (.lit 32)) (.lit 2)

end

end ProverAsm.Runtime.Topo.Stat
