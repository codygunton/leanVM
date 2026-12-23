module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Cuts
public import ProverAsm.Bus.X64.Sort.QsK.SsSym

/-!
# `quicksort<Range<usize>>`'s small sort: the inlined `sort4_stable`s' picks

As `SsUU.Picks`, for ranges compared by their start: two comparisons pick `a`, `b` of the first two and `c`, `d` of
the last two (`v[1] < v[0]`, `v[3] < v[2]`), two more the minimum, the maximum and the two between
(`unknown_left`, `unknown_right`). The code picks by an index `16 c` of a compare's byte and by nested `cmov`s; the
terms below are the walks' (`SsRng.Walks`), over the region `r` of the four elements and the addresses of `a` to `d`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Sort.QsK.Ss (kx)

@[expose] public section

/-- `v[1] < v[0]`, `v[3] < v[2]`, by their starts. -/
def c1 (r : Nat) : SBool := .cmp .ult .W64 (.load r 16 8) (.load r 0 8)
def c2 (r : Nat) : SBool := .cmp .ult .W64 (.load r 48 8) (.load r 32 8)

/-- A flag as a byte, `16` times. -/
def b16 (c : SBool) : Sym := .bin .shl .W32 (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))) (.lit 4)

/-- `16` times the indices of `a`, `b`, `c - 2`, `d` in the group. -/
def iA (r : Nat) : Sym := b16 (c1 r)
def iB (r : Nat) : Sym := b16 (.not (c1 r))
def iC (r : Nat) : Sym :=
  .bin .shl .W32 (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (c2 r) (.lit 1) (.lit 0)))) (.lit 4)
def iD (r : Nat) : Sym := .bin .shl .W32 (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite (c2 r) (.lit 1) (.lit 0)))
  (.lit 3)) (.lit 4)

/-- `c < a`, `d < b`, by their starts. -/
def c3 (r : Nat) : SBool := .cmp .ult .W64 (kx r 32 (iC r) 0) (kx r 0 (iA r) 0)
def c4 (r : Nat) : SBool := .cmp .ult .W64 (kx r 0 (iD r) 0) (kx r 0 (iB r) 0)

/-- The minimum, `unknown_left`, `unknown_right`, the maximum, from the addresses of `a` to `d`. -/
def minU (r : Nat) (pa pc : Sym) : Sym := .ite (c3 r) pc pa
def ulU (r : Nat) (pa pb pc : Sym) : Sym := .ite (c3 r) pa (.ite (c4 r) pc pb)
def urU (r : Nat) (pb pc pd : Sym) : Sym := .ite (c4 r) pd (.ite (c3 r) pb pc)
def maxU (r : Nat) (pb pd : Sym) : Sym := .ite (.not (c4 r)) pd pb

/-- The first group's addresses, from `v` (ghost 20). -/
def pA1 : Sym := .bin .add .W64 (.var 20) (iA 1)
def pB1 : Sym := .bin .add .W64 (.var 20) (iB 1)
def pC1 : Sym := .bin .add .W64 (.lit 32) (.bin .add .W64 (.var 20) (iC 1))
def pD1 : Sym := .bin .add .W64 (.var 20) (iD 1)

/-- `v + 16 h`. -/
def vHs : Sym := .bin .add .W64 (.var 20) (sh4 (.var 31))

/-- The second group's, from `v + 16 h`. -/
def pA2 : Sym := .bin .add .W64 vHs (iA 1)
def pB2 : Sym := .bin .add .W64 vHs (iB 1)
def pC2 : Sym := .bin .add .W64 (.lit 32) (.bin .add .W64 (iC 1) vHs)
def pD2 : Sym := .bin .add .W64 vHs (iD 1)

/-- The fifth comparison, `unknown_right < unknown_left` (regions `ur` and `ul`), by their starts. -/
def c5 (ur ul : Nat) : SBool := .cmp .ult .W64 (.load ur 0 8) (.load ul 0 8)

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
