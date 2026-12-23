module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Cuts
public import ProverAsm.Bus.X64.Sort.InsUU.Facts
public import ProverAsm.Bus.X64.Sort.QsK.SsSym

/-!
# `quicksort<(usize, usize)>`'s small sort: the inlined `sort4_stable`s' picks

From `8` elements each half's first four are sorted by an inlined `sort4_stable`, as `SmallP`'s: two comparisons pick
`a`, `b` of the first two and `c`, `d` of the last two (`v[1] < v[0]`, `v[3] < v[2]`), two more the minimum, the
maximum and the two between (`unknown_left`, `unknown_right`). The code picks by an index `16 c` of a compare's byte
`c` (`zx8`, `z4`) and by nested `cmov`s; the terms below are the walks' (`SsUU.Walks`), over the region `r` of the four
elements and the addresses of `a` to `d`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Sort.QsK.Ss (addL)

@[expose] public section

/-- The code's compare of the pairs at bytes `o1` and `o2` of region `r`, `v[o1] < v[o2]`, as a byte. -/
def cB (r o1 o2 : Nat) : Sym := InsUU.lessF (.load r o1 8) (.load r (o1 + 8) 8) (.load r o2 8) (.load r (o2 + 8) 8)

/-- A byte, zero-extended. -/
def zx8 (c : Sym) : Sym := .un (.zext .W8) .W32 c

/-- `16` times a byte. -/
def z4 (c : Sym) : Sym := .bin .shl .W32 (zx8 c) (.lit 4)

/-- `v[1] < v[0]`, `v[3] < v[2]`. -/
def c1 (r : Nat) : Sym := cB r 16 0
def c2 (r : Nat) : Sym := cB r 48 32

/-- `16` times the indices of `a`, `b`, `c - 2`, `d` in the group. -/
def iA (r : Nat) : Sym := z4 (c1 r)
def iB (r : Nat) : Sym := z4 (.bin .merge .W8 (zx8 (c1 r)) (.bin .xor .W8 (zx8 (c1 r)) (.lit 1)))
def iC (r : Nat) : Sym := z4 (c2 r)
def iD (r : Nat) : Sym := .bin .shl .W32 (.bin .xor .W32 (zx8 (c2 r)) (.lit 3)) (.lit 4)

/-- Word `w` of the pair at byte `o` plus the index `i` of region `r`. -/
def kx (r o : Nat) (i : Sym) (w : Nat) : Sym := .loadx r (o + 8 * w) i 8

/-- The code's compare of two pairs by their words. -/
def ltK (x y : Nat → Sym) : Sym := InsUU.lessF (x 0) (x 1) (y 0) (y 1)

/-- A byte tested: zero. -/
def tz (f : Sym) : SBool := .cmp .eq .W8 (.bin .and .W8 f f) (.lit 0)

/-- `c < a`. -/
def c3 (r : Nat) : SBool := .not (tz (ltK (kx r 32 (iC r)) (kx r 0 (iA r))))

/-- Not `d < b`. -/
def c4n (r : Nat) : SBool := tz (ltK (kx r 0 (iD r)) (kx r 0 (iB r)))

/-- `d < b`. -/
def c4 (r : Nat) : SBool := .not (c4n r)

/-- The minimum, `unknown_left`, `unknown_right`, the maximum, from the addresses of `a` to `d`. -/
def minU (r : Nat) (pa pc : Sym) : Sym := .ite (c3 r) pc pa
def ulU (r : Nat) (pa pb pc : Sym) : Sym := .ite (c3 r) pa (.ite (c4 r) pc pb)
def urU (r : Nat) (pb pc pd : Sym) : Sym := .ite (c4 r) pd (.ite (c3 r) pb pc)
def maxU (r : Nat) (pb pd : Sym) : Sym := .ite (c4n r) pd pb

/-- The first group's addresses, from `v` (ghost 20). -/
def pA1 : Sym := .bin .add .W64 (.var 20) (iA 1)
def pB1 : Sym := .bin .add .W64 (.var 20) (iB 1)
def pC1 : Sym := addL (.bin .add .W64 (.var 20) (iC 1)) 32
def pD1 : Sym := .bin .add .W64 (.var 20) (iD 1)

/-- `v + 16 h`. -/
def vHs : Sym := .bin .add .W64 (.var 20) (sh4 (.var 31))

/-- The second group's, from `v + 16 h`. -/
def pA2 : Sym := .bin .add .W64 vHs (iA 2)
def pB2 : Sym := .bin .add .W64 vHs (iB 2)
def pC2 : Sym := addL (.bin .add .W64 (iC 2) vHs) 32
def pD2 : Sym := .bin .add .W64 (iD 2) vHs

/-- The compare of the pairs at the bases of regions `x` and `y`. -/
def cR (x y : Nat) : Sym := InsUU.lessF (.load x 0 8) (.load x 8 8) (.load y 0 8) (.load y 8 8)

/-- The fifth comparison, at `q1` and `q2`: `unknown_right < unknown_left` (regions `ur` and `ul`), tested. -/
def c5 (ur ul : Nat) : SBool := .not (tz (cR ur ul))

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
