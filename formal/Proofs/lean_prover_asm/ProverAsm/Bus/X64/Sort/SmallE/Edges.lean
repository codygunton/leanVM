module

public import ProverAsm.Bus.X64.Sort.SmallE.Cuts
public import ProverAsm.Bus.X64.Sort.SmallP.Mem

/-!
# `small_sort_general<(usize, F192)>`'s edges

The ghosts each edge sets (`σ...`), from the leaf's state `S`, and the bytes each leaf writes (`lim...`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A register of a leaf. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- `x - c`, as an addition. -/
def subL (x : Sym) (c : Nat) : Sym := addL x (2 ^ 64 - c)

/-- `x + y`. -/
def addS (x y : Sym) : Sym := .bin .add .W64 x y

/-- Into the presort: the locals, `v[h..)`, the scratch, the scratch's `[h..)`. -/
def σS : List (Nat × Sym) := [(18, spS), (19, vH), (20, .ptr 0 (-1544)), (21, addL spH 64)]

/-- Into `q1`: the minimum, `unknown_left`, `unknown_right`, the maximum. -/
def σQ1 (S : SState) : List (Nat × Sym) := [(22, rg S .rdx), (23, rg S .r15), (24, rg S .r9), (25, rg S .rcx)]

/-- Into `q2`: the locals, the second group's picks and the first's maximum. -/
def σQ2 (S : SState) : List (Nat × Sym) :=
  [(18, spS), (26, rg S .r9), (27, rg S .r13), (28, rg S .rcx), (29, rg S .r10), (30, rg S .rax)]

/-- `tmp`'s last three words, at `8` of region `r`. -/
def σTmp (r : Nat) : List (Nat × Sym) := [(38, .load r 8 8), (39, .load r 16 8), (40, .load r 24 8)]

/-- The left half's registers. -/
def σL (S : SState) : List (Nat × Sym) := [(31, rg S .rdx), (32, rg S .r9), (33, rg S .rcx)]

/-- Into the left half's head: `v[i]`, the scratch's `[i - 1]`. -/
def σLa (S : SState) : List (Nat × Sym) :=
  σL S ++ [(34, addS (.var 5) (x32 (rg S .r9))), (35, addL (addS spS (x32 (rg S .r9))) 32)]

/-- Into the left half's inner loop: the hole's `32 p`, `tmp`'s key, the scratch's `[p - 2]`. -/
def σLb (S : SState) : List (Nat × Sym) :=
  σL S ++ [(36, rg S .r11), (37, rg S .r10), (35, addS spS (rg S .r11))]

/-- Into the left half's hole at `0`. -/
def σLz (S : SState) : List (Nat × Sym) := σL S ++ [(37, rg S .r10), (35, .ptr 0 (-1544))]

/-- The right half's registers. -/
def σR (S : SState) : List (Nat × Sym) := [(32, rg S .rdx), (33, rg S .r9), (41, rg S .r8), (42, rg S .rcx)]

/-- Into the right half's head. -/
def σRa (S : SState) : List (Nat × Sym) :=
  σR S ++ [(34, addS (rg S .r8) (x32 (rg S .rdx))), (35, subL (addS (rg S .rcx) (x32 (rg S .rdx))) 32)]

/-- Into the right half's inner loop. -/
def σRb (S : SState) : List (Nat × Sym) :=
  σR S ++ [(36, rg S .r14), (37, rg S .r10), (35, subL (addS (rg S .rcx) (rg S .r14)) 64)]

/-- Into the right half's hole at `0`. -/
def σRz (S : SState) : List (Nat × Sym) := σR S ++ [(37, rg S .r10), (35, rg S .rcx)]

/-- Into the merge's loop. -/
def σMg (S : SState) : List (Nat × Sym) :=
  [(43, rg S .rdx), (44, rg S .rcx), (45, rg S .r13), (46, rg S .r8), (47, rg S .r9), (48, rg S .r10),
    (49, rg S .rsi)]

/-- Out of the merge's loop. -/
def σOd (S : SState) : List (Nat × Sym) :=
  [(50, rg S .rdx), (51, rg S .rcx), (52, rg S .r13), (53, rg S .r8), (54, rg S .r9)]

/-! ## `sort4_stable`'s picks

In region `r` (the group's four elements, keys at `0`, `32`, `64`, `96`): `a = v[c1]`, `b = v[!c1]` (`c1`, `c2` the
first two comparisons), `c = v[2 + c2]`, `d = v[2 + !c2]`; then the minimum, `unknown_left`, `unknown_right` and the
maximum by `c3 = is_less(c, a)`, `c4 = is_less(d, b)`, from the four addresses `pa`, `pb`, `pc`, `pd`. -/

/-- `32 (b xor 3)`: `d`'s offset. -/
def o32x (c : SBool) : Sym := .bin .shl .W32 (.bin .xor .W32 (bitS c) (.lit 3)) (.lit 5)

/-- `a`'s key. -/
def kA (r : Nat) : Sym := .loadx r 0 (o32 (c1 r)) 8

/-- `b`'s key. -/
def kB (r : Nat) : Sym := .loadx r 0 (o32 (.not (c1 r))) 8

/-- `c`'s key. -/
def kC (r : Nat) : Sym := .loadx r 64 (o32t (c2 r)) 8

/-- `d`'s key. -/
def kD (r : Nat) : Sym := .loadx r 0 (o32x (c2 r)) 8

/-- `is_less(c, a)`. -/
def c3 (r : Nat) : SBool := .cmp .ult .W64 (kC r) (kA r)

/-- `is_less(d, b)`. -/
def c4 (r : Nat) : SBool := .cmp .ult .W64 (kD r) (kB r)

def minS (r : Nat) (pa _pb pc _pd : Sym) : Sym := .ite (c3 r) pc pa

def ulS (r : Nat) (pa pb pc _pd : Sym) : Sym := .ite (c3 r) pa (.ite (c4 r) pc pb)

def urS (r : Nat) (_pa pb pc pd : Sym) : Sym := .ite (c4 r) pd (.ite (c3 r) pb pc)

def maxS (r : Nat) (_pa pb _pc pd : Sym) : Sym := .ite (.not (c4 r)) pd pb

/-- The first group's addresses, from `v`. -/
def pa1 : Sym := addS (.var 5) (o32 (c1 1))
def pb1 : Sym := addS (.var 5) (o32 (.not (c1 1)))
def pc1 : Sym := addS (.lit 64) (addS (.var 5) (o32t (c2 1)))
def pd1 : Sym := addS (.var 5) (o32x (c2 1))

/-- The second group's, from `v + 32 h`. -/
def pa2 : Sym := addS vH (o32 (c1 2))
def pb2 : Sym := addS vH (o32 (.not (c1 2)))
def pc2 : Sym := addS (.lit 64) (addS (o32t (c2 2)) vH)
def pd2 : Sym := addS vH (o32x (c2 2))

/-- The fifth comparison at `q1`: `is_less(unknown_right, unknown_left)` (regions 7, 6). -/
def c5q : SBool := .cmp .ult .W64 (.load 7 0 8) (.load 6 0 8)

/-- At `q2`: regions 6 (`unknown_right`) and 7 (`unknown_left`). -/
def c5r : SBool := .cmp .ult .W64 (.load 6 0 8) (.load 7 0 8)

/-! ## The leaves' registers, by the cut they go to -/

/-- The scratch's `[h]`, as the leaves into the merge and the right half form it. -/
def scH : Sym := addS (.lit 64) spH

/-- `x + c`, the literal first. -/
def addF (c : Nat) (x : Sym) : Sym := addS (.lit c) x

/-- Into the merge: the left run's front the scratch, the right run's `rf`, the left run's back `lb`, the right run's
back the scratch's `[n - 1]`, the output's ends the slice's, `h` steps. -/
def toMg (S : SState) (rf lb : Sym) : Bool :=
  rg S .rdx == .ptr 0 (-1544) && rg S .rcx == rf && rg S .r13 == lb &&
    rg S .r8 == addL (addS spS (x32 (.var 4))) 32 && rg S .r9 == .var 5 &&
    rg S .r10 == addF (2 ^ 64 - 32) (addS (.var 5) (x32 (.var 4))) && rg S .rsi == hS

/-- Into the left half's head: the presorted count, `i`, `32 i`. -/
def toLa (S : SState) (p0 i i32 : Sym) : Bool := rg S .rdx == p0 && rg S .r9 == i && rg S .rcx == i32

/-- Into the right half's head: `i`, `32 i`, `v + 32 h`, the scratch's `[h]`. -/
def toRa (S : SState) (i i32 vh sh : Sym) : Bool :=
  rg S .rdx == i && rg S .r9 == i32 && rg S .r8 == vh && rg S .rcx == sh

/-- Into the left half's inner loop or hole at `0`: `tmp`'s key (R10), the hole's `32 p` (R11). -/
def toLh (S : SState) (r10 r11 : Sym) : Bool :=
  rg S .rdx == .var 31 && rg S .r9 == .var 32 && rg S .rcx == .var 33 && rg S .r10 == r10 && rg S .r11 == r11

/-- The same for the right half (the hole's `32 p` in R14). -/
def toRh (S : SState) (r10 r14 : Sym) : Bool :=
  rg S .rdx == .var 32 && rg S .r9 == .var 33 && rg S .r8 == .var 41 && rg S .rcx == .var 42 && rg S .r10 == r10 &&
    rg S .r14 == r14

/-- The merge's front comparison: the right run's front below the left's. -/
def cF : SBool := .cmp .ult .W64 (.load 3 0 8) (.load 2 0 8)

/-- The merge's back comparison: the right run's back below the left's. -/
def cB : SBool := .cmp .ult .W64 (.load 5 0 8) (.load 4 0 8)

/-- The odd tail's: the left run not spent. -/
def cO : SBool := .cmp .ult .W64 (.var 50) (addF 32 (.var 52))

/-- A selected bit's byte, merged into `x`'s and truncated. -/
def sel (x : Sym) (c : SBool) : Sym := .un .trunc .W8 (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))

/-- `1` or `0`. -/
def bit1 (c : SBool) : Sym := .ite c (.lit 1) (.lit 0)

/-- The merge's step: the fronts and backs moved by the comparisons, the output's ends one element in, a step
less. -/
def mgStep (S : SState) : Bool :=
  rg S .rdx == addS (.bin .shl .W32 (.bin .merge .W8 (.lit 0) (sel (.reg .rbp) (.not cF))) (.lit 5)) (.var 43) &&
    rg S .rcx == addS (.bin .shl .W32 (.bin .merge .W8 (.lit 0) (sel (.load 3 0 8) cF)) (.lit 5)) (.var 44) &&
    rg S .r13 == addS (x32 (.bin .sub .W64 (.lit 0) (bit1 cB))) (.var 45) &&
    rg S .r8 == addS (x32 (addF (2 ^ 64 - 1) (bit1 cB))) (.var 46) && rg S .r9 == addF 32 (.var 47) &&
    rg S .r10 == addF (2 ^ 64 - 32) (.var 48) && rg S .rsi == .bin .sub .W64 (.var 49) (.lit 1)

/-! ## The elements the leaves store -/

/-- Region `r`'s element at `0`, word by word. -/
def ldW (r : Nat) (w : Nat) : Sym := .load r (8 * w) 8

/-- Region `r1`'s or `r2`'s, by `c`. -/
def iteW (c : SBool) (r1 r2 : Nat) (w : Nat) : Sym := .ite c (ldW r1 w) (ldW r2 w)

/-- `tmp`: its words the ghosts `37` to `40`. -/
def tmpG (w : Nat) : Sym := .var (37 + w)

/-- An element's four words stored at byte `o` of region `r`. -/
abbrev cpE (S : SState) (r o : Nat) (src : Nat → Sym) : Bool := SmallP.cpB S r o 32 src

/-! ## The bytes the leaves write -/

/-- The frame. -/
def limF : List (Nat × Nat × Nat) := frD

/-- The frame and region `r`'s bytes `[a, b)`. -/
def limR (r a b : Nat) : List (Nat × Nat × Nat) := frD ++ [(r, a, b)]

/-- The frame, the locals and region `r`'s bytes `[a, b)`. -/
def limL (r a b : Nat) : List (Nat × Nat × Nat) := frD ++ [(1, 0, 64), (r, a, b)]

/-- The presort's: the frame, the scratch's groups of `k` elements, the locals (region 5). -/
def limS (k : Nat) : List (Nat × Nat × Nat) := frD ++ [(3, 0, 32 * k), (4, 0, 32 * k), (5, 0, 64)]

/-- The merge's step: the output's front and back. -/
def limM : List (Nat × Nat × Nat) := frD ++ [(6, 0, 32), (7, 0, 32)]

end

end ProverAsm.Bus.X64.Sort.SmallE
