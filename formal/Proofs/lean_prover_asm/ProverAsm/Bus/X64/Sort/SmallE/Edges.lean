module

public import ProverAsm.Bus.X64.Sort.SmallE.Cuts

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

/-- Into the presort: `v[h..)`, the scratch, the scratch's `[h..)`. -/
def σS : List (Nat × Sym) := [(19, vH), (20, .ptr 0 (-1544)), (21, addL spH 64)]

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
