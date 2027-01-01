module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Kit
import ProverAsm.Heavy

/-!
# `Round::new` in `prove_layer`, its walks (x86-64)

From `SkipCut` (`3418`) to `3666`. For each of the `1600` positions `j` the code copies the weight's three words in the power basis to a row of its own, and writes the three words of
the constant `κ (w_j + w_{along j 2})`; then the evaluation's tables (`PolyEval::new(s, 72)`) and the weights' split constants.

- `toNA`, `toNB`, `toNC`: the two calls of `calloc`, and the words before the loop;
- `toND`, `toNE`: a position: the copy and the constant, at `11456`, then the constant's words by `to_poly`'s tables;
- `toNF`, `toNG`: the calls of `PolyEval::new` and of `calloc`; `toNH`: before the second loop; `toNI`: a position's split constants; `toNJ`: the `Round`'s words, and the call of `free`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Whir.X64.FoldRows (xo)
open Round

set_option Elab.async false

@[expose] public section

/-- `x + y`, `8 x`, `3 x`, `5 x`. -/
abbrev sA (x y : Sym) : Sym := .bin .add .W64 x y
abbrev s8 (x : Sym) : Sym := .bin .mul .W64 x (.lit 8)
abbrev s3 (x : Sym) : Sym := sA x (.bin .mul .W64 x (.lit 2))
abbrev s5 (x : Sym) : Sym := sA x (.bin .mul .W64 x (.lit 4))

/-- The lane of position RCX, modulo `5`. -/
def lane5 : Sym :=
  let q : Sym := .bin .shr .W64 (.reg .rcx) (.lit 6)
  .bin .sub .W64 q (s5 (.bin .mulhi .W64 (.lit 3689348814741910324) q))

/-- **`along j 2`** as the code computes it from `j` in RCX. -/
def alongS : Sym :=
  sA (.lit 18446744073709551424) (sA (.bin .shl .W64 (sA (s5 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 lane5 (.lit 3)) (.lit 1) (.lit 0))))
    (sA lane5 (s5 (.bin .shr .W64 (.bin .mulhi .W64 (.lit 14757395258967641293) (.reg .rcx)) (.lit 8))))) (.lit 6))
    (.bin .and .W32 (.un .trunc .W32 (.reg .rcx)) (.lit 63)))

/-- The registers that a walk keeps. -/
abbrev same (l : List Reg64) : List (Reg64 × Sym) := l.map fun r ↦ (r, .reg r)

/-- At the first call of `calloc`. -/
def toNA : To where
  stop := .call "calloc" 3428
  rsp := 8
  regs := [(.rdi, .lit 38400), (.rsi, .lit 1)] ++ same [.r13, .r14]
  words := [(0, 49872, fL 1416), (0, 49880, fL 1424), (0, 49888, fL 992)]
  fr := [(49872, 49896)]

/-- RAX is zero. -/
abbrev raxZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)

/-- At the second one, or at `.L974`. -/
def toNB : To where
  stop := .call "calloc" 3435
  rsp := 8
  regs := [(.rdi, .lit 38400), (.rsi, .lit 1), (.rbx, .reg .rax)] ++ same [.r13]
  words := [(0, 848, .reg .r14)]
  fr := [(848, 856)]
  conds := [(raxZ, false)]

/-- At the cold block `i` of a refused allocation. -/
def toNull (i : Nat) : To where
  stop := .at i
  conds := [(raxZ, true)]

/-- At the loop (`.L380`), or at `.L975`. -/
def toNC : To where
  stop := .at 3470
  regs := [(.r15, .reg .rax), (.rcx, .lit 0), (.r8, sA (.lit 16) (fL 1560)), (.r9, fL 1568), (.r10, s3 (.bin .shl .W64 (fL 1568) (.lit 11)))] ++ same [.rbx, .r13]
  words := [(0, 1856, fL 1000), (0, 1864, xo (fL 1656) (fL 1648)), (0, 1680, xo (fL 1000) (fL 1648)), (0, 1688, xo (fL 1000) (fL 1656))]
  fr := [(1680, 1696), (1856, 1872)]
  conds := [(raxZ, false)]
  more S := laneIs S .mm6 0 (· = .lit gSpillLo) && laneIs S .mm6 1 (· = .lit gSpillHi) && laneIs S .mm7 0 (· = xo (fL 1000) (fL 1648)) && laneIs S .mm7 1 (· = xo (fL 1000) (fL 1656))

/-! ## A position -/

/-- Byte `j` of the element at `11456`. -/
def tpZ (j : Nat) : Sym := .un (.zext .W8) .W32 (.bin .shr .W64 (fL (11456 + 8 * (j / 8))) (.lit (8 * (j % 8))))

/-- Three times it, the entry's index in words. -/
def tpI (j : Nat) : Sym := s3 (tpZ j)

/-- Word `t` of the entry of byte `j`, the tables in region `r`. -/
def tpL (r t j : Nat) : Sym := .loadx r (6144 * j + 8 * t) (s8 (tpI j)) 8

/-- The sum of the first `n` entries. -/
def tpS (r t : Nat) : Nat → Sym
  | 0 => .lit 0
  | n + 1 => xo (tpS r t n) (tpL r t n)

/-- The bounds of the indices. -/
def tpB : List (Sym × Nat) := (List.range 24).map fun j ↦ (tpI j, 766)

/-- The written words of a row with `n` columns, at position `j` the region's start. -/
abbrev colR (n : Nat) : List (Nat × Nat) := (List.range n).map fun t ↦ (12800 * t, 12800 * t + 8)

/-- An element in region `r`, number `x` of the walk. -/
abbrev regL (x r : Nat) : List (Sym × List Nat) := [(.load r 0 8, [3 * x]), (.load r 8 8, [3 * x + 1]), (.load r 16 8, [3 * x + 2])]

/-- The reduction's table in XMM6, `κ`'s sums in XMM7. -/
abbrev cnV : List (RegMm × List Sym) := [litR .mm6, (.mm7, [fL 1664, fL 1672])]

def cnM (S : SState) : Bool := laneIs S .mm6 0 (· = .lit gSpillLo) && laneIs S .mm6 1 (· = .lit gSpillHi) && laneIs S .mm7 0 (· = fL 1664) && laneIs S .mm7 1 (· = fL 1672)

/-- **The loop's head.** Regions: `1` the reduction's table, `2` the weights' row from position `j`, `3` the weight in the power basis, `4`, `5` the two weights. -/
def sND : SState := sS [.red] [25608] [24, 24, 24] [(.r13, .lit 1600)]
  [(sA (.reg .rbx) (s8 (.reg .rcx)), 2, 0), (sA (fL 344) (s8 (s3 (.reg .rcx))), 3, 0), (sA (fL 1072) (s8 (s3 (.reg .rcx))), 4, 0), (sA (fL 1072) (s8 (s3 alongS)), 5, 0)] [] cnV [] []

/-- At `3556`: the weight is copied, the constant in the frame. -/
def toND : To where
  stop := .at 3556
  regs := same [.rbx, .rcx, .r8, .r9, .r10, .r15]
  words := [(2, 0, .load 3 0 8), (2, 12800, .load 3 8 8), (2, 25600, .load 3 16 8)]
  fr := [(11472, 11496)]
  hp := [(2, colR 3)]
  more S := splIs S (karL 0 1648 1840 1664 ++ regL 1 4 ++ regL 2 5) [.m [0] [1, 2]] 11456 11472 && cnM S

/-- At the cold blocks of the two bounds' checks. -/
def toNP : Bool → To
  | false => { stop := .at 10454, conds := [(.cmp .eq .W64 (.reg .rcx) (.lit 1600), true)] }
  | true => { stop := .at 10457, hp := [(2, colR 3)], conds := [(.not (.cmp .ult .W64 alongS (.lit 1600)), true)] }

/-- **From `3556`.** Regions: `2` the constants' row from position `j`, `3` the basis. -/
def sNE : SState := sS [.red] [25608] [147456] [(.r9, .lit 24), (.r10, .lit 147456), (.r8, .ptr 3 16)] [(sA (.reg .r15) (s8 (.reg .rcx)), 2, 0)] [] cnV [] tpB

/-- At the loop's head again, or after it. -/
def toNE (b : Bool) : To where
  stop := .at (if b then 3583 else 3470)
  regs := same [.rbx, .r15] ++ [(.rcx, sA (.reg .rcx) (.lit 1)), (.r13, fL 320), (.r8, .ptr 3 16), (.r9, .lit 24), (.r10, .lit 147456)]
  words := [(2, 0, tpS 3 0 24), (2, 12800, tpS 3 1 24), (2, 25600, tpS 3 2 24)]
  hp := [(2, colR 3)]
  conds := [(.cmp .eq .W64 (sA (.reg .rcx) (.lit 1)) (.lit 1600), b)]
  more S := b || cnM S

/-! ## The evaluation's tables and the split constants -/

/-- At the call of `PolyEval::new`. -/
def toNF : To where
  stop := .call ProverX64V3Clmul.KeccakGkr.PolyEvalNew.entryLabel 3588
  rsp := 8
  regs := same [.rbx, .r15] ++ [(.rdi, .ptr 0 11472), (.rsi, .ptr 0 49872), (.rdx, .lit 72)]

/-- At the third call of `calloc`. -/
def toNG : To where
  stop := .call "calloc" 3591
  rsp := 8
  regs := [(.rdi, .lit 115200), (.rsi, .lit 1)] ++ same [.rbx, .r15]

/-- The modulus' words and Barrett's constant in XMM0 to XMM3. -/
abbrev spV : List (RegMm × List Sym) := [(.mm0, [fL 1600, fL 1608]), (.mm1, [fL 1608, fL 1616]), (.mm2, [fL 1616, fL 1624]), (.mm3, [fL 1640])]

def spM (S : SState) : Bool := laneIs S .mm0 0 (· = fL 1600) && laneIs S .mm0 1 (· = fL 1608) && laneIs S .mm1 0 (· = fL 1608) && laneIs S .mm1 1 (· = fL 1616) && laneIs S .mm2 0 (· = fL 1616) &&
  laneIs S .mm2 1 (· = fL 1624) && decide (S.vreg .mm3 = some [fL 1640])

/-- At the second loop, or at `.L976`. -/
def toNH : To where
  stop := .at 3601
  regs := same [.rbx, .r15] ++ [(.r12, .reg .rax), (.r13, fL 1824), (.rax, .lit 0)]
  conds := [(raxZ, false)]
  more := spM

/-- Word `k` of `reduce4` of the words `0`, `p 0`, `p 1`, `p 2`, as the code has it. -/
def rdQ (p : Nat → Sym) : Sym := xo (p 2) (.bin .clmulhi .W64 (p 2) (fL 1640))
def rdS (p : Nat → Sym) : Nat → Sym
  | 0 => .bin .clmul .W64 (rdQ p) (fL 1600)
  | 1 => xo (xo (.bin .clmul .W64 (rdQ p) (fL 1608)) (.bin .clmulhi .W64 (rdQ p) (fL 1600))) (p 0)
  | _ => xo (xo (.bin .clmul .W64 (rdQ p) (fL 1616)) (.bin .clmulhi .W64 (rdQ p) (fL 1608))) (p 1)

/-- The nine columns: the weight and its two multiples. -/
def spS (n : Nat) : Sym :=
  let c (t : Nat) : Sym := .load 2 (12800 * t) 8
  if n < 3 then c n else if n < 6 then rdS c (n - 3) else rdS (rdS c) (n - 6)

/-- **The second loop's head.** Regions: `1` the split constants' rows from position `j`, `2` the weights' row from it. -/
def sNI : SState := sS [] [102408] [25608] [] [(sA (.reg .r12) (s8 (.reg .rax)), 1, 0), (sA (.reg .rbx) (s8 (.reg .rax)), 2, 0)] [] spV [] []

def toNI (b : Bool) : To where
  stop := .at (if b then 3652 else 3601)
  regs := same [.rbx, .r15, .r12, .r13] ++ [(.rax, sA (.reg .rax) (.lit 1))]
  hp := [(1, colR 9)]
  conds := [(.not (.cmp .eq .W64 (sA (.reg .rax) (.lit 1)) (.lit 1600)), !b)]
  more S := (b || spM S) && (List.range 9).all fun t ↦ match findWrite 1 (12800 * t) S.mem with
    | some (v, _) => ProverX64V3Clmul.Runtime.wroteAt 1 (12800 * t) 8 v S.mem && Layer.RoundAdd.XorForm.check (spS t) v
    | none => false

/-- At the cold blocks of the two bounds' checks. -/
def toNQ : Bool → To
  | false => { stop := .at 10464, conds := [(.cmp .eq .W64 (.reg .rax) (.lit 4800), true)] }
  | true => { stop := .at 10467, conds := [(.cmp .eq .W64 (.reg .rax) (.lit 3200), true)] }

/-- At the call of `free` for the weights' row. -/
def toNJ : To where
  stop := .call "free" 3666
  rsp := 8
  regs := [(.rdi, .reg .rbx)] ++ same [.r13]
  words := [(0, 1224, .ptr 0 1568), (0, 1152, fL 11456), (0, 1160, fL 11464), (0, 1168, fL 11472), (0, 1176, .lit 14400), (0, 1184, .reg .r12), (0, 1192, .lit 14400), (0, 1200, .lit 4800), (0, 1208, .reg .r15),
    (0, 1216, .lit 4800)]
  fr := [(1152, 1232)]

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
