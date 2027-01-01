module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.KernelLane
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Inner
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.KernelLane
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Inner
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
import ProverAsm.Heavy

/-!
# `fold_row`'s two loops, symbolically (x86-64)

The closure has `PowerField::fold_row` twice: for one other row (`N = 1`, directives 334 to 426)
and for three (`N = 3`, 626 to 826). An iteration folds four entries. Here are the two loops'
symbolic runs, and that each word they store is `foldS`'s term (`fold1_sym`, `fold3_sym`).

Region 0 is the frame from RSP minus 8; then the rows and the destination, from the iteration's
first entry, a field element's three words 12800 bytes apart.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

@[expose] public section

/-- The sum of two registers, as an indexed address reads it. -/
def idxS (a b : Reg64) : Sym := .bin .add .W64 (.reg a) (.reg b)

/-- The bytes an iteration reaches in a row: three words of four entries, 12800 apart. -/
def rowSpan : Nat := 25632

/-- The start of an iteration for one other row: `lo` at RBX, the row at RAX, the destination at
R11, all plus RDX; `ymm12` the modulus' third word. -/
def loop1S : SState :=
  { initRo [1, 2] [1472, rowSpan, rowSpan, rowSpan] [(.rsp, .ptr 0 8)] [] []
      [(idxS .rbx .rdx, 1, 0), (idxS .rax .rdx, 2, 0), (idxS .r11 .rdx, 3, 0)] with
    vregs := [(.mm12, (List.range 4).map fun j ↦ .vreg .mm12 j)] }

/-- The start of an iteration for three other rows: `lo` at RBX, the rows at R8, R10 and RAX, the
destination at R11, all plus RDX plus 12800 (RDX counts up to zero). -/
def loop3S : SState :=
  initRo [1, 2, 3, 4] [1472, rowSpan, rowSpan, rowSpan, rowSpan, rowSpan] [(.rsp, .ptr 0 8)] [] []
    [(idxS .rbx .rdx, 1, -12800), (idxS .r8 .rdx, 2, -12800), (idxS .r10 .rdx, 3, -12800),
      (idxS .rax .rdx, 4, -12800), (idxS .r11 .rdx, 5, -12800)]

/-- Lane `c` of the constant that the prologue spread at `o` of the frame. -/
def constS (o c : Nat) : Sym := .load 0 (o + 8 * c) 8

/-- Word `k` of entry `e` of the row at region `r`. -/
def rowWordS (r e k : Nat) : Sym := .load r (12800 * k + 8 * e) 8

/-- The word a run leaves at `o` of region `r`. -/
def wroteS (S : SState) (r o : Nat) : Sym := ((findWrite r o S.mem).map Prod.fst).getD (.lit 0)

/-- Where the frame keeps a weight's split constants: word `m` of constant `k`. -/
def splitAt (os : List (List Nat)) (e k m : Nat) : Sym := constS ((os.getD k []).getD m 0) e

/-- The split constants' places for one other row. -/
def split1 : List (List Nat) := [[536, 504, 280], [248, 216, 472], [440, 408, 312]]

/-- The split constants' places for three other rows, a list for each row. -/
def split3 : List (List (List Nat)) :=
  [[[408, 376, 344], [1368, 1336, 1304], [1272, 1240, 1208]],
    [[312, 1432, 1400], [1176, 1144, 1112], [1080, 1048, 1016]],
    [[792, 760, 728], [984, 952, 920], [888, 856, 824]]]

/-- The modulus' words for one other row; entry `e` uses the even lane of its pair. -/
def mod1 (e k : Nat) : Sym :=
  if k = 0 then constS 376 (e / 2 * 2) else if k = 1 then constS 344 (e / 2 * 2)
  else .vreg .mm12 (e / 2 * 2)

/-- The modulus' words for three other rows. -/
def mod3 (e k : Nat) : Sym := constS ([696, 664, 632].getD k 0) (e / 2 * 2)

end

sym_walk loop1 := run code (jumpTable code) [334, 132] 334 loop1S
sym_walk loop3 := run code (jumpTable code) [626, 132] 626 loop3S

public section

/-- **Each word that an iteration for one other row stores is `foldS`'s.** -/
theorem fold1_sym : ∀ k < 3, ∀ e < 4, XorForm.check (wroteS loop1.S0 3 (12800 * k + 8 * e))
    (foldS 1 (constS 568 (e / 2 * 2)) (mod1 e) (rowWordS 1 e) (fun _ ↦ rowWordS 2 e)
      (fun _ ↦ splitAt split1 e) k) = true := by
  heavy_decide

/-- **Each word that an iteration for three other rows stores is `foldS`'s.** -/
theorem fold3_sym : ∀ k < 3, ∀ e < 4, XorForm.check (wroteS loop3.S0 5 (12800 * k + 8 * e))
    (foldS 3 (constS 440 (e / 2 * 2)) (mod3 e) (rowWordS 1 e) (fun b ↦ rowWordS (b + 2) e)
      (fun b ↦ splitAt (split3.getD b []) e) k) = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
