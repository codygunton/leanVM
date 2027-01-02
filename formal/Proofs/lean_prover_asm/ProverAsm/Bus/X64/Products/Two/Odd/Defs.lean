module

public import ProverAsm.Bus.X64.Products.Two.Odd.Cuts
public import ProverAsm.Bus.X64.Rms.EndRed
public import ProverAsm.Bus.X64.Products.Kit.Chain

/-!
# The odd last row of a first message: the arithmetic's templates and facts

From the row's loads (`body`) the code is cut after each product's unreduced words and after their reduction, up to the accumulators (`summed`); from there, with the atoms of a block's end (`RB`), after the accumulators' reduction
(4703) and after the two halves of the product with the high factor. Generated from the walks' leaves by `Closure.absCut` and `Closure.deriveFacts`; `Odd/Body.lean` and `Odd/End.lean` check them.
-/

namespace ProverAsm.Bus.X64.Products.Two.Odd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.Two.LoopW
open ProverAsm.Bus.X64.Rms (RD RB)

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that the arithmetic writes; the word at 480 gets the value that it has. -/
def chainL : List (Nat × Nat) := [(40, 56), (96, 112), (128, 192), (224, 240), (480, 488), (608, 624), (1088, 1184), (2208, 2240)]

/-- What the ghosts of `body` are. -/
def Fbody : List (Nat × Fact RD) := (40, .lim [.v 4] 0 0) :: accAt.map fun q ↦ (q.1, .acc q.2.1 q.2.2.1 q.2.2.2)

/-- What the ghosts of `summed` are. -/
def Facc : List (Nat × Fact RD) := accAt.map fun q ↦ (q.1, .acc q.2.1 q.2.2.1 q.2.2.2)

/-- The gathered message's words: limb `j % 3` of scalar `j / 3`. -/
def Fgath : List (Nat × Fact RB) := (List.range 12).map fun j ↦ (41 + j, .lim [.u (j / 3)] (j % 3) 0)

/-- The checks' arithmetic of the second half: the high factor is region 3. -/
def RE : Arith RB := ProverAsm.Bus.X64.Rms.endArith 3 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)

/-- The ghosts that no template of the arithmetic changes: the places, the numbers and the message gathered so far; and up to the accumulators also their first words. -/
def fixG : List Nat := (List.range 36).map (17 + ·)
@[inherit_doc fixG] def fixA : List Nat := (List.range 60).map (17 + ·)

/-- An edge's ghosts that are new are none of `ks`. -/
def keepsOk (ks : List Nat) (σ : List (Nat × Sym)) : Bool := ks.all fun r ↦ (σ.lookup r).isNone

/-- **The row is in the gathered message** (4824): the words, the ghosts 100 on. -/
def last : Cut2 where
  i := 4824
  rs := regs8
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 26), (.r13, .lit 576460752303423488), (.r14, .var 35)]
  words := fw 480 (.var 39) :: (List.range 12).map fun j ↦ fw (accOff.getD j 0) (.var (100 + j))
  ro := [1, 2, 3, 4, 5, 6, 7]

/-- What the ghosts of `last` are. -/
def Flast : List (Nat × Fact RB) := (List.range 12).map fun j ↦ (100 + j, .lim [.u (j / 3), .p (j / 3)] (j % 3) 0)

/-- The ghosts of 4703 that are the sums' limbs: each with its sum and its limb. -/
def sumAt : List (Nat × Nat × Nat) := [(106, 2, 0), (107, 2, 1), (108, 1, 0), (109, 1, 1), (110, 0, 2), (111, 1, 2), (112, 2, 2), (113, 3, 2), (114, 3, 0), (115, 3, 1), (116, 0, 0), (117, 0, 1)]

/-- The row's arithmetic at the directive 4210. -/
def c4210 : Cut2 := mkO 4210
  [(.rax, .var 28), (.rcx, .var 27), (.r10, .var 31), (.r11, .ptr 1 (88)), (.r14, .var 53), (.r15, .var 54)]
  [(.mm0, [.var 100, .var 101, .var 102, .var 103]), (.mm1, [.var 104, .var 105, .var 106, .var 107]), (.mm2, [.var 108, .var 109, .var 110, .var 111]), (.mm3, [.var 112, .var 113, .var 114, .var 115]), (.mm4, [.var 116, .lit 0,
    .var 116, .lit 0]), (.mm5, [.var 117, .lit 0, .var 117, .lit 0]), (.mm6, [.var 118, .var 119, .var 120, .var 121]), (.mm7, [.var 122, .var 123, .var 124, .var 125]), (.mm8, [.var 126, .var 127, .var 126, .var 127]), (.mm13,
    [.lit 0, .lit 0, .var 40, .lit 0])]
  [fw 40 (.var 55), fw 48 (.var 56), fw 224 (.var 57), fw 232 (.var 58), fw 96 (.var 59), fw 104 (.var 60), fw 336 (.var 61), fw 344 (.var 62), fw 304 (.var 63), fw 312 (.var 64), fw 512 (.var 65), fw 520 (.var 66),
    fw 464 (.var 67), fw 472 (.var 68), fw 1440 (.var 69), fw 1448 (.var 70), fw 32 (.var 71), fw 80 (.var 72), fw 56 (.var 73), fw 328 (.var 74), fw 576 (.var 75), fw 352 (.var 76)]

/-- What the ghosts of `c4210` are. -/
def Fc4210 : List (Nat × Fact RD) :=
  [(40, .lim [.v 4] 0 0), (53, .acc 1 2 1), (54, .acc 1 2 0), (55, .acc 0 2 0), (56, .acc 0 2 1), (57, .acc 0 0 1), (58, .acc 0 1 1), (59, .acc 0 0 0), (60, .acc 0 1 0), (61, .acc 2 0 0), (62, .acc 2 1 0), (63, .acc 1 0 1), (64,
    .acc 1 1 1), (65, .acc 1 0 0), (66, .acc 1 1 0), (67, .acc 2 0 1), (68, .acc 2 1 1), (69, .acc 2 2 0), (70, .acc 2 2 1), (71, .acc 3 0 0), (72, .acc 3 0 1), (73, .acc 3 1 0), (74, .acc 3 1 1), (75, .acc 3 2 0), (76,
    .acc 3 2 1), (104, .net (.p 0) 1 0 false), (105, .net (.p 0) 1 0 true), (106, .net (.p 1) 1 0 false), (107, .net (.p 1) 1 0 true), (108, .net (.p 0) 0 0 false), (109, .net (.p 0) 0 0 true), (110, .net (.p 1) 0 0 false), (111,
    .net (.p 1) 0 0 true), (112, .net (.p 0) 2 0 false), (113, .net (.p 0) 2 0 true), (114, .net (.p 1) 2 0 false), (115, .net (.p 1) 2 0 true), (116, .lim [.v 0] 1 0), (116, .lim [.v 0] 1 0), (117, .lim [.v 0] 2 0), (117,
    .lim [.v 0] 2 0)]

/-- The row's arithmetic at the directive 4230. -/
def c4230 : Cut2 := mkO 4230
  [(.rax, .var 28), (.rcx, .var 27), (.r10, .var 31), (.r11, .ptr 1 (88)), (.r14, .var 53), (.r15, .var 54)]
  [(.mm0, [.var 128, .var 129, .var 130, .var 131]), (.mm1, [.var 132, .var 133, .var 134, .var 135]), (.mm2, [.var 136, .var 137, .var 138, .var 139]), (.mm3, [.var 112, .var 113, .var 114, .var 115]), (.mm4, [.var 140, .var 140,
    .var 141, .var 141]), (.mm5, [.var 117, .lit 0, .var 117, .lit 0]), (.mm6, [.var 118, .var 119, .var 120, .var 121]), (.mm7, [.var 122, .var 123, .var 124, .var 125]), (.mm8, [.var 126, .var 127, .var 126, .var 127]), (.mm12,
    [.lit 7815787534036572928, .lit 14112292170975327407, .lit 7815787534036572928, .lit 14112292170975327407]), (.mm13, [.lit 0, .lit 0, .var 40, .lit 0])]
  [fw 40 (.var 55), fw 48 (.var 56), fw 224 (.var 57), fw 232 (.var 58), fw 96 (.var 59), fw 104 (.var 60), fw 336 (.var 61), fw 344 (.var 62), fw 304 (.var 63), fw 312 (.var 64), fw 512 (.var 65), fw 520 (.var 66),
    fw 464 (.var 67), fw 472 (.var 68), fw 1440 (.var 69), fw 1448 (.var 70), fw 32 (.var 71), fw 80 (.var 72), fw 56 (.var 73), fw 328 (.var 74), fw 576 (.var 75), fw 352 (.var 76)]

/-- What the ghosts of `c4230` are. -/
def Fc4230 : List (Nat × Fact RD) :=
  [(40, .lim [.v 4] 0 0), (53, .acc 1 2 1), (54, .acc 1 2 0), (55, .acc 0 2 0), (56, .acc 0 2 1), (57, .acc 0 0 1), (58, .acc 0 1 1), (59, .acc 0 0 0), (60, .acc 0 1 0), (61, .acc 2 0 0), (62, .acc 2 1 0), (63, .acc 1 0 1), (64,
    .acc 1 1 1), (65, .acc 1 0 0), (66, .acc 1 1 0), (67, .acc 2 0 1), (68, .acc 2 1 1), (69, .acc 2 2 0), (70, .acc 2 2 1), (71, .acc 3 0 0), (72, .acc 3 0 1), (73, .acc 3 1 0), (74, .acc 3 1 1), (75, .acc 3 2 0), (76,
    .acc 3 2 1), (112, .net (.p 0) 2 0 false), (113, .net (.p 0) 2 0 true), (114, .net (.p 1) 2 0 false), (115, .net (.p 1) 2 0 true), (117, .lim [.v 0] 2 0), (117, .lim [.v 0] 2 0), (128, .lim [.p 0] 0 0), (129, .lim [.p 0] 1 0),
    (130, .lim [.p 1] 0 0), (131, .lim [.p 1] 1 0), (132, .lim [.p 0] 2 0), (134, .lim [.p 1] 2 0)]

/-- The row's arithmetic at the directive 4260. -/
def c4260 : Cut2 := mkO 4260
  [(.rax, .var 28), (.rcx, .var 27), (.r10, .var 31), (.r11, .ptr 1 (88)), (.r14, .var 53), (.r15, .var 54)]
  [(.mm0, [.var 128, .var 129, .var 130, .var 131]), (.mm1, [.var 132, .var 133, .var 134, .var 135]), (.mm2, [.var 142, .var 143, .var 144, .var 145]), (.mm3, [.var 146, .var 147, .var 148, .var 149]), (.mm4, [.var 150, .var 151,
    .var 152, .var 153]), (.mm5, [.var 154, .var 155, .var 156, .var 157]), (.mm6, [.var 158, .lit 0, .var 158, .lit 0]), (.mm7, [.var 159, .var 160, .var 161, .var 162]), (.mm8, [.var 163, .lit 0, .var 163, .lit 0]), (.mm9,
    [.var 164, .var 165, .var 166, .var 167]), (.mm12, [.lit 7815787534036572928, .lit 14112292170975327407, .lit 7815787534036572928, .lit 14112292170975327407]), (.mm13, [.lit 0, .lit 0, .var 40, .lit 0])]
  [fw 40 (.var 55), fw 48 (.var 56), fw 224 (.var 57), fw 232 (.var 58), fw 96 (.var 59), fw 104 (.var 60), fw 336 (.var 61), fw 344 (.var 62), fw 304 (.var 63), fw 312 (.var 64), fw 512 (.var 65), fw 520 (.var 66),
    fw 464 (.var 67), fw 472 (.var 68), fw 1440 (.var 69), fw 1448 (.var 70), fw 32 (.var 71), fw 80 (.var 72), fw 56 (.var 73), fw 328 (.var 74), fw 576 (.var 75), fw 352 (.var 76)]

/-- What the ghosts of `c4260` are. -/
def Fc4260 : List (Nat × Fact RD) :=
  [(40, .lim [.v 4] 0 0), (53, .acc 1 2 1), (54, .acc 1 2 0), (55, .acc 0 2 0), (56, .acc 0 2 1), (57, .acc 0 0 1), (58, .acc 0 1 1), (59, .acc 0 0 0), (60, .acc 0 1 0), (61, .acc 2 0 0), (62, .acc 2 1 0), (63, .acc 1 0 1), (64,
    .acc 1 1 1), (65, .acc 1 0 0), (66, .acc 1 1 0), (67, .acc 2 0 1), (68, .acc 2 1 1), (69, .acc 2 2 0), (70, .acc 2 2 1), (71, .acc 3 0 0), (72, .acc 3 0 1), (73, .acc 3 1 0), (74, .acc 3 1 1), (75, .acc 3 2 0), (76,
    .acc 3 2 1), (128, .lim [.p 0] 0 0), (129, .lim [.p 0] 1 0), (130, .lim [.p 1] 0 0), (131, .lim [.p 1] 1 0), (132, .lim [.p 0] 2 0), (134, .lim [.p 1] 2 0), (142, .net (.p 2) 2 0 false), (143, .net (.p 2) 2 0 true), (144,
    .net (.p 3) 2 0 false), (145, .net (.p 3) 2 0 true), (146, .net (.p 2) 1 0 false), (147, .net (.p 2) 1 0 true), (148, .net (.p 3) 1 0 false), (149, .net (.p 3) 1 0 true), (150, .net (.p 2) 0 0 false), (151,
    .net (.p 2) 0 0 true), (152, .net (.p 3) 0 0 false), (153, .net (.p 3) 0 0 true), (158, .xs [(.v 3, 2, 0), (.v 3, 1, 0)]), (158, .xs [(.v 3, 2, 0), (.v 3, 1, 0)]), (163, .lim [.v 3] 2 0), (163, .lim [.v 3] 2 0)]

/-- The row's arithmetic at the directive 4279. -/
def c4279 : Cut2 := mkO 4279
  [(.rax, .var 28), (.rcx, .var 27), (.r10, .var 31), (.r11, .ptr 1 (88)), (.r14, .var 53), (.r15, .var 54)]
  [(.mm0, [.var 128, .var 129, .var 130, .var 131]), (.mm1, [.var 132, .var 133, .var 134, .var 135]), (.mm2, [.var 168, .var 169, .var 170, .var 171]), (.mm3, [.var 172, .var 172, .var 173, .var 173]), (.mm4, [.var 174, .var 174,
    .var 175, .var 175]), (.mm5, [.var 176, .var 176, .var 177, .var 177]), (.mm6, [.var 158, .lit 0, .var 158, .lit 0]), (.mm7, [.var 159, .var 160, .var 161, .var 162]), (.mm8, [.var 163, .lit 0, .var 163, .lit 0]), (.mm9,
    [.var 164, .var 165, .var 166, .var 167]), (.mm10, [.var 178, .var 179, .var 180, .var 181]), (.mm11, [.var 182, .var 183, .var 184, .var 185]), (.mm12, [.lit 7815787534036572928, .lit 14112292170975327407,
    .lit 7815787534036572928, .lit 14112292170975327407]), (.mm13, [.lit 0, .lit 0, .var 40, .lit 0])]
  [fw 40 (.var 55), fw 48 (.var 56), fw 224 (.var 57), fw 232 (.var 58), fw 96 (.var 59), fw 104 (.var 60), fw 336 (.var 61), fw 344 (.var 62), fw 304 (.var 63), fw 312 (.var 64), fw 512 (.var 65), fw 520 (.var 66),
    fw 464 (.var 67), fw 472 (.var 68), fw 1440 (.var 69), fw 1448 (.var 70), fw 32 (.var 71), fw 80 (.var 72), fw 56 (.var 73), fw 328 (.var 74), fw 576 (.var 75), fw 352 (.var 76)]

/-- What the ghosts of `c4279` are. -/
def Fc4279 : List (Nat × Fact RD) :=
  [(40, .lim [.v 4] 0 0), (53, .acc 1 2 1), (54, .acc 1 2 0), (55, .acc 0 2 0), (56, .acc 0 2 1), (57, .acc 0 0 1), (58, .acc 0 1 1), (59, .acc 0 0 0), (60, .acc 0 1 0), (61, .acc 2 0 0), (62, .acc 2 1 0), (63, .acc 1 0 1), (64,
    .acc 1 1 1), (65, .acc 1 0 0), (66, .acc 1 1 0), (67, .acc 2 0 1), (68, .acc 2 1 1), (69, .acc 2 2 0), (70, .acc 2 2 1), (71, .acc 3 0 0), (72, .acc 3 0 1), (73, .acc 3 1 0), (74, .acc 3 1 1), (75, .acc 3 2 0), (76,
    .acc 3 2 1), (128, .lim [.p 0] 0 0), (129, .lim [.p 0] 1 0), (130, .lim [.p 1] 0 0), (131, .lim [.p 1] 1 0), (132, .lim [.p 0] 2 0), (134, .lim [.p 1] 2 0), (158, .xs [(.v 3, 2, 0), (.v 3, 1, 0)]), (158, .xs [(.v 3, 2, 0),
    (.v 3, 1, 0)]), (163, .lim [.v 3] 2 0), (163, .lim [.v 3] 2 0), (178, .lim [.p 2] 0 0), (179, .lim [.p 2] 1 0), (180, .lim [.p 3] 0 0), (181, .lim [.p 3] 1 0), (182, .lim [.p 2] 2 0), (184, .lim [.p 3] 2 0)]

/-- The row's arithmetic at the directive 4311. -/
def c4311 : Cut2 := mkO 4311
  [(.rax, .var 28), (.rcx, .var 27), (.rdi, .var 184), (.r10, .var 31), (.r11, .ptr 1 (88)), (.r14, .var 53), (.r15, .var 54)]
  [(.mm0, [.var 186, .var 187, .var 188, .var 189]), (.mm1, [.var 190, .var 191, .var 192, .var 193]), (.mm2, [.bin .xor .W64 (.var 132) (.var 134), .bin .xor .W64 (.var 133) (.var 135), .var 134, .var 135]), (.mm3, [.var 194,
    .var 195, .var 196, .var 197]), (.mm4, [.bin .xor .W64 (.var 128) (.var 130), .bin .xor .W64 (.var 129) (.var 131), .var 130, .var 131]), (.mm5, [.var 198, .var 199, .var 200, .var 201]), (.mm6, [.var 202, .lit 0, .var 202,
    .lit 0]), (.mm7, [.var 203, .var 204, .var 205, .var 206]), (.mm8, [.var 207, .lit 0, .var 207, .lit 0]), (.mm9, [.var 208, .var 209, .var 210, .var 211]), (.mm10, [.var 178, .var 179, .var 180, .var 181]), (.mm11, [.var 182,
    .var 183, .var 184, .var 185]), (.mm12, [.lit 7815787534036572928, .lit 14112292170975327407, .lit 7815787534036572928, .lit 14112292170975327407]), (.mm13, [.lit 0, .lit 0, .var 40, .lit 0])]
  [fw 40 (.var 55), fw 48 (.var 56), fw 224 (.var 57), fw 232 (.var 58), fw 96 (.var 59), fw 104 (.var 60), fw 336 (.var 61), fw 344 (.var 62), fw 304 (.var 63), fw 312 (.var 64), fw 512 (.var 65), fw 520 (.var 66),
    fw 464 (.var 67), fw 472 (.var 68), fw 1440 (.var 69), fw 1448 (.var 70), fw 32 (.var 71), fw 80 (.var 72), fw 56 (.var 73), fw 328 (.var 74), fw 576 (.var 75), fw 352 (.var 76)]

/-- What the ghosts of `c4311` are. -/
def Fc4311 : List (Nat × Fact RD) :=
  [(40, .lim [.v 4] 0 0), (53, .acc 1 2 1), (54, .acc 1 2 0), (55, .acc 0 2 0), (56, .acc 0 2 1), (57, .acc 0 0 1), (58, .acc 0 1 1), (59, .acc 0 0 0), (60, .acc 0 1 0), (61, .acc 2 0 0), (62, .acc 2 1 0), (63, .acc 1 0 1), (64,
    .acc 1 1 1), (65, .acc 1 0 0), (66, .acc 1 1 0), (67, .acc 2 0 1), (68, .acc 2 1 1), (69, .acc 2 2 0), (70, .acc 2 2 1), (71, .acc 3 0 0), (72, .acc 3 0 1), (73, .acc 3 1 0), (74, .acc 3 1 1), (75, .acc 3 2 0), (76,
    .acc 3 2 1), (128, .lim [.p 0] 0 0), (129, .lim [.p 0] 1 0), (130, .lim [.p 1] 0 0), (131, .lim [.p 1] 1 0), (132, .lim [.p 0] 2 0), (134, .lim [.p 1] 2 0), (178, .lim [.p 2] 0 0), (179, .lim [.p 2] 1 0), (180,
    .lim [.p 3] 0 0), (181, .lim [.p 3] 1 0), (182, .lim [.p 2] 2 0), (184, .lim [.p 3] 2 0), (186, .net (.p 4) 2 0 false), (187, .net (.p 4) 2 0 true), (188, .net (.p 5) 2 0 false), (189, .net (.p 5) 2 0 true), (190,
    .net (.p 4) 0 0 false), (191, .net (.p 4) 0 0 true), (192, .net (.p 5) 0 0 false), (193, .net (.p 5) 0 0 true), (194, .net (.p 4) 1 0 false), (195, .net (.p 4) 1 0 true), (196, .net (.p 5) 1 0 false), (197,
    .net (.p 5) 1 0 true), (202, .xs [(.v 1, 2, 0), (.v 1, 1, 0)]), (202, .xs [(.v 1, 2, 0), (.v 1, 1, 0)]), (207, .lim [.v 1] 2 0), (207, .lim [.v 1] 2 0)]

/-- The row's arithmetic at the directive 4330. -/
def c4330 : Cut2 := mkO 4330
  [(.rax, .var 28), (.rcx, .var 27), (.rdi, .var 184), (.r10, .var 31), (.r11, .ptr 1 (88)), (.r14, .var 53), (.r15, .var 54)]
  [(.mm0, [.var 212, .var 213, .var 214, .var 215]), (.mm1, [.var 216, .var 216, .var 217, .var 217]), (.mm2, [.bin .xor .W64 (.var 132) (.var 134), .bin .xor .W64 (.var 133) (.var 135), .var 134, .var 135]), (.mm3, [.var 218,
    .var 218, .var 219, .var 219]), (.mm4, [.bin .xor .W64 (.var 128) (.var 130), .bin .xor .W64 (.var 129) (.var 131), .var 130, .var 131]), (.mm5, [.var 220, .var 220, .var 221, .var 221]), (.mm6, [.var 202, .lit 0, .var 202,
    .lit 0]), (.mm7, [.var 203, .var 204, .var 205, .var 206]), (.mm8, [.var 207, .lit 0, .var 207, .lit 0]), (.mm9, [.var 208, .var 209, .var 210, .var 211]), (.mm10, [.var 178, .var 179, .var 180, .var 181]), (.mm11, [.var 182,
    .var 183, .var 184, .var 185]), (.mm12, [.lit 7815787534036572928, .lit 14112292170975327407, .lit 7815787534036572928, .lit 14112292170975327407]), (.mm13, [.lit 0, .lit 0, .var 40, .lit 0]), (.mm14, [.var 222, .var 223,
    .var 224, .var 225]), (.mm15, [.var 226, .var 227, .var 228, .var 229])]
  [fw 40 (.var 55), fw 48 (.var 56), fw 224 (.var 57), fw 232 (.var 58), fw 96 (.var 59), fw 104 (.var 60), fw 336 (.var 61), fw 344 (.var 62), fw 304 (.var 63), fw 312 (.var 64), fw 512 (.var 65), fw 520 (.var 66),
    fw 464 (.var 67), fw 472 (.var 68), fw 1440 (.var 69), fw 1448 (.var 70), fw 32 (.var 71), fw 80 (.var 72), fw 56 (.var 73), fw 328 (.var 74), fw 576 (.var 75), fw 352 (.var 76)]

/-- What the ghosts of `c4330` are. -/
def Fc4330 : List (Nat × Fact RD) :=
  [(40, .lim [.v 4] 0 0), (53, .acc 1 2 1), (54, .acc 1 2 0), (55, .acc 0 2 0), (56, .acc 0 2 1), (57, .acc 0 0 1), (58, .acc 0 1 1), (59, .acc 0 0 0), (60, .acc 0 1 0), (61, .acc 2 0 0), (62, .acc 2 1 0), (63, .acc 1 0 1), (64,
    .acc 1 1 1), (65, .acc 1 0 0), (66, .acc 1 1 0), (67, .acc 2 0 1), (68, .acc 2 1 1), (69, .acc 2 2 0), (70, .acc 2 2 1), (71, .acc 3 0 0), (72, .acc 3 0 1), (73, .acc 3 1 0), (74, .acc 3 1 1), (75, .acc 3 2 0), (76,
    .acc 3 2 1), (128, .lim [.p 0] 0 0), (129, .lim [.p 0] 1 0), (130, .lim [.p 1] 0 0), (131, .lim [.p 1] 1 0), (132, .lim [.p 0] 2 0), (134, .lim [.p 1] 2 0), (178, .lim [.p 2] 0 0), (179, .lim [.p 2] 1 0), (180,
    .lim [.p 3] 0 0), (181, .lim [.p 3] 1 0), (182, .lim [.p 2] 2 0), (184, .lim [.p 3] 2 0), (202, .xs [(.v 1, 2, 0), (.v 1, 1, 0)]), (202, .xs [(.v 1, 2, 0), (.v 1, 1, 0)]), (207, .lim [.v 1] 2 0), (207, .lim [.v 1] 2 0), (222,
    .lim [.p 4] 0 0), (223, .lim [.p 4] 1 0), (224, .lim [.p 5] 0 0), (225, .lim [.p 5] 1 0), (226, .lim [.p 4] 2 0), (228, .lim [.p 5] 2 0)]

/-- The row's arithmetic at the directive 4352. -/
def c4352 : Cut2 := mkO 4352
  [(.rax, .var 28), (.rcx, .var 228), (.rdi, .var 184), (.r10, .var 31), (.r11, .ptr 1 (88)), (.r14, .var 53), (.r15, .var 54)]
  [(.mm0, [.var 230, .var 231, .var 232, .var 233]), (.mm1, [.var 234, .var 235, .var 236, .var 237]), (.mm2, [.var 238, .var 239, .var 240, .var 241]), (.mm3,
    [.bin .xor .W64 (.bin .clmul .W64 (jo (.bin .xor .W64 (.var 128) (.var 130))) (.var 40)) (.bin .clmul .W64 (.bin .xor .W64 (.var 129) (.var 131)) (.lit 0)),
    .bin .xor .W64 (.bin .clmulhi .W64 (jo (.bin .xor .W64 (.var 128) (.var 130))) (.var 40)) (.bin .clmulhi .W64 (.bin .xor .W64 (.var 129) (.var 131)) (.lit 0)),
    .bin .xor .W64 (.bin .clmul .W64 (jo (.var 40)) (.var 40)) (.bin .clmul .W64 (.lit 0) (.lit 0)), .bin .xor .W64 (.bin .clmulhi .W64 (jo (.var 40)) (.var 40)) (.bin .clmulhi .W64 (.lit 0) (.lit 0))]), (.mm4,
    [.bin .clmul .W64 (.bin .xor .W64 (.bin .xor .W64 (.var 129) (.var 131)) (jo (.bin .xor .W64 (.var 128) (.var 130)))) (.var 40),
    .bin .clmulhi .W64 (.bin .xor .W64 (.bin .xor .W64 (.var 129) (.var 131)) (jo (.bin .xor .W64 (.var 128) (.var 130)))) (.var 40), .bin .clmul .W64 (.bin .xor .W64 (.lit 0) (jo (.var 40))) (.var 40),
    .bin .clmulhi .W64 (.bin .xor .W64 (.lit 0) (jo (.var 40))) (.var 40)]), (.mm5, [.bin .clmul .W64 (jo (.bin .xor .W64 (.var 128) (.var 130))) (.var 40), .bin .clmulhi .W64 (jo (.bin .xor .W64 (.var 128) (.var 130))) (.var 40),
    .bin .clmul .W64 (jo (.var 40)) (.var 40), .bin .clmulhi .W64 (jo (.var 40)) (.var 40)]), (.mm6, [.lit 0, .lit 0]), (.mm7, [.var 203, .var 204, .var 205, .var 206]), (.mm8, [.var 207, .lit 0, .var 207, .lit 0]), (.mm9,
    [.var 208, .var 209, .var 210, .var 211]), (.mm10, [.var 178, .var 179, .var 180, .var 181]), (.mm11, [.var 182, .var 183, .var 184, .var 185]), (.mm12, [.lit 7815787534036572928, .lit 14112292170975327407,
    .lit 7815787534036572928, .lit 14112292170975327407]), (.mm13, [.lit 0, .lit 0, .var 40, .lit 0]), (.mm14, [.var 222, .var 223, .var 224, .var 225]), (.mm15, [.var 226, .var 227, .var 228, .var 229])]
  [fw 40 (.var 55), fw 48 (.var 56), fw 224 (.var 57), fw 232 (.var 58), fw 96 (.var 59), fw 104 (.var 60), fw 336 (.var 61), fw 344 (.var 62), fw 304 (.var 63), fw 312 (.var 64), fw 512 (.var 65), fw 520 (.var 66),
    fw 464 (.var 67), fw 472 (.var 68), fw 1440 (.var 69), fw 1448 (.var 70), fw 32 (.var 71), fw 80 (.var 72), fw 56 (.var 73), fw 328 (.var 74), fw 576 (.var 75), fw 352 (.var 76)]

/-- What the ghosts of `c4352` are. -/
def Fc4352 : List (Nat × Fact RD) :=
  [(40, .lim [.v 4] 0 0), (53, .acc 1 2 1), (54, .acc 1 2 0), (55, .acc 0 2 0), (56, .acc 0 2 1), (57, .acc 0 0 1), (58, .acc 0 1 1), (59, .acc 0 0 0), (60, .acc 0 1 0), (61, .acc 2 0 0), (62, .acc 2 1 0), (63, .acc 1 0 1), (64,
    .acc 1 1 1), (65, .acc 1 0 0), (66, .acc 1 1 0), (67, .acc 2 0 1), (68, .acc 2 1 1), (69, .acc 2 2 0), (70, .acc 2 2 1), (71, .acc 3 0 0), (72, .acc 3 0 1), (73, .acc 3 1 0), (74, .acc 3 1 1), (75, .acc 3 2 0), (76,
    .acc 3 2 1), (128, .lim [.p 0] 0 0), (129, .lim [.p 0] 1 0), (130, .lim [.p 1] 0 0), (131, .lim [.p 1] 1 0), (178, .lim [.p 2] 0 0), (179, .lim [.p 2] 1 0), (180, .lim [.p 3] 0 0), (181, .lim [.p 3] 1 0), (182,
    .lim [.p 2] 2 0), (184, .lim [.p 3] 2 0), (207, .lim [.v 1] 2 0), (207, .lim [.v 1] 2 0), (222, .lim [.p 4] 0 0), (223, .lim [.p 4] 1 0), (224, .lim [.p 5] 0 0), (225, .lim [.p 5] 1 0), (226, .lim [.p 4] 2 0), (228,
    .lim [.p 5] 2 0), (230, .net (.p 6) 2 0 false), (231, .net (.p 6) 2 0 true), (232, .net (.p 7) 2 0 false), (233, .net (.p 7) 2 0 true), (234, .net (.p 6) 1 0 false), (235, .net (.p 6) 1 0 true), (236, .net (.p 7) 1 0 false),
    (237, .net (.p 7) 1 0 true), (238, .net (.p 6) 0 0 false), (239, .net (.p 6) 0 0 true), (240, .net (.p 7) 0 0 false), (241, .net (.p 7) 0 0 true)]

/-- The row's arithmetic at the directive 4371. -/
def c4371 : Cut2 := mkO 4371
  [(.rax, .var 28), (.rcx, .var 228), (.rdi, .var 184), (.r10, .var 31), (.r11, .ptr 1 (88)), (.r14, .var 53), (.r15, .var 54)]
  [(.mm0, [.var 242, .var 243, .var 244, .var 245]), (.mm1, [.var 246, .var 246, .var 247, .var 247]), (.mm2, [.var 248, .var 248, .var 249, .var 249]), (.mm3, [.var 250, .var 250, .var 251, .var 251]), (.mm4, [.var 252, .var 253,
    .var 254, .var 255]), (.mm5, [.var 256, .var 257, .var 258, .var 259]), (.mm6, [.lit 0, .lit 0]), (.mm7, [.var 203, .var 204, .var 205, .var 206]), (.mm8, [.var 207, .lit 0, .var 207, .lit 0]), (.mm9, [.var 208, .var 209,
    .var 210, .var 211]), (.mm10, [.var 178, .var 179, .var 180, .var 181]), (.mm11, [.var 182, .var 183, .var 184, .var 185]), (.mm12, [.lit 7815787534036572928, .lit 14112292170975327407, .lit 7815787534036572928,
    .lit 14112292170975327407]), (.mm13, [.lit 0, .lit 0, .var 40, .lit 0]), (.mm14, [.var 222, .var 223, .var 224, .var 225]), (.mm15, [.var 226, .var 227, .var 228, .var 229])]
  [fw 40 (.var 55), fw 48 (.var 56), fw 224 (.var 57), fw 232 (.var 58), fw 96 (.var 59), fw 104 (.var 60), fw 336 (.var 61), fw 344 (.var 62), fw 304 (.var 63), fw 312 (.var 64), fw 512 (.var 65), fw 520 (.var 66),
    fw 464 (.var 67), fw 472 (.var 68), fw 1440 (.var 69), fw 1448 (.var 70), fw 32 (.var 71), fw 80 (.var 72), fw 56 (.var 73), fw 328 (.var 74), fw 576 (.var 75), fw 352 (.var 76)]

/-- What the ghosts of `c4371` are. -/
def Fc4371 : List (Nat × Fact RD) :=
  [(40, .lim [.v 4] 0 0), (53, .acc 1 2 1), (54, .acc 1 2 0), (55, .acc 0 2 0), (56, .acc 0 2 1), (57, .acc 0 0 1), (58, .acc 0 1 1), (59, .acc 0 0 0), (60, .acc 0 1 0), (61, .acc 2 0 0), (62, .acc 2 1 0), (63, .acc 1 0 1), (64,
    .acc 1 1 1), (65, .acc 1 0 0), (66, .acc 1 1 0), (67, .acc 2 0 1), (68, .acc 2 1 1), (69, .acc 2 2 0), (70, .acc 2 2 1), (71, .acc 3 0 0), (72, .acc 3 0 1), (73, .acc 3 1 0), (74, .acc 3 1 1), (75, .acc 3 2 0), (76,
    .acc 3 2 1), (178, .lim [.p 2] 0 0), (179, .lim [.p 2] 1 0), (180, .lim [.p 3] 0 0), (181, .lim [.p 3] 1 0), (182, .lim [.p 2] 2 0), (184, .lim [.p 3] 2 0), (207, .lim [.v 1] 2 0), (207, .lim [.v 1] 2 0), (222,
    .lim [.p 4] 0 0), (223, .lim [.p 4] 1 0), (224, .lim [.p 5] 0 0), (225, .lim [.p 5] 1 0), (226, .lim [.p 4] 2 0), (228, .lim [.p 5] 2 0), (252, .lim [.p 6] 2 0), (254, .lim [.p 7] 2 0), (256, .lim [.p 6] 0 0), (257,
    .lim [.p 6] 1 0), (258, .lim [.p 7] 0 0), (259, .lim [.p 7] 1 0)]

/-- The sums times the high factor, at the directive 4703. -/
def c4703 : Cut2 := mkO 4703
  [(.rax, .bin .add .W64 (.var 33) (.bin .mul .W64 (.var 33) (.lit 2))), (.rcx, .var 101), (.rdx, .var 102), (.rsi, .var 103), (.rdi, .var 104), (.r8, .var 105), (.r13, .lit 576460752303423488)]
  [(.mm0, [.var 106, .var 107]), (.mm1, [.var 108, .var 109]), (.mm2, [.var 110, .var 111]), (.mm3, [.var 112, .var 113]), (.mm4, [.var 114, .var 115]), (.mm5, [.var 102, .var 105]), (.mm6, [.var 116, .var 117]), (.mm7, [.var 101,
    .var 103]), (.mm8, [.var 103]), (.mm9, [.var 69, .var 70, .var 71, .var 72]), (.mm10, [.var 73, .var 74, .var 75, .var 76]), (.mm11, [.var 55, .var 54]), (.mm12, [.var 65, .var 66]), (.mm14, [.var 67, .var 68]), (.mm15,
    [.lit 7815787534036572928, .lit 14112292170975327407, .lit 7815787534036572928, .lit 14112292170975327407])]
  []

/-- What the ghosts of `c4703` are. -/
def Fc4703 : List (Nat × Fact RB) :=
  Fgath ++ sumAt.map fun q ↦ (q.1, .lim [.s q.2.1] q.2.2 0)

/-- The sums times the high factor, at the directive 4735. -/
def c4735 : Cut2 := mkO 4735
  [(.rcx, .var 29), (.rdx, .var 102), (.rsi, .var 103), (.rdi, .var 104), (.r8, .var 105), (.r13, .lit 576460752303423488)]
  [(.mm0, [.var 106, .var 107]), (.mm1, [.var 119, .var 120, .var 121, .var 122]), (.mm2, [.var 123, .var 124, .var 125, .var 126]), (.mm3, [.var 112, .var 113]), (.mm4, [.var 114, .var 115]), (.mm5, [.var 127, .lit 0, .var 127,
    .lit 0]), (.mm6, [.var 128, .lit 0, .var 128, .lit 0]), (.mm7, [.var 129, .lit 0, .var 129, .lit 0]), (.mm8, [.var 130, .lit 0, .var 130, .lit 0]), (.mm9, [.var 131, .lit 0, .var 131, .lit 0]), (.mm10, [.var 132, .lit 0,
    .var 132, .lit 0]), (.mm11, [.var 133, .var 134, .var 135, .var 136]), (.mm12, [.var 137, .var 138, .var 139, .var 140]), (.mm13, [.var 141, .var 142, .var 143, .var 144]), (.mm14, [.bin .xor .W64 (jo (.var 116)) (.var 110),
    .bin .xor .W64 (.lit 0) (.var 111), .bin .xor .W64 (jo (.var 108)) (.var 111), .lit 0]), (.mm15, [.lit 7815787534036572928, .lit 14112292170975327407, .lit 7815787534036572928, .lit 14112292170975327407])]
  []

/-- What the ghosts of `c4735` are. -/
def Fc4735 : List (Nat × Fact RB) :=
  [(41, .lim [.u 0] 0 0), (42, .lim [.u 0] 1 0), (43, .lim [.u 0] 2 0), (44, .lim [.u 1] 0 0), (45, .lim [.u 1] 1 0), (46, .lim [.u 1] 2 0), (47, .lim [.u 2] 0 0), (48, .lim [.u 2] 1 0), (49, .lim [.u 2] 2 0), (50, .lim [.u 3] 0 0),
    (51, .lim [.u 3] 1 0), (52, .lim [.u 3] 2 0), (106, .lim [.s 2] 0 0), (107, .lim [.s 2] 1 0), (108, .lim [.s 1] 0 0), (110, .lim [.s 0] 2 0), (111, .lim [.s 1] 2 0), (112, .lim [.s 2] 2 0), (113, .lim [.s 3] 2 0), (114,
    .lim [.s 3] 0 0), (115, .lim [.s 3] 1 0), (116, .lim [.s 0] 0 0), (119, .net (.p 0) 1 0 false), (120, .net (.p 0) 1 0 true), (121, .net (.p 1) 1 0 false), (122, .net (.p 1) 1 0 true), (123, .net (.p 0) 0 0 false), (124,
    .net (.p 0) 0 0 true), (125, .net (.p 1) 0 0 false), (126, .net (.p 1) 0 0 true), (127, .lim [.h] 0 0), (127, .lim [.h] 0 0), (128, .xs [(.h, 1, 0), (.h, 0, 0)]), (128, .xs [(.h, 1, 0), (.h, 0, 0)]), (129, .lim [.h] 1 0),
    (129, .lim [.h] 1 0), (130, .lim [.h] 2 0), (130, .lim [.h] 2 0), (131, .xs [(.h, 2, 0), (.h, 1, 0)]), (131, .xs [(.h, 2, 0), (.h, 1, 0)]), (132, .xs [(.h, 2, 0), (.h, 0, 0)]), (132, .xs [(.h, 2, 0), (.h, 0, 0)]), (133,
    .net (.p 0) 2 0 false), (134, .net (.p 0) 2 0 true), (135, .net (.p 1) 2 0 false), (136, .net (.p 1) 2 0 true)]

/-- The sums times the high factor, at the directive 4754. -/
def c4754 : Cut2 := mkO 4754
  [(.rcx, .var 29), (.rdx, .var 102), (.rsi, .var 103), (.rdi, .var 104), (.r8, .var 105), (.r13, .lit 576460752303423488)]
  [(.mm0, [.var 106, .var 107]), (.mm1, [.var 145, .var 146, .var 147, .var 148]), (.mm2, [.var 149, .var 150, .var 151, .var 152]), (.mm3, [.var 112, .var 113]), (.mm4, [.var 114, .var 115]), (.mm5, [.var 127, .lit 0, .var 127,
    .lit 0]), (.mm6, [.var 128, .lit 0, .var 128, .lit 0]), (.mm7, [.var 129, .lit 0, .var 129, .lit 0]), (.mm8, [.var 130, .lit 0, .var 130, .lit 0]), (.mm9, [.var 131, .lit 0, .var 131, .lit 0]), (.mm10, [.var 132, .lit 0,
    .var 132, .lit 0]), (.mm11, [.var 153, .var 153, .var 154, .var 154]), (.mm12, [.var 155, .var 155, .var 156, .var 156]), (.mm13, [.var 141, .var 142, .var 143, .var 144]), (.mm14, [.bin .xor .W64 (jo (.var 116)) (.var 110),
    .bin .xor .W64 (.lit 0) (.var 111), .bin .xor .W64 (jo (.var 108)) (.var 111), .lit 0]), (.mm15, [.lit 7815787534036572928, .lit 14112292170975327407, .lit 7815787534036572928, .lit 14112292170975327407])]
  []

/-- What the ghosts of `c4754` are. -/
def Fc4754 : List (Nat × Fact RB) :=
  [(41, .lim [.u 0] 0 0), (42, .lim [.u 0] 1 0), (43, .lim [.u 0] 2 0), (44, .lim [.u 1] 0 0), (45, .lim [.u 1] 1 0), (46, .lim [.u 1] 2 0), (47, .lim [.u 2] 0 0), (48, .lim [.u 2] 1 0), (49, .lim [.u 2] 2 0), (50, .lim [.u 3] 0 0),
    (51, .lim [.u 3] 1 0), (52, .lim [.u 3] 2 0), (106, .lim [.s 2] 0 0), (107, .lim [.s 2] 1 0), (108, .lim [.s 1] 0 0), (110, .lim [.s 0] 2 0), (111, .lim [.s 1] 2 0), (112, .lim [.s 2] 2 0), (113, .lim [.s 3] 2 0), (114,
    .lim [.s 3] 0 0), (115, .lim [.s 3] 1 0), (116, .lim [.s 0] 0 0), (127, .lim [.h] 0 0), (127, .lim [.h] 0 0), (128, .xs [(.h, 1, 0), (.h, 0, 0)]), (128, .xs [(.h, 1, 0), (.h, 0, 0)]), (129, .lim [.h] 1 0), (129,
    .lim [.h] 1 0), (130, .lim [.h] 2 0), (130, .lim [.h] 2 0), (131, .xs [(.h, 2, 0), (.h, 1, 0)]), (131, .xs [(.h, 2, 0), (.h, 1, 0)]), (132, .xs [(.h, 2, 0), (.h, 0, 0)]), (132, .xs [(.h, 2, 0), (.h, 0, 0)]), (145,
    .lim [.p 0] 0 0), (146, .lim [.p 0] 1 0), (147, .lim [.p 1] 0 0), (148, .lim [.p 1] 1 0), (149, .lim [.p 0] 2 0), (151, .lim [.p 1] 2 0)]

/-- The sums times the high factor, at the directive 4776. -/
def c4776 : Cut2 := mkO 4776
  [(.rcx, .var 29), (.rdx, .var 102), (.rsi, .var 103), (.rdi, .var 104), (.r8, .var 105), (.r13, .lit 576460752303423488)]
  [(.mm0, [.var 157, .var 158, .var 159, .var 160]), (.mm1, [.var 145, .var 146, .var 147, .var 148]), (.mm2, [.var 149, .var 150, .var 151, .var 152]), (.mm3, [.var 161, .var 162, .var 163, .var 164]), (.mm4, [.var 165, .var 166,
    .var 167, .var 168]), (.mm5, [.bin .clmul .W64 (.var 127) (jo (.var 106)), .bin .clmulhi .W64 (.var 127) (jo (.var 106)), .bin .clmul .W64 (.var 127) (jo (.var 114)), .bin .clmulhi .W64 (.var 127) (jo (.var 114))]), (.mm6,
    [.bin .clmul .W64 (.var 132) (.bin .xor .W64 (jo (.var 106)) (.var 112)), .bin .clmulhi .W64 (.var 132) (.bin .xor .W64 (jo (.var 106)) (.var 112)), .bin .clmul .W64 (.var 132) (.bin .xor .W64 (jo (.var 114)) (.var 113)),
    .bin .clmulhi .W64 (.var 132) (.bin .xor .W64 (jo (.var 114)) (.var 113))]), (.mm7, [.bin .clmul .W64 (.var 129) (jo (.var 107)), .bin .clmulhi .W64 (.var 129) (jo (.var 107)), .bin .clmul .W64 (.var 129) (jo (.var 115)),
    .bin .clmulhi .W64 (.var 129) (jo (.var 115))]), (.mm8, [.bin .clmul .W64 (.var 130) (.var 112), .bin .clmulhi .W64 (.var 130) (.var 112), .bin .clmul .W64 (.var 130) (.var 113), .bin .clmulhi .W64 (.var 130) (.var 113)]),
    (.mm9, [.var 131, .lit 0, .var 131, .lit 0]), (.mm10, [.var 132, .lit 0, .var 132, .lit 0]), (.mm11, [jo (.var 106), .lit 0, jo (.var 114), .lit 0]), (.mm12, [.var 114, .var 114, .var 114, .var 114]), (.mm13, [.var 141,
    .var 142, .var 143, .var 144]), (.mm14, [.bin .xor .W64 (jo (.var 116)) (.var 110), .bin .xor .W64 (.lit 0) (.var 111), .bin .xor .W64 (jo (.var 108)) (.var 111), .lit 0]), (.mm15, [.lit 7815787534036572928,
    .lit 14112292170975327407, .lit 7815787534036572928, .lit 14112292170975327407])]
  []

/-- What the ghosts of `c4776` are. -/
def Fc4776 : List (Nat × Fact RB) :=
  [(41, .lim [.u 0] 0 0), (42, .lim [.u 0] 1 0), (43, .lim [.u 0] 2 0), (44, .lim [.u 1] 0 0), (45, .lim [.u 1] 1 0), (46, .lim [.u 1] 2 0), (47, .lim [.u 2] 0 0), (48, .lim [.u 2] 1 0), (49, .lim [.u 2] 2 0), (50, .lim [.u 3] 0 0),
    (51, .lim [.u 3] 1 0), (52, .lim [.u 3] 2 0), (106, .lim [.s 2] 0 0), (107, .lim [.s 2] 1 0), (108, .lim [.s 1] 0 0), (110, .lim [.s 0] 2 0), (111, .lim [.s 1] 2 0), (112, .lim [.s 2] 2 0), (113, .lim [.s 3] 2 0), (114,
    .lim [.s 3] 0 0), (115, .lim [.s 3] 1 0), (116, .lim [.s 0] 0 0), (127, .lim [.h] 0 0), (127, .lim [.h] 0 0), (129, .lim [.h] 1 0), (129, .lim [.h] 1 0), (130, .lim [.h] 2 0), (130, .lim [.h] 2 0), (131, .xs [(.h, 2, 0), (.h,
    1, 0)]), (131, .xs [(.h, 2, 0), (.h, 1, 0)]), (132, .xs [(.h, 2, 0), (.h, 0, 0)]), (132, .xs [(.h, 2, 0), (.h, 0, 0)]), (145, .lim [.p 0] 0 0), (146, .lim [.p 0] 1 0), (147, .lim [.p 1] 0 0), (148, .lim [.p 1] 1 0), (149,
    .lim [.p 0] 2 0), (151, .lim [.p 1] 2 0), (157, .net (.p 2) 1 0 false), (158, .net (.p 2) 1 0 true), (159, .net (.p 3) 1 0 false), (160, .net (.p 3) 1 0 true), (161, .net (.p 2) 0 0 false), (162, .net (.p 2) 0 0 true), (163,
    .net (.p 3) 0 0 false), (164, .net (.p 3) 0 0 true), (165, .net (.p 2) 2 0 false), (166, .net (.p 2) 2 0 true), (167, .net (.p 3) 2 0 false), (168, .net (.p 3) 2 0 true)]

/-- The sums times the high factor, at the directive 4795. -/
def c4795 : Cut2 := mkO 4795
  [(.rcx, .var 29), (.rdx, .var 102), (.rsi, .var 103), (.rdi, .var 104), (.r8, .var 105), (.r13, .lit 576460752303423488)]
  [(.mm0, [.var 169, .var 170, .var 171, .var 172]), (.mm1, [.var 145, .var 146, .var 147, .var 148]), (.mm2, [.var 149, .var 150, .var 151, .var 152]), (.mm3, [.var 173, .var 174, .var 175, .var 176]), (.mm4, [.var 177, .var 177,
    .var 178, .var 178]), (.mm5, [.var 179, .var 179, .var 180, .var 180]), (.mm6, [.bin .clmul .W64 (.var 132) (.bin .xor .W64 (jo (.var 106)) (.var 112)),
    .bin .clmulhi .W64 (.var 132) (.bin .xor .W64 (jo (.var 106)) (.var 112)), .bin .clmul .W64 (.var 132) (.bin .xor .W64 (jo (.var 114)) (.var 113)), .bin .clmulhi .W64 (.var 132) (.bin .xor .W64 (jo (.var 114)) (.var 113))]),
    (.mm7, [.bin .clmul .W64 (.var 129) (jo (.var 107)), .bin .clmulhi .W64 (.var 129) (jo (.var 107)), .bin .clmul .W64 (.var 129) (jo (.var 115)), .bin .clmulhi .W64 (.var 129) (jo (.var 115))]), (.mm8,
    [.bin .clmul .W64 (.var 130) (.var 112), .bin .clmulhi .W64 (.var 130) (.var 112), .bin .clmul .W64 (.var 130) (.var 113), .bin .clmulhi .W64 (.var 130) (.var 113)]), (.mm9, [.var 131, .lit 0, .var 131, .lit 0]), (.mm10,
    [.var 132, .lit 0, .var 132, .lit 0]), (.mm11, [jo (.var 106), .lit 0, jo (.var 114), .lit 0]), (.mm12, [.var 114, .var 114, .var 114, .var 114]), (.mm13, [.var 141, .var 142, .var 143, .var 144]), (.mm14,
    [.bin .xor .W64 (jo (.var 116)) (.var 110), .bin .xor .W64 (.lit 0) (.var 111), .bin .xor .W64 (jo (.var 108)) (.var 111), .lit 0]), (.mm15, [.lit 7815787534036572928, .lit 14112292170975327407, .lit 7815787534036572928,
    .lit 14112292170975327407])]
  []

/-- What the ghosts of `c4795` are. -/
def Fc4795 : List (Nat × Fact RB) :=
  [(41, .lim [.u 0] 0 0), (42, .lim [.u 0] 1 0), (43, .lim [.u 0] 2 0), (44, .lim [.u 1] 0 0), (45, .lim [.u 1] 1 0), (46, .lim [.u 1] 2 0), (47, .lim [.u 2] 0 0), (48, .lim [.u 2] 1 0), (49, .lim [.u 2] 2 0), (50, .lim [.u 3] 0 0),
    (51, .lim [.u 3] 1 0), (52, .lim [.u 3] 2 0), (106, .lim [.s 2] 0 0), (107, .lim [.s 2] 1 0), (108, .lim [.s 1] 0 0), (110, .lim [.s 0] 2 0), (111, .lim [.s 1] 2 0), (112, .lim [.s 2] 2 0), (113, .lim [.s 3] 2 0), (114,
    .lim [.s 3] 0 0), (115, .lim [.s 3] 1 0), (116, .lim [.s 0] 0 0), (129, .lim [.h] 1 0), (129, .lim [.h] 1 0), (130, .lim [.h] 2 0), (130, .lim [.h] 2 0), (131, .xs [(.h, 2, 0), (.h, 1, 0)]), (131, .xs [(.h, 2, 0), (.h, 1,
    0)]), (132, .xs [(.h, 2, 0), (.h, 0, 0)]), (132, .xs [(.h, 2, 0), (.h, 0, 0)]), (145, .lim [.p 0] 0 0), (146, .lim [.p 0] 1 0), (147, .lim [.p 1] 0 0), (148, .lim [.p 1] 1 0), (149, .lim [.p 0] 2 0), (151, .lim [.p 1] 2 0),
    (169, .lim [.p 2] 0 0), (170, .lim [.p 2] 1 0), (171, .lim [.p 3] 0 0), (172, .lim [.p 3] 1 0), (173, .lim [.p 2] 2 0), (175, .lim [.p 3] 2 0)]

end

end ProverAsm.Bus.X64.Products.Two.Odd
