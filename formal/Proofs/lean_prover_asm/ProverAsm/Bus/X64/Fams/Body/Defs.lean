module

public import ProverAsm.Bus.X64.Fams.Cuts
public import ProverAsm.Bus.X64.FoldWindow.RowArith
public import ProverAsm.Bus.X64.Products.Closure.KitAbs

/-!
# `fold_and_message_scalar`'s task: a row's fold, its cuts

From a row's cut `fo` (directive 211) to the row's four scalars stored (323): the first two products'
unreduced words (248), reduced and the last two's unreduced (271), the last two reduced (296), each
child `v[c]` plus its product (323). Generated from the walks' leaves (`Closure.absCut`,
`Closure.deriveFacts`), over `FoldWindow.RowArith`'s atoms (the row's left half `lo c` from region 18,
its right half `hi c` from region 19, the challenge from region 13: `famsArith`). Each walk's module
(`Body.W1` … `W4`) checks its edge and its facts; `Body.W5` the edges back to `fo` and to `nx`.

The edges into `fo`: from a segment (`σSf`), from the row before (`σRf`); to `nx` (`σN`).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (RA rowVal rowArith rowArith_ok)
open LeanVM.Parameters

@[expose] public section

/-- An 8-byte load's atom: the row's left half's scalar `o / 24` (region 18), its right half's
(region 19), the challenge (region 13). -/
def famsLoad (rg off : Nat) : Option (RA × Nat × Nat) :=
  if rg = 18 ∧ off < 96 ∧ off % 8 = 0 then some (.lo (off / 24), off % 24 / 8, 0)
  else if rg = 19 ∧ off < 96 ∧ off % 8 = 0 then some (.hi (off / 24), off % 24 / 8, 0)
  else if rg = 13 ∧ off < 24 ∧ off % 8 = 0 then some (.ch, off / 8, 0)
  else none

/-- The arithmetic of a row's fold in the task: the row's scalars `x`, the challenge `r`. -/
def famsArith (x : Nat → E) (r : E) : Arith RA := { rowArith x r with load := famsLoad }

theorem famsArith_ok (x : Nat → E) (r : E) : (famsArith x r).Ok := rowArith_ok x r

/-- The checks' arithmetic: every atom zero. -/
def FX : Arith RA := famsArith (fun _ => 0) 0

/-- The checks read no value of the arithmetic. -/
theorem factsOk_fams (x : Nat → E) (r : E) (σ : List (Nat × Sym)) (F F' : List (Nat × Fact RA))
    (spec : Nat → Nat → Nat → List (TermD (Lf RA))) :
    factsOk (famsArith x r) σ F F' spec = factsOk FX σ F F' spec := rfl

/-- `4 · (x - 2 first)`, a stage index at `sg` (R8 of the segment's end, R9 of the row). -/
def q4 (x : Sym) : Sym := .bin .shl .W64 (.bin .sub .W64 x row0) (.lit 2)

/-- The gap's rows by the stage's indices: `(R8 - R9) / 4`. -/
def leftS : Sym := .bin .shr .W64 (.bin .sub .W64 (q4 (.var 51)) (q4 (.var 40))) (.lit 2)

/-- The gap's rows: `end - row`, or `0` past the end. -/
def gapS : Sym := .ite (.not (.cmp .ult .W64 (.var 51) (.var 40))) (.bin .sub .W64 (.var 51) (.var 40)) (.lit 0)

/-- `3 · row`. -/
def t3S : Sym := .bin .add .W64 (.var 40) (.bin .mul .W64 (.var 40) (.lit 2))

/-- The row's right half: the rows' past `8 row + 4` (`o8`, `o192` the row's offsets), or the
identity row when the rows have no `8 row + 8`. -/
def rightS (o8 o192 n : Sym) : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .add .W64 o8 (.lit 7)) n)) (.label onesL) (.bin .add .W64 (.load 12 8 8) o192)

/-- The edge from a segment to its first row: the rows left, the row's offsets, its output, its
halves, the rows' buffer and count. -/
def σSf : List (Nat × Sym) :=
  let o8 : Sym := .bin .shl .W64 (.var 40) (.lit 3)
  let o192 : Sym := .bin .add .W64 (.lit 96) (.bin .shl .W64 t3S (.lit 6))
  let out : Sym := .bin .add .W64 (.var 45) (.bin .shl .W64 t3S (.lit 5))
  [(53, .ite (.cmp .ult .W64 leftS gapS) leftS gapS), (54, o8), (55, o192), (56, out),
    (57, rightS o8 o192 (.load 12 16 8)), (65, .load 12 8 8), (66, .load 12 16 8), (58, .bin .sub .W64 out (.lit 64)),
    (59, .bin .sub .W64 (.bin .add .W64 (.load 12 8 8) o192) (.lit 96))]

/-- The edge from a row to the next. -/
def σRf : List (Nat × Sym) :=
  let o8 : Sym := .bin .add .W64 (.lit 8) (.var 54)
  let o192 : Sym := .bin .add .W64 (.lit 192) (.var 55)
  let out : Sym := .bin .add .W64 (.lit 96) (.var 56)
  [(53, .bin .sub .W64 (.var 53) (.lit 1)), (54, o8), (55, o192), (56, out), (57, rightS o8 o192 (.var 66)),
    (65, .load 12 8 8), (58, .bin .sub .W64 out (.lit 64)), (59, .bin .sub .W64 (.bin .add .W64 (.load 12 8 8) o192) (.lit 96))]

/-- The edge to a segment done: the row the segment's end, the next head's keep flag. -/
def σN : List (Nat × Sym) := [(40, .var 51), (41, .var 48)]

/-- The table's lanes. -/
def tblL : List Sym := [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1,
  .lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1]

/-- The row's fold at directive 248. -/
def c248 : Cut2 := { fo with i := 248, vregs :=
  [(.mm0, tblL), (.mm1, [.var 100, .var 101, .var 102, .var 103]), (.mm2, [.var 104, .lit 0, .var 104, .lit 0]), (.mm3, [.var 105, .lit 0, .var 105, .lit 0]), (.mm4, [.var 106, .lit 0, .var 106, .lit 0]), (.mm5, [.var 107, .lit 0, .var 107, .lit 0]), (.mm6, [.var 108, .var 109, .var 110, .var 111]), (.mm7, [.var 112, .lit 0, .var 112, .lit 0]), (.mm8, [.var 113, .lit 0, .var 113, .lit 0]), (.mm10, [.var 114, .var 115, .var 116, .var 117]), (.mm11, [.var 118, .var 119, .var 120, .var 121]), (.mm12, [.var 122, .var 123, .var 124, .var 125]), (.mm13, [.var 126, .var 127, .var 128, .var 129])] }

/-- `c248`'s facts. -/
def F248 : List (Nat × Fact RA) := [(100, .lim [.lo 1] 1 0), (101, .lim [.lo 1] 2 0), (102, .lim [.lo 2] 0 0), (103, .lim [.lo 2] 1 0), (104, .lim [.ch] 1 0), (105, .lim [.ch] 0 0), (106, .lim [.ch] 2 0), (107, .xs [(.ch, 2, 0), (.ch, 1, 0)]), (108, .lim [.lo 2] 2 0), (109, .lim [.lo 3] 0 0), (110, .lim [.lo 3] 1 0), (111, .lim [.lo 3] 2 0), (112, .xs [(.ch, 2, 0), (.ch, 0, 0)]), (113, .xs [(.ch, 1, 0), (.ch, 0, 0)]), (114, .net (.prd 0) 0 0 false), (115, .net (.prd 0) 0 0 true), (116, .net (.prd 1) 0 0 false), (117, .net (.prd 1) 0 0 true), (118, .lim [.lo 0] 0 0), (119, .lim [.lo 0] 1 0), (120, .lim [.lo 0] 2 0), (121, .lim [.lo 1] 0 0), (122, .net (.prd 0) 1 0 false), (123, .net (.prd 0) 1 0 true), (124, .net (.prd 1) 1 0 false), (125, .net (.prd 1) 1 0 true), (126, .net (.prd 0) 2 0 false), (127, .net (.prd 0) 2 0 true), (128, .net (.prd 1) 2 0 false), (129, .net (.prd 1) 2 0 true)]

/-- The row's fold at directive 271. -/
def c271 : Cut2 := { fo with i := 271, vregs :=
  [(.mm0, tblL), (.mm1, [.var 100, .var 101, .var 102, .var 103]), (.mm2, [.var 104, .lit 0, .var 104, .lit 0]), (.mm3, [.var 105, .lit 0, .var 105, .lit 0]), (.mm4, [.var 106, .lit 0, .var 106, .lit 0]), (.mm5, [.var 107, .lit 0, .var 107, .lit 0]), (.mm6, [.var 108, .var 109, .var 110, .var 111]), (.mm7, [.var 112, .lit 0, .var 112, .lit 0]), (.mm8, [.var 113, .lit 0, .var 113, .lit 0]), (.mm9, [.var 200, .var 201, .var 202, .var 203]), (.mm10, [.var 204, .var 205, .var 206, .var 207]), (.mm11, [.var 208, .var 209, .var 210, .var 211])] }

/-- `c271`'s facts. -/
def F271 : List (Nat × Fact RA) := [(100, .lim [.lo 1] 1 0), (101, .lim [.lo 1] 2 0), (102, .lim [.lo 2] 0 0), (103, .lim [.lo 2] 1 0), (104, .lim [.ch] 1 0), (105, .lim [.ch] 0 0), (106, .lim [.ch] 2 0), (107, .xs [(.ch, 2, 0), (.ch, 1, 0)]), (108, .lim [.lo 2] 2 0), (109, .lim [.lo 3] 0 0), (110, .lim [.lo 3] 1 0), (111, .lim [.lo 3] 2 0), (112, .xs [(.ch, 2, 0), (.ch, 0, 0)]), (113, .xs [(.ch, 1, 0), (.ch, 0, 0)]), (200, .lim [.prd 0] 0 0), (201, .lim [.prd 0] 1 0), (202, .lim [.prd 1] 0 0), (203, .lim [.prd 1] 1 0), (204, .lim [.prd 0] 2 0), (206, .lim [.prd 1] 2 0), (208, .lim [.prd 0, .lo 0] 0 0), (209, .lim [.prd 0, .lo 0] 1 0), (210, .lim [.prd 0, .lo 0] 2 0), (211, .lim [.prd 1, .lo 1] 0 0)]

/-- The row's fold at directive 296. -/
def c296 : Cut2 := { fo with i := 296, vregs :=
  [(.mm0, tblL), (.mm1, [.var 100, .var 101, .var 102, .var 103]), (.mm2, [.var 300, .var 301, .var 302, .var 303]), (.mm4, [.var 304, .var 305, .var 306, .var 307]), (.mm5, [.var 308, .var 309, .var 310, .var 311]), (.mm6, [.var 108, .var 109, .var 110, .var 111]), (.mm9, [.var 200, .var 201, .var 202, .var 203]), (.mm10, [.var 204, .var 205, .var 206, .var 207]), (.mm11, [.var 208, .var 209, .var 210, .var 211])] }

/-- `c296`'s facts. -/
def F296 : List (Nat × Fact RA) := [(100, .lim [.lo 1] 1 0), (101, .lim [.lo 1] 2 0), (102, .lim [.lo 2] 0 0), (103, .lim [.lo 2] 1 0), (108, .lim [.lo 2] 2 0), (109, .lim [.lo 3] 0 0), (110, .lim [.lo 3] 1 0), (111, .lim [.lo 3] 2 0), (200, .lim [.prd 0] 0 0), (201, .lim [.prd 0] 1 0), (202, .lim [.prd 1] 0 0), (203, .lim [.prd 1] 1 0), (204, .lim [.prd 0] 2 0), (206, .lim [.prd 1] 2 0), (208, .lim [.prd 0, .lo 0] 0 0), (209, .lim [.prd 0, .lo 0] 1 0), (210, .lim [.prd 0, .lo 0] 2 0), (211, .lim [.prd 1, .lo 1] 0 0), (300, .net (.prd 2) 2 0 false), (301, .net (.prd 2) 2 0 true), (302, .net (.prd 3) 2 0 false), (303, .net (.prd 3) 2 0 true), (304, .net (.prd 2) 0 0 false), (305, .net (.prd 2) 0 0 true), (306, .net (.prd 3) 0 0 false), (307, .net (.prd 3) 0 0 true), (308, .net (.prd 2) 1 0 false), (309, .net (.prd 2) 1 0 true), (310, .net (.prd 3) 1 0 false), (311, .net (.prd 3) 1 0 true)]

/-- The row's fold at directive 323; its walk's call (`slice_index_fail`, the next row past the rows)
returns at 1337. -/
def c323 : Cut2 := { fo with i := 323, ret := 1337, vregs :=
  [(.mm0, tblL), (.mm1, [.var 400, .var 401, .var 402, .var 403]), (.mm2, [.var 404, .var 405, .var 406, .var 407]), (.mm11, [.var 208, .var 209, .var 210, .var 211])] }

/-- `c323`'s facts. -/
def F323 : List (Nat × Fact RA) := [(208, .lim [.prd 0, .lo 0] 0 0), (209, .lim [.prd 0, .lo 0] 1 0), (210, .lim [.prd 0, .lo 0] 2 0), (211, .lim [.prd 1, .lo 1] 0 0), (400, .lim [.prd 1, .lo 1] 1 0), (401, .lim [.prd 1, .lo 1] 2 0), (402, .lim [.prd 2, .lo 2] 0 0), (403, .lim [.prd 2, .lo 2] 1 0), (404, .lim [.prd 2, .lo 2] 2 0), (405, .lim [.prd 3, .lo 3] 0 0), (406, .lim [.prd 3, .lo 3] 1 0), (407, .lim [.prd 3, .lo 3] 2 0)]

end

end ProverAsm.Bus.X64.Fams
