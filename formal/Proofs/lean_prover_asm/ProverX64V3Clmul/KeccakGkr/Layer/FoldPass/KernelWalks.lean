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
symbolic runs, and that each word they store is `foldS`'s term (`fold1_sym`, `fold3_sym`); and the code before each loop, which spreads
the split weights, Barrett's word and the modulus in the frame (`split1_sym`, `split3_sym`).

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
def loop1B : SState :=
  initRo [1, 2] [1472, rowSpan, rowSpan, rowSpan] [(.rsp, .ptr 0 8)] [] [] [(idxS .rbx .rdx, 1, 0), (idxS .rax .rdx, 2, 0), (idxS .r11 .rdx, 3, 0)]

def loop1S : SState := loop1B.setVReg .mm12 (mkLanes 8 (.vreg .mm12))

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

/-- The run leaves one word at `o` of region `r`. -/
def wrote8 (S : SState) (r o : Nat) : Bool := (List.range 8).all fun t ↦ decide (findWrite r (o + t) S.mem = some (wroteS S r o, t))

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
def mod3 (e k : Nat) : Sym := constS (([696, 664, 632] : List Nat).getD k 0) (e / 2 * 2)

/-- Before the loop for one other row (275): region 1 the pointer word
of the weights' `Vec`, whose address the frame has, 2 the weights, 3 the field. -/
def pre1S : SState :=
  initRo [1, 2, 3] [1472, 8, 48, 96] [(.rsp, .ptr 0 8), (.r14, .ptr 3 0)] [] [alignFactAt 0 56 16] [(.load 0 144 8, 1, -8), (.load 1 0 8, 2, 0)]

/-- Before the loop for three other rows (482): region 1 the weights, 2 the field. -/
def pre3S : SState := initRo [1, 2] [1472, 96, 96] [(.rsp, .ptr 0 8), (.r14, .ptr 2 0), (.r12, .ptr 1 0)] [] [alignFactAt 0 56 16]

/-- The field's words in region `r`: Barrett's third word, the modulus. -/
def barS (r : Nat) : Sym := .load r 88 8
def modS (r k : Nat) : Sym := .load r (48 + 8 * k) 8

/-- Word `m` of weight `b + 1` in region `r`. -/
def eqS (r b m : Nat) : Sym := .load r (24 * b + 24 + 8 * m) 8

/-- The places of the spread modulus. -/
def modO1 : List Nat := [376, 344]
def modO3 : List Nat := [696, 664, 632]

end

sym_walk pre1 := run code (jumpTable code) [334] 275 pre1S
sym_walk pre3 := run code (jumpTable code) [626] 482 pre3S
sym_walk loop1 := run code (jumpTable code) [334, 132] 334 loop1S
sym_walk loop3 := run code (jumpTable code) [626, 132] 626 loop3S

public section

theorem wrote8_at {S : SState} {r o : Nat} (h : wrote8 S r o = true) : ∀ t < 8, findWrite r (o + t) S.mem = some (wroteS S r o, t) := fun t ht ↦
  of_decide_eq_true (List.all_eq_true.1 h t (List.mem_range.2 ht))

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

/-- **The constants for one other row**: each of the four lanes at its place is the split weight's word, Barrett's word or the modulus'. -/
theorem split1_sym : ∀ k < 3, ∀ m < 3, ∀ c < 4,
    XorForm.check (wroteS pre1.S0 0 ((split1.getD k []).getD m 0 + 8 * c)) (splitS (barS 3) (modS 3) (eqS 2 0) k m) = true := by
  heavy_decide

theorem const1_sym : ∀ c < 4, wroteS pre1.S0 0 (568 + 8 * c) = barS 3 ∧ ∀ k < 2, wroteS pre1.S0 0 (modO1.getD k 0 + 8 * c) = modS 3 k := by
  heavy_decide

/-- **The constants for three other rows.** -/
theorem split3_sym : ∀ b < 3, ∀ k < 3, ∀ m < 3, ∀ c < 4,
    XorForm.check (wroteS pre3.S0 0 (((split3.getD b []).getD k []).getD m 0 + 8 * c)) (splitS (barS 2) (modS 2) (eqS 1 b) k m) = true := by
  heavy_decide

theorem const3_sym : ∀ c < 4, wroteS pre3.S0 0 (440 + 8 * c) = barS 2 ∧ ∀ k < 3, wroteS pre3.S0 0 (modO3.getD k 0 + 8 * c) = modS 2 k := by
  heavy_decide

/-- Where the words that an iteration stores are, and what else it writes. -/
theorem fold1_writes : (∀ k < 3, ∀ c < 4, wrote8 loop1.S0 3 (12800 * k + 8 * c) = true) ∧
    writesWithin loop1.S0 [(3, 0, 32), (3, 12800, 12832), (3, 25600, 25632)] = true := by
  heavy_decide

theorem fold3_writes : (∀ k < 3, ∀ c < 4, wrote8 loop3.S0 5 (12800 * k + 8 * c) = true) ∧
    writesWithin loop3.S0 [(5, 0, 32), (5, 12800, 12832), (5, 25600, 25632), (0, 216, 312), (0, 472, 600)] = true := by
  heavy_decide

/-- Where the code before the loop keeps the spread constants. -/
theorem split1_writes : ∀ k < 3, ∀ m < 3, ∀ c < 4, wrote8 pre1.S0 0 ((split1.getD k []).getD m 0 + 8 * c) = true := by
  heavy_decide

theorem const1_writes : (∀ c < 4, wrote8 pre1.S0 0 (568 + 8 * c) = true) ∧
    ∀ k < 2, ∀ c < 4, wrote8 pre1.S0 0 (modO1.getD k 0 + 8 * c) = true := by
  heavy_decide

theorem pre1_writes : writesWithin pre1.S0 [(0, 56, 80), (0, 216, 1464)] = true := by
  heavy_decide

/-- Where the code before the loop keeps the spread constants. -/
theorem split3_writes : ∀ b < 3, ∀ k < 3, ∀ m < 3, ∀ c < 4, wrote8 pre3.S0 0 (((split3.getD b []).getD k []).getD m 0 + 8 * c) = true := by
  heavy_decide

theorem const3_writes : (∀ c < 4, wrote8 pre3.S0 0 (440 + 8 * c) = true) ∧
    ∀ k < 3, ∀ c < 4, wrote8 pre3.S0 0 (modO3.getD k 0 + 8 * c) = true := by
  heavy_decide

theorem pre3_writes : writesWithin pre3.S0 [(0, 56, 80), (0, 216, 1464)] = true := by
  heavy_decide

/-! The registers at each run's end. -/

-- Without the kernel's checks (`--dev`), `contradiction` is never run.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem loop1_regs : (∀ r, r ≠ .rsp → r ≠ .rdx → loop1.S0.reg r = some (.reg r)) ∧
    loop1.S0.reg .rsp = some (.ptr 0 8) ∧
    loop1.S0.reg .rdx = some (.bin .add .W64 (.lit 32) (.reg .rdx)) := by
  refine ⟨fun r _ _ ↦ ?_, by decide +kernel, by decide +kernel⟩
  cases r <;> first | decide +kernel | contradiction

theorem loop3_regs : (∀ r, r ≠ .rsp → r ≠ .rdx → loop3.S0.reg r = some (.reg r)) ∧
    loop3.S0.reg .rsp = some (.ptr 0 8) ∧
    loop3.S0.reg .rdx = some (.bin .add .W64 (.lit 32) (.reg .rdx)) := by
  refine ⟨fun r _ _ ↦ ?_, by decide +kernel, by decide +kernel⟩
  cases r <;> first | decide +kernel | contradiction

theorem pre1_regs : (∀ r, r ≠ .rsp → r ≠ .r14 → r ≠ .rax → r ≠ .rdx → r ≠ .rdi → r ≠ .r8 → pre1.S0.reg r = some (.reg r)) ∧
    pre1.S0.reg .rsp = some (.ptr 0 8) ∧
    pre1.S0.reg .r14 = some (.ptr 3 0) ∧
    pre1.S0.reg .rax = some (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8))) ∧
    pre1.S0.reg .rdx = some (.lit 0) := by
  refine ⟨fun r _ _ _ _ _ _ ↦ ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  cases r <;> first | decide +kernel | contradiction

theorem pre3_regs : (∀ r, r ≠ .rsp → r ≠ .r14 → r ≠ .r12 → r ≠ .rdx → r ≠ .rdi → r ≠ .r9 → pre3.S0.reg r = some (.reg r)) ∧
    pre3.S0.reg .rsp = some (.ptr 0 8) ∧
    pre3.S0.reg .r14 = some (.ptr 2 0) ∧
    pre3.S0.reg .r12 = some (.ptr 1 0) ∧
    pre3.S0.reg .rdx = some (.lit 18446744073709538816) := by
  refine ⟨fun r _ _ _ _ _ _ ↦ ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  cases r <;> first | decide +kernel | contradiction

theorem mm12_kept : loop1.S0.vreg .mm12 = some (mkLanes 8 (.vreg .mm12)) ∧ pre1.S0.vreg .mm12 = some (List.replicate 4 (.load 3 64 8)) := by
  decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
