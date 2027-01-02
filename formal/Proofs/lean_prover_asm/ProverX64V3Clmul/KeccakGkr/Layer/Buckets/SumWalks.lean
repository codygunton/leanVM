module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowWalksState
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowWalksState
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1
import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The transposes' loop, run by the symbolic executor (x86-64)

From the rows' end (directive `1327`) to the next task (`1863`).

- `wMs`, `wCol`, `wWrd`: the columns cleared, the weights' vector and the first sum, a payload word's first limb. `wGat`: a limb's `64` rows gathered (`gat_sym`).
- `wS8`, `wS4`, `wS2`, `wS1`, `wFix`: `transpose64`'s swaps and its last step. Each permutes the bits of the `64` words (`sw_perm`), together they transpose (`thru_ok`).
- `wChk`, `wPrd`: the sums' bounds, and a product added to its sum (`prd_mem`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
open ProverAsm.Witness.X64
open ProverAsm.Witness.X64.Transpose (permW atLit)

@[expose] public section

/-- The whole frame. -/
def frT : Tp where
  f0 := frB

/-- At `1333`: the frame; the closure's words. -/
def colT : Tp where
  f0 := frB
  sz := [24]
  ro := [1]
  aliases := [(.reg .r13, 1, 0)]

/-- At `1492`, RSI the limb, RDX at the word of row `0`, R9 the column's offset: the frame, the column, and the rows from that word. -/
def gatT : Tp where
  f0 := 1792
  sz := [512, 12104]
  ro := [2]
  aliases := [(adS (.ptr 0 0) (.reg .r9), 1, -7648), (adS (.reg .rdx) (.bin .shl .W64 (adS (.reg .rsi) (.bin .mul .W64 (.reg .rsi) (.lit 2))) (.lit 12)), 2, 0)]

/-- A swap's stage: the frame, and its mask. -/
def swT (n : Nat) (regs : List (Reg64 × Sym)) : Tp where
  f0 := 1792
  ns := [n]
  regs := regs

/-- At `1352`, R9 the column's offset: the frame, the column. -/
def fixT : Tp where
  f0 := 1792
  sz := [512]
  ns := [24]
  aliases := [(adS (.ptr 0 0) (.reg .r9), 1, -7648)]

/-- At `1814`, RAX at the third column's word, RDX the sum's offset: the frame's head, the weights' vector, the weight, the columns' words, the sum. -/
def prdT : Tp where
  f0 := 32
  sz := [24, 24, 1032, 48]
  ro := [1, 2, 3]
  aliases := [(.reg .rcx, 1, 0), (adS (.load 1 8 8) (.bin .mul .W64 (adS (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8)), 2, 0), (.reg .rax, 3, 1024),
    (adS (.load 0 0 8) (.reg .rdx), 4, 32)]

end

set_option Elab.async false

sym_walk wMs := runZ code jumps [1332] 0 1327 frT.tpl.S
sym_walk wCol := runZ code jumps [1343, 1985] 0 1333 colT.tpl.S
sym_walk wWrd := runZ code jumps [1492] 0 1343 frT.tpl.S
sym_walk wGat := runZ code jumps [1686] 0 1492 gatT.tpl.S
sym_walk wS8 := runZ code jumps [1716] 0 1686 (swT 6 [(.r15, .ptr 0 1536)]).tpl.S
sym_walk wS4 := runZ code jumps [1747] 0 1716 (swT 21 []).tpl.S
sym_walk wS2 := runZ code jumps [1776] 0 1747 (swT 22 []).tpl.S
sym_walk wS1 := runZ code jumps [1352] 0 1776 (swT 23 []).tpl.S
sym_walk wFix := runZ code jumps [1492, 1804] 0 1352 fixT.tpl.S
sym_walk wChk := runZ code jumps [1814, 1909, 1915] 0 1804 smT.tpl.S
sym_walk wPrd := runZ code jumps [1814, 1951, 1343, 1863] 0 1814 prdT.tpl.S

@[expose] public section

/-- The source of a bit with the form `b`: a bit of a word at the start. -/
def srcT (b : List Term) : Option (Nat × Nat × Nat) :=
  match b with
  | [(.load r' o' n, c')] => if n = 8 then some (r', o', c') else none
  | _ => none

/-- The source of bit `c` of the word at `o` of region `r`. -/
def srcR (S : SState) (r o c : Nat) : Option (Nat × Nat × Nat) := srcT ((bitsOf (loadSym S.mem r o 8)).at c)

/-- The bits `B` of word `z`, `n` of them from bit `c`, come from where the map `bs` says. -/
def rowOk (bs : List Nat) (z : Nat) : Nat → Nat → Bits → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | n + 1, c, b :: B => (let p := permW bs z c; srcT b == some (0, 1280 + 8 * p.1, p.2)) && atLit (c + 1) fun c ↦ rowOk bs z n c B

/-- **The stage permutes the bits of the `64` words** from `1280`, into those from `base` of region `r`: bit `k` of the index `64 z + c` goes to `bs[k]`. The bits of a word are made once. -/
def PermOk (S : SState) (r base : Nat) (bs : List Nat) : Bool :=
  (List.range 64).all fun z ↦ rowOk bs z 64 0 (bitsOf (loadSym S.mem r (base + 8 * z) 8))

/-- The stages' maps, the last first. -/
def bsL : List (List Nat) :=
  [[1, 2, 4, 8, 64, 128, 256, 512, 1024, 2048, 16, 32], [256, 2, 4, 8, 16, 32, 64, 128, 1, 512, 1024, 2048], [1, 512, 4, 8, 16, 32, 64, 128, 256, 2, 1024, 2048],
    [1, 2, 1024, 8, 16, 32, 64, 128, 256, 512, 4, 2048], [1, 2, 4, 2048, 16, 32, 64, 128, 256, 512, 1024, 8]]

/-- The source of bit `c` of word `z` through the maps `l`. -/
def thru : List (List Nat) → Nat → Nat → Nat × Nat
  | [], z, c => (z, c)
  | bs :: l, z, c => match permW bs z c with
    | (z', c') => thru l z' c'

/-- The row of word `i` of the gathered block. -/
def gRow (i : Nat) : Nat := 16 * (i % 4) + i / 4

/-- The product's word `j` with the coefficients `a` of the weight and `b` of the column, as `mulUnreduced` computes it. -/
def prdS (j : Nat) : Sym :=
  let a i : Sym := .load 2 (8 * i) 8
  let b i : Sym := .load 3 (512 * i) 8
  let m (x y : Sym) : Sym := if j % 2 = 0 then .bin .clmul .W64 x y else .bin .clmulhi .W64 x y
  if j / 2 = 0 then xS (m (a 0) (b 0)) (xS (m (xS (a 1) (a 2)) (xS (b 1) (b 2))) (xS (m (a 1) (b 1)) (m (a 2) (b 2))))
  else if j / 2 = 1 then xS (m (a 0) (b 0)) (xS (m (xS (a 1) (a 2)) (xS (b 1) (b 2))) (m (xS (a 0) (a 1)) (xS (b 0) (b 1))))
  else xS (m (a 0) (b 0)) (xS (m (a 1) (b 1)) (m (xS (a 0) (a 2)) (xS (b 0) (b 2))))

end

public section

theorem ms_regs : keepBut wMs.S0 [.rdx, .rsi, .rdi] = true ∧ wMs.S0.mem = [] ∧ wMs.S0.reg .rdi = some (.ptr 0 7648) ∧ wMs.S0.reg .rsi = some (.lit 0) ∧
    wMs.S0.reg .rdx = some (.lit 1536) := by heavy_decide

theorem col_regs : keepBut wCol.S1 [.rbx, .rcx, .r8, .r12, .r14, .r15] = true ∧ wCol.S1.reg .rbx = some (.load 0 312 8) ∧ wCol.S1.reg .rcx = some (.load 1 16 8) ∧
    wCol.S1.reg .r8 = some (.lit 0) ∧ wCol.S1.reg .r12 = some (.load 0 296 8) ∧ wCol.S1.reg .r14 = some (.ptr 0 8672) ∧ wCol.S1.reg .r15 = some (.ptr 0 1536) ∧
    writesWithin wCol.S1 [(0, 0, 8)] = true ∧ loadSym wCol.S1.mem 0 0 8 = adS (.lit 32) (.load 0 0 8) := by heavy_decide

theorem wrd_regs : keepBut wWrd.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9] = true ∧ wWrd.S0.mem = [] ∧ wWrd.S0.reg .rdx = some (adS (.load 0 672 8) (.bin .mul .W64 (.reg .r8) (.lit 8))) ∧
    wWrd.S0.reg .rsi = some (.lit 0) ∧ wWrd.S0.reg .rdi = some (.reg .r8) ∧ wWrd.S0.reg .r8 = some (adS (.reg .r8) (.lit 1)) ∧ wWrd.S0.reg .r9 = some (.lit 0) := by heavy_decide

theorem gat_regs : keepBut wGat.S0 [.rax, .rsi, .r10] = true ∧ wGat.S0.reg .rsi = some (adS (.reg .rsi) (.lit 1)) ∧ wGat.S0.reg .r10 = some (adS (.reg .r9) (.lit 512)) ∧
    writesWithin wGat.S0 [(0, 1280, 1792), (1, 0, 512)] = true := by heavy_decide

theorem gat_sym : ∀ i < 64, loadSym wGat.S0.mem 0 (1280 + 8 * i) 8 = .load 2 (192 * gRow i) 8 := by heavy_decide

private theorem sw_perm8 : PermOk wS8.S0 0 1280 (bsL.getD 4 []) = true := by heavy_decide

private theorem sw_perm4 : PermOk wS4.S0 0 1280 (bsL.getD 3 []) = true := by heavy_decide

private theorem sw_perm2 : PermOk wS2.S0 0 1280 (bsL.getD 2 []) = true := by heavy_decide

private theorem sw_perm1 : PermOk wS1.S0 0 1280 (bsL.getD 1 []) = true := by heavy_decide

private theorem sw_permFix : PermOk wFix.S0 1 0 (bsL.getD 0 []) = true := by heavy_decide

/-- Each of `transpose64`'s swaps permutes the bits. One check for each: together they are too much for the kernel. -/
theorem sw_perm : PermOk wS8.S0 0 1280 (bsL.getD 4 []) = true ∧ PermOk wS4.S0 0 1280 (bsL.getD 3 []) = true ∧ PermOk wS2.S0 0 1280 (bsL.getD 2 []) = true ∧
    PermOk wS1.S0 0 1280 (bsL.getD 1 []) = true ∧ PermOk wFix.S0 1 0 (bsL.getD 0 []) = true :=
  ⟨sw_perm8, sw_perm4, sw_perm2, sw_perm1, sw_permFix⟩

theorem sw_keep : ∀ S ∈ [wS4.S0, wS2.S0, wS1.S0], keepBut S [.rax, .r11, .r15] = true ∧ S.reg .r15 = some (.reg .r15) := by heavy_decide

theorem sw_regs : keepBut wS8.S0 [.rax, .r11, .r15] = true ∧ wS8.S0.reg .r15 = some (.ptr 0 1536) ∧ (∀ S ∈ [wS4.S0, wS2.S0, wS1.S0], keepBut S [.rax, .r11] = true) ∧
    ∀ S ∈ [wS8.S0, wS4.S0, wS2.S0, wS1.S0], writesWithin S [(0, 1280, 1792)] = true := by heavy_decide

theorem fix_regs : keepBut wFix.S0 [.r9] = true ∧ wFix.S0.reg .r9 = some (.reg .r10) ∧ writesWithin wFix.S0 [(0, 32, 64), (0, 448, 512), (1, 0, 512)] = true := by heavy_decide

/-- **The stages transpose**: bit `b` of word `t` comes from bit `t` of row `b`. -/
theorem thru_ok : ∀ t < 64, ∀ b < 64, (thru bsL t b).2 = t ∧ gRow (thru bsL t b).1 = b ∧ (thru bsL t b).1 < 64 := by decide +kernel

theorem chk_regs : keepBut wChk.S2 [.rax, .rdx, .rdi] = true ∧ wChk.S2.mem = [] ∧ wChk.S2.reg .rax = some (.reg .r14) ∧ wChk.S2.reg .rdx = some (.lit 0) := by heavy_decide

theorem prd_regs : ∀ S ∈ [wPrd.S1, wPrd.S2], keepBut S [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11] = true ∧ S.reg .rax = some (adS (.lit 8) (.reg .rax)) ∧
    S.reg .rdx = some (adS (.lit 48) (.reg .rdx)) := by heavy_decide

theorem prd_mem : writesWithin wPrd.S1 [(4, 0, 48)] = true ∧ writesWithin wPrd.S2 [(0, 0, 8), (4, 0, 48)] = true ∧
    loadSym wPrd.S2.mem 0 0 8 = adS (.lit 3072) (.load 0 0 8) ∧
    ∀ S ∈ [wPrd.S1, wPrd.S2], ∀ j < 6, XorForm.check (loadSym S.mem 4 (8 * j) 8) (xS (prdS j) (.load 4 (8 * j) 8)) = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
