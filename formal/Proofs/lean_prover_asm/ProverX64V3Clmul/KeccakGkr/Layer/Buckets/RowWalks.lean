module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayWalks
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.PayWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1
import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The rows, run by the symbolic executor (x86-64)

`Groups::add_rows` per digit (`.LProverPartClosure1_30`, directive `530`):

- `wHead` (`493 → 530`): the rows', the groups' and the digits' words in the frame. `wDig` (`530 → 545`): a digit's pointers, up to the `memset` of the low nibbles' sums.
- `wLo0` (`546 → 597`), `wBkt` (`597 → 574`, `616`): a bucket's bounds. `wAdd` (`616 → 616`, `574`): a payload added. `wSum` (`574 → 597`, `548`): the bucket added to its two
  nibbles' sums. `wHi` (`548 → 597`, `630`): a high nibble's sum stored.
- `wFold` (`630 → 530`, `1327`): the two nibble arrays folded into eight rows. `fold_sym`: row `i`'s words are `nibS`'s, the fold of `nibbleRowsW` on symbols.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

@[expose] public section

/-- At `493`: the frame; the slot, the closure's words and the groups, which are only read. -/
def headT : Tp where
  f0 := 704
  sz := [72, 24, 48]
  ro := [1, 2, 3]
  aliases := [(.load 0 16 8, 1, 0), (.load 0 8 8, 2, 0), (.load 2 8 8, 3, 0)]

/-- At `530`: the frame. -/
def digT : Tp where
  f0 := 1280 + 3072

/-- At `597`, RCX at the high nibble's bounds, RDX the low nibble: two bounds of a bucket. -/
def bktT : Tp where
  f0 := 32
  sz := [4]
  ro := [1]
  aliases := [(adS (.reg .rcx) (.bin .mul .W64 (.reg .rdx) (.lit 2)), 1, 0)]
  vr := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5]

/-- A 16-bit word, zero-extended. -/
def z16 (s : Sym) : Sym := .un (.zext .W16) .W32 s

/-- At `616`: a position in the order, and its payload. -/
def addT : Tp where
  f0 := 32
  sz := [2, 192]
  ro := [1]
  aliases := [(adS (.reg .rbx) (.reg .rdi), 1, 0),
    (adS (.reg .r13) (.bin .shl .W32 (adS (z16 (.load 1 0 2)) (.bin .mul .W64 (z16 (.load 1 0 2)) (.lit 2))) (.lit 6)), 2, 0)]
  vr := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11]

/-- At `574`, R8 the low nibble's offset: its sum. -/
def sumT : Tp where
  f0 := 32
  sz := [192]
  aliases := [(adS (.ptr 0 0) (.reg .r8), 1, -1280)]
  vr := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11]

/-- At `548`, RAX the high nibble: its sum. -/
def hiT : Tp where
  f0 := 32
  sz := [192]
  aliases := [(adS (.ptr 0 0) (.bin .shl .W64 (adS (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 6)), 1, -7648)]
  vr := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5]

/-- At `630`: the frame, and the digit's eight rows. -/
def foldT : Tp where
  f0 := frB
  sz := [1536]
  aliases := [(.load 0 448 8, 1, 0)]

/-- `nibbleRowsW`'s fold, for any sum `x` and zero `z`. -/
def nibG {α : Type} (x : α → α → α) (z : α) (sums : ℕ → α) : ℕ → α :=
  ([3, 2, 1, 0].foldl (fun (st : (ℕ → α) × (ℕ → α)) i ↦
      let acc := (List.range (2 ^ i)).foldl (fun acc y ↦ x acc (st.1 (2 ^ i + y))) z
      (fun y ↦ if y < 2 ^ i then x (st.1 y) (st.1 (2 ^ i + y)) else st.1 y, Function.update st.2 i acc)) (sums, fun _ ↦ z)).2

/-- Word `w` of row `i < 4` of the nibble array at the frame's offset `o`. -/
def nibS (o w i : ℕ) : Sym := nibG (.bin .xor .W64) (.lit 0) (fun l ↦ .load 0 (o + 192 * l + 8 * w) 8) i

end

set_option Elab.async false

sym_walk wHead := runZ code jumps [530, 1327] 0 493 headT.tpl.S
sym_walk wDig := runZ code jumps [545] 0 530 digT.tpl.S
sym_walk wLo0 := runZ code jumps [597] 0 546 smT.tpl.S
sym_walk wBkt := runZ code jumps [1892, 574, 616] 0 597 bktT.tpl.S
sym_walk wAdd := runZ code jumps [616, 574] 0 616 addT.tpl.S
sym_walk wSum := runZ code jumps [548, 597] 0 574 sumT.tpl.S
sym_walk wHi := runZ code jumps [630, 597] 0 548 hiT.tpl.S
sym_walk wFold := runZ code jumps [530, 519, 1327] 0 630 foldT.tpl.S

public section

theorem fold_sym : ∀ S ∈ [wFold.S0, wFold.S1], ∀ i < 4, ∀ w < 24, XorForm.check (loadSym S.mem 1 (192 * i + 8 * w) 8) (nibS 1280 w i) = true ∧
    XorForm.check (loadSym S.mem 1 (192 * (4 + i) + 8 * w) 8) (nibS 7648 w i) = true := by heavy_decide

/-- The registers of the high nibble's sum, word `w` in lane `w % 4` of register `w / 4`, and those of a bucket's. -/
@[expose] def vA : List RegMm := [.mm5, .mm4, .mm3, .mm2, .mm1, .mm0]
@[expose] def vB : List RegMm := [.mm11, .mm10, .mm9, .mm8, .mm7, .mm6]

/-- Word `w` of the sum in the registers `l`. -/
@[expose] def vW (S : SState) (l : List RegMm) (w : Nat) : Sym := vlaneAt ((S.vreg (l.getD (w / 4) .mm0)).getD []) (w % 4)

/-- The registers `l` are known. -/
@[expose] def vKn (S : SState) (l : List RegMm) : Bool := l.all fun r ↦ (S.vreg r).isSome

/-- The registers that a walk keeps, but those of `l`. -/
@[expose] def keepBut (S : SState) (l : List Reg64) : Bool := S.reg .rsp == some (.ptr 0 0) && allRegs.all fun r ↦ r == .rsp || l.contains r || S.reg r == some (.reg r)

/-- Word `w` of the registers `l` at a walk's start. -/
@[expose] def vS (l : List RegMm) (w : Nat) : Sym := .vreg (l.getD (w / 4) .mm0) (w % 4)

@[expose] def xS (a b : Sym) : Sym := .bin .xor .W64 a b

/-- The minimum that `cmovb` picks. -/
@[expose] def minS (a b : Sym) : Sym := .ite (.cmp .ult .W64 a b) a b

theorem head_regs : keepBut wHead.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r13, .r14] = true ∧ wHead.S2.reg .rax = some (.lit 0) ∧ wHead.S2.reg .rbx = some (.load 3 8 8) ∧
    wHead.S2.reg .rdx = some (.load 3 32 8) ∧ wHead.S2.reg .rsi = some (.load 1 32 8) ∧ wHead.S2.reg .r13 = some (.reg .r12) ∧
    wHead.S2.reg .r14 = some (minS (.load 1 40 8) (.reg .r14)) ∧
    ([(248, .load 3 8 8), (256, .load 1 40 8), (264, .lit 1), (272, .load 3 32 8), (280, .load 1 32 8), (288, minS (minS (.load 3 40 8) (.load 3 16 8)) (.lit 24)), (672, .load 1 32 8)] : List (Nat × Sym)).all
      (fun p ↦ loadSym wHead.S2.mem 0 p.1 8 == p.2) = true ∧ writesWithin wHead.S2 [(0, 248, 296), (0, 672, 704)] = true := by heavy_decide

theorem dig_regs : keepBut wDig.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r15] = true ∧ wDig.S0.reg .rdx = some (.lit 3072) ∧ wDig.S0.reg .rsi = some (.lit 0) ∧
    wDig.S0.reg .rdi = some (.ptr 0 1280) ∧ wDig.S0.reg .r15 = some (adS (.reg .rdx) (adS (.bin .shl .W64 (.reg .rax) (.lit 9)) (.bin .mul .W64 (.reg .rax) (.lit 2)))) ∧
    loadSym wDig.S0.mem 0 448 8 = adS (.reg .rsi) (.bin .shl .W64 (adS (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 9)) ∧
    loadSym wDig.S0.mem 0 480 8 = adS (.reg .rax) (.lit 1) ∧ writesWithin wDig.S0 [(0, 448, 456), (0, 480, 488)] = true := by heavy_decide

theorem lo0_regs : keepBut wLo0.S0 [.rax, .rcx, .rdx, .r8] = true ∧ wLo0.S0.reg .rax = some (.lit 0) ∧ wLo0.S0.reg .rcx = some (.reg .r15) ∧
    wLo0.S0.reg .rdx = some (.lit 0) ∧ wLo0.S0.reg .r8 = some (.lit 0) ∧ wLo0.S0.mem = [] ∧ vKn wLo0.S0 vA = true ∧ ∀ w < 24, vW wLo0.S0 vA w = .lit 0 := by heavy_decide

theorem bkt_regs : ∀ S ∈ [wBkt.S2, wBkt.S3], keepBut S [.rsi, .rdi] = true ∧ S.mem = [] ∧ vKn S vA = true ∧ vKn S vB = true ∧
    (∀ w < 24, vW S vA w = vS vA w) ∧ ∀ w < 24, vW S vB w = .lit 0 := by heavy_decide

theorem bkt_reg3 : wBkt.S3.reg .rsi = some (.bin .add .W32 (z16 (z16 (.load 1 2 2))) (z16 (z16 (.load 1 2 2)))) ∧
    wBkt.S3.reg .rdi = some (.bin .add .W32 (z16 (.load 1 0 2)) (z16 (.load 1 0 2))) := by heavy_decide

theorem add_regs : keepBut wAdd.S0 [.rdi, .r9] = true ∧ wAdd.S0.reg .rdi = some (adS (.lit 2) (.reg .rdi)) ∧ wAdd.S0.mem = [] ∧ vKn wAdd.S0 vA = true ∧ vKn wAdd.S0 vB = true ∧
    (∀ w < 24, vW wAdd.S0 vA w = vS vA w) ∧ ∀ w < 24, vW wAdd.S0 vB w = xS (vS vB w) (.load 2 (8 * w) 8) := by heavy_decide

theorem sum_regs : keepBut wSum.S0 [.rdx, .r8] = true ∧ wSum.S0.reg .rdx = some (adS (.reg .rdx) (.lit 1)) ∧ wSum.S0.reg .r8 = some (adS (.lit 192) (.reg .r8)) ∧
    writesWithin wSum.S0 [(1, 0, 192)] = true ∧ vKn wSum.S0 vA = true ∧
    (∀ w < 24, vW wSum.S0 vA w = xS (vS vB w) (vS vA w)) ∧ ∀ w < 24, loadSym wSum.S0.mem 1 (8 * w) 8 = xS (vS vB w) (.load 1 (8 * w) 8) := by heavy_decide

theorem hi_regs : (∀ S ∈ [wHi.S0, wHi.S1], writesWithin S [(1, 0, 192)] = true ∧ ∀ w < 24, loadSym S.mem 1 (8 * w) 8 = vS vA w) ∧
    keepBut wHi.S0 [.rax, .rcx] = true ∧ keepBut wHi.S1 [.rax, .rcx, .rdx, .r8] = true ∧ wHi.S1.reg .rax = some (adS (.reg .rax) (.lit 1)) ∧
    wHi.S1.reg .rcx = some (adS (.reg .r15) (.bin .shl .W64 (adS (.reg .rax) (.lit 1)) (.lit 5))) ∧ wHi.S1.reg .rdx = some (.lit 0) ∧ wHi.S1.reg .r8 = some (.lit 0) ∧
    vKn wHi.S1 vA = true ∧ ∀ w < 24, vW wHi.S1 vA w = .lit 0 := by heavy_decide

/-- The ranges of the frame that the folds write. -/
@[expose] def flFold : List (Nat × Nat) := [(32, 224), (320, 448), (512, 672), (704, 1024), (1088, 7584)]

theorem fold_regs : keepBut wFold.S0 [.rax, .rbx, .rdx, .rsi] = true ∧ keepBut wFold.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r13] = true ∧
    wFold.S0.reg .rax = some (.load 0 480 8) ∧ wFold.S0.reg .rbx = some (adS (.lit 3200) (.reg .rbx)) ∧ wFold.S0.reg .rdx = some (.load 0 272 8) ∧
    wFold.S0.reg .rsi = some (.load 0 280 8) ∧ wFold.S1.reg .rbx = some (.load 0 256 8) ∧ wFold.S1.reg .r13 = some (.load 0 8 8) ∧
    ∀ S ∈ [wFold.S0, wFold.S1], writesWithin S (flFold.map (fun p ↦ (0, p.1, p.2)) ++ [(1, 0, 1536)]) = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
