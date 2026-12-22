module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Split
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RoundAdd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RoundAdd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `quad_sums`' `mul_split` loop, run by the symbolic executor (x86-64)

`b34` (`.LRoundAdd_34`, `.LBB240_34`) is one iteration of the loop of `quad_sums` that multiplies
each of the four rows' `T1` entries by the weight (`b[i] = mul_split(t1[i], w)`, `power::x86`): R14
runs from `0` to `384` by `96`, row `R14 / 96`. Its words are those of four entries, one per word of
a vector register.

The run starts from `msS`, in which
- region 0 is the stack from `RSP + R14 + 2592`: the products' three words at `0`, `32`, `64` (the
  loop's output, `b`), the row's three words at `1728`, `1760`, `1792`;
- region 1 is the stack words of the split weights from `RSP + 256` (read-only), but for word `2`
  of split constant `2`, in YMM4;
- YMM7 holds Barrett's third word, YMM8, YMM9, YMM10 the modulus' three words, all four broadcast.

`ms_sym`: the stored words are `msOut` up to `XorForm.check`: one entry of `mul_split`, with the
products in the model's order.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RoundAdd

@[expose] public section

/-- `RSP + R14`, the loop's indexed base. -/
def idxS : Sym := mkAdd64 (.reg .rsp) (mkBin .mul .W64 (.reg .r14) (.lit 1))

/-- A vector register's eight lanes, its atoms. -/
def atomsL (r : RegMm) : List Sym := mkLanes 8 (Sym.vreg r)

/-- The registers the loop reads and keeps: split word `(2, 2)`, Barrett's and the modulus'. -/
def msRegs : List RegMm := [.mm4, .mm7, .mm8, .mm9, .mm10]

/-- At `.LRoundAdd_34`: region 0 the products and the row (from `RSP + R14 + 2592`), region 1 the
split weights (from `RSP + 256`, read-only); both 32-aligned. -/
def msS : SState :=
  msRegs.foldl (fun S r ↦ S.setVReg r (atomsL r))
    (initRo [1] [1824, 256] [] [] [alignFact 0 32, alignFact 1 32]
      [(idxS, 0, -2592), (.reg .rsp, 1, -256)])

end

set_option Elab.async false

sym_part ms := exec b34 msS

@[expose] public section

/-- The fallback write. -/
def noWrite : Write := ⟨0, 0, 0, .lit 0⟩

/-- Store `s` of the run, at offset `8 s` of region 0; the newest write is the list's head. -/
def msW (s : Nat) : Sym := (ms.out.mem.getD (11 - s) noWrite).v

/-- Lane `j` of word `k` of the row's entry. -/
def aS (k j : Nat) : Sym := .load 0 (1728 + 32 * k + 8 * j) 8

/-- The offset in region 1 of word `m` of split constant `k`. -/
def spOff : Nat → Nat → Nat
  | 0, 0 => 224 | 0, 1 => 192 | 0, _ => 160
  | 1, 0 => 64 | 1, 1 => 96 | 1, _ => 128
  | _, 0 => 32 | _, _ => 0

/-- Lane `j` of word `m` of split constant `k`: YMM4 for `(2, 2)`, the stack for the others. -/
def spS (k m j : Nat) : Sym := if k = 2 ∧ m = 2 then .vreg .mm4 j else .load 1 (spOff k m + 8 * j) 8

/-- Lane `j` of a broadcast register, as `vpclmulqdq` picks it (the even word of the 128-bit
lane). -/
def bcS (r : RegMm) (j : Nat) : Sym := .vreg r (2 * (j / 2))

/-- The register of the modulus' word `i`. -/
def mdReg : Nat → RegMm
  | 0 => .mm8
  | 1 => .mm9
  | _ => .mm10

/-- `add_split`'s sum at word offset `m` (`splitSum`), its low (`clmul`) or high (`clmulhi`)
word. -/
def sumS (op : BinOp) (m j : Nat) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin op .W64 (aS 0 j) (spS 0 m j)) (.bin op .W64 (aS 1 j) (spS 1 m j)))
    (.bin op .W64 (aS 2 j) (spS 2 m j))

/-- Word `k` of the carried sums (`carry 3 (splitSum a sp)`). -/
def pS (k j : Nat) : Sym :=
  .bin .xor .W64 (if k < 3 then sumS .clmul k j else .lit 0)
    (if 0 < k ∧ k ≤ 3 then sumS .clmulhi (k - 1) j else .lit 0)

/-- `reduce4`'s quotient word (`quotLane`). -/
def qS (j : Nat) : Sym := .bin .xor .W64 (pS 3 j) (.bin .clmulhi .W64 (pS 3 j) (bcS .mm7 j))

/-- **Word `k` of an entry of `mul_split`** (`mulSplitLane`), lane `j`. -/
def msOut (k j : Nat) : Sym :=
  .bin .xor .W64
    (.bin .xor .W64 (if k < 3 then .bin .clmul .W64 (qS j) (bcS (mdReg k) j) else .lit 0)
      (if 0 < k then .bin .clmulhi .W64 (qS j) (bcS (mdReg (k - 1)) j) else .lit 0))
    (pS k j)

end

public section

theorem ms_out : ms.exit = .cond (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 96) (.reg .r14)) (.lit 384)).not
      ".LRoundAdd_34" ∧
    ms.out.reg .r14 = some (.bin .add .W64 (.lit 96) (.reg .r14)) ∧
    (∀ r ∈ allRegs, r ≠ .r14 → ms.out.reg r = some (.reg r)) ∧
    ∀ r ∈ msRegs, ms.out.vreg r = some (atomsL r) := by
  heavy_decide

/-- **The stores**: twelve words, store `s` at offset `8 s` of region 0. -/
theorem ms_writes : ms.out.mem.map (fun w ↦ (w.r, w.off, w.n)) =
    (List.range 12).reverse.map fun s ↦ (0, 8 * s, 8) := by
  heavy_decide

/-- **The stored values**: word `k`, lane `j` of the products is `msOut k j`. -/
theorem ms_sym : ∀ k < 3, ∀ j < 4, XorForm.check (msW (4 * k + j)) (msOut k j) = true := by
  heavy_decide

end

/-! ## The algebra -/

public section

open ProverAsm.Model.KeccakGkr.Clmul (lo hi lo_xor hi_xor carry carry_eq)

theorem apply_clmul_lo (x y : BitVec 64) : BinOp.apply .clmul .W64 x y = lo (BitVec.clmul x y) := by
  simp [BinOp.apply, lo, ext, Width.bits]

theorem apply_clmul_hi (x y : BitVec 64) :
    BinOp.apply .clmulhi .W64 x y = hi (BitVec.clmul x y) := by
  simp [BinOp.apply, hi, ext, Width.bits]

variable [Kraken.Labels] (env : Env)

/-- The values a lane of the run reads: the row's words `a`, the split constants' `sp`, Barrett's
third word `b2` and the modulus' words `md`. -/
structure MsAtoms (j : Nat) (b2 : BitVec 64) (md a : ℕ → BitVec 64) (sp : ℕ → ℕ → BitVec 64) :
    Prop where
  a : ∀ k < 3, (aS k j).eval env = a k
  sp : ∀ k < 3, ∀ m < 3, (spS k m j).eval env = sp k m
  b2 : (bcS .mm7 j).eval env = b2
  md : ∀ i < 3, (bcS (mdReg i) j).eval env = md i

variable {env} {j : Nat} {b2 : BitVec 64} {md a : ℕ → BitVec 64} {sp : ℕ → ℕ → BitVec 64}

theorem eval_sumS_lo (h : MsAtoms env j b2 md a sp) {m : Nat} (hm : m < 3) :
    (sumS .clmul m j).eval env = lo (splitSum a sp m) := by
  simp only [sumS, Sym.eval, XorForm.apply_xor64, apply_clmul_lo, splitSum,
    h.a 0 (by omega), h.a 1 (by omega), h.a 2 (by omega), h.sp 0 (by omega) m hm,
    h.sp 1 (by omega) m hm, h.sp 2 (by omega) m hm]
  rw [lo_xor, lo_xor]

theorem eval_sumS_hi (h : MsAtoms env j b2 md a sp) {m : Nat} (hm : m < 3) :
    (sumS .clmulhi m j).eval env = hi (splitSum a sp m) := by
  simp only [sumS, Sym.eval, XorForm.apply_xor64, apply_clmul_hi, splitSum,
    h.a 0 (by omega), h.a 1 (by omega), h.a 2 (by omega), h.sp 0 (by omega) m hm,
    h.sp 1 (by omega) m hm, h.sp 2 (by omega) m hm]
  rw [hi_xor, hi_xor]

theorem eval_pS (h : MsAtoms env j b2 md a sp) {k : Nat} (hk : k ≤ 3) :
    (pS k j).eval env = carry 3 (splitSum a sp) k := by
  rw [carry_eq, pS, Sym.eval, XorForm.apply_xor64]
  congr 1
  · split_ifs with h1
    · exact eval_sumS_lo h h1
    · rfl
  · split_ifs with h1
    · exact eval_sumS_hi h (by omega)
    · rfl

/-- **Word `k` of the run's entry is `mulSplitLane`'s.** -/
theorem eval_msOut (h : MsAtoms env j b2 md a sp) {k : Nat} (hk : k < 3) :
    (msOut k j).eval env = mulSplitLane b2 md a sp k := by
  have hq : (qS j).eval env = quotLane b2 (carry 3 (splitSum a sp) 3) := by
    simp only [qS, Sym.eval, XorForm.apply_xor64, apply_clmul_hi, eval_pS h (le_refl 3), h.b2,
      quotLane]
  rw [mulSplitLane, reduceLane, carry_eq, msOut, Sym.eval, XorForm.apply_xor64, eval_pS h (by omega)]
  congr 1
  simp only [Sym.eval, XorForm.apply_xor64, hk, ↓reduceIte, apply_clmul_lo, hq, h.md k hk]
  split_ifs with h1 h2 h2
  · simp only [Sym.eval, apply_clmul_hi, hq, h.md (k - 1) (by omega)]
  · omega
  · omega
  · rfl

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
