module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RoundAdd
public import ProverAsm.Model.KeccakGkr.Power.Model
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RoundAdd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `quad_sums`' quad terms, run by the symbolic executor (x86-64)

`b35` follows the `mul_split` loop: from the products `b[i]` (row `i`'s `T1` entries times the
weight, at `RSP + 2592 + 96 i`), the rows' `T2` entries `y[i]` and the constants `c` on the stack,
it lays out the eight pairs of `power::quad_terms` (`PowerField.quadTerms`) as an array from
`RSP + 2624`, pair `m`'s three left words then its three right words, 192 bytes a pair, and sets up
the accumulation loop (`b36`): RDX `RSP + 2784`, R13 `RSP + 1376`, R14 `1280`.

The run starts from `quadS`, region 0 the frame's 4736 bytes from RSP (32-aligned). `quad_sym`: the
pairs' words are `leftS`, `rightS` (the model's terms) up to `XorForm.check`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RoundAdd

@[expose] public section

/-- The frame's bytes below the pushes: the locals from RSP. -/
abbrev frameLocals : Nat := 4736

/-- At `b35`: region 0 the frame from RSP. -/
def quadS : SState := init [frameLocals] [] [] [alignFact 0 32, alignFact 0 16] [(.reg .rsp, 0, 0)]

end

set_option Elab.async false

sym_part qd := exec b35 quadS

@[expose] public section

/-- The offset of word `k` of row `i`'s `T2` entries. -/
def yOff : Nat → Nat → Nat
  | 0, 0 => 224 | 0, 1 => 1120 | 0, _ => 1152
  | 1, 0 => 1184 | 1, 1 => 1056 | 1, _ => 1088
  | 2, 0 => 544 | 2, 1 => 576 | 2, _ => 2528
  | _, 0 => 608 | _, 1 => 160 | _, _ => 192

/-- The offset of word `k` of the constants. -/
def cOff : Nat → Nat
  | 0 => 2496
  | 1 => 512
  | _ => 2560

/-- Lane `j` of word `k` of the product `b[i]`, of `y[i]`, of `c`. -/
def bS (i k j : Nat) : Sym := .load 0 (2592 + 96 * i + 32 * k + 8 * j) 8
def yS (i k j : Nat) : Sym := .load 0 (yOff i k + 8 * j) 8
def cS (k j : Nat) : Sym := .load 0 (cOff k + 8 * j) 8

/-- A sum of two words. -/
def xorS (a b : Sym) : Sym := .bin .xor .W64 a b

/-- `quadTerms`' pair `m`, word `k`, lane `j`, of the products `b`, the entries `y` and `c`. -/
def termS (m k j : Nat) : Sym × Sym :=
  let b := fun i ↦ bS i k j
  let y := fun i ↦ yS i k j
  let b02 := xorS (b 0) (b 2)
  let b13 := xorS (b 1) (b 3)
  let y02 := xorS (y 0) (y 2)
  let y13 := xorS (y 1) (y 3)
  match m with
  | 0 => (xorS (b 0) (cS k j), y 0)
  | 1 => (xorS (b 0) (b 1), xorS (y 0) (y 1))
  | 2 => (xorS (b 2) (cS k j), y 2)
  | 3 => (xorS (b 2) (b 3), xorS (y 2) (y 3))
  | 4 => (xorS (b 1) (cS k j), y 1)
  | 5 => (b02, y02)
  | 6 => (b13, y13)
  | _ => (xorS b02 b13, xorS y02 y13)

/-- The offset of pair `m`'s word `k`, lane `j`, of its left (`s = 0`) or right (`s = 1`) side. -/
def pairOff (m s k j : Nat) : Nat := 2624 + 192 * m + 96 * s + 32 * k + 8 * j

/-- The word the run stores at offset `o`. -/
def qdW (o : Nat) : Sym := ((findWrite 0 o qd.out.mem).map Prod.fst).getD (.lit 0)

/-- The words of the pairs' array. -/
def inPairs (o : Nat) : Bool := 2624 ≤ o && o < 4160

end

public section

theorem qd_out : qd.exit = .fall ∧
    qd.out.reg .rdx = some (.bin .add .W64 (.reg .rsp) (.lit 2784)) ∧
    qd.out.reg .r13 = some (.bin .add .W64 (.reg .rsp) (.lit 1376)) ∧
    qd.out.reg .r14 = some (.lit 1280) ∧
    (∀ r ∈ allRegs, r ≠ .rdx → r ≠ .r13 → r ≠ .r14 → qd.out.reg r = some (.reg r)) := by
  heavy_decide

/-- **The stores**: each of the pairs' words whole, 8-byte words elsewhere in the frame. -/
theorem qd_writes_b : ((List.range 8).all fun m ↦ (List.range 2).all fun s ↦ (List.range 3).all fun k ↦
      (List.range 4).all fun j ↦ (List.range 8).all fun t ↦
        findWrite 0 (pairOff m s k j + t) qd.out.mem == some (qdW (pairOff m s k j), t)) = true ∧
    qd.out.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ frameLocals)) = true := by
  heavy_decide

theorem qd_writes : (∀ m < 8, ∀ s < 2, ∀ k < 3, ∀ j < 4, ∀ t < 8,
      findWrite 0 (pairOff m s k j + t) qd.out.mem = some (qdW (pairOff m s k j), t)) ∧
    ∀ w ∈ qd.out.mem, w.r = 0 ∧ w.off + w.n ≤ frameLocals := by
  obtain ⟨h1, h2⟩ := qd_writes_b
  refine ⟨fun m hm s hs k hk j hj t ht ↦ ?_, fun w hw ↦ ?_⟩
  · simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h1
    exact h1 m hm s hs k hk j hj t ht
  · simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    exact h2 w hw

/-- **The pairs**: word `k`, lane `j` of pair `m` are `quadTerms`'. -/
theorem quad_sym : ∀ m < 8, ∀ k < 3, ∀ j < 4,
    XorForm.check (qdW (pairOff m 0 k j)) (termS m k j).1 = true ∧
    XorForm.check (qdW (pairOff m 1 k j)) (termS m k j).2 = true := by
  heavy_decide

end

/-! ## The algebra -/

public section

open ProverAsm.Model.KeccakGkr.Power

variable [Kraken.Labels] {env : Env}

/-- **The pairs' words are `quadTerms`'**, on the words' numbers: lane `j` of the products `b`, the
entries `y` and the constants `c`. -/
theorem eval_termS {j : ℕ} {b y : Fin 4 → ℕ → ℕ} {c : ℕ → ℕ}
    (hb : ∀ i : Fin 4, ∀ k < 3, ((bS i k j).eval env).toNat = b i k)
    (hy : ∀ i : Fin 4, ∀ k < 3, ((yS i k j).eval env).toNat = y i k)
    (hc : ∀ k < 3, ((cS k j).eval env).toNat = c k) (m : Fin 8) {k : ℕ} (hk : k < 3) :
    ((termS m k j).1.eval env).toNat = (PowerField.quadTerms b y c m).1 k ∧
      ((termS m k j).2.eval env).toNat = (PowerField.quadTerms b y c m).2 k := by
  have hb' := fun i ↦ hb i k hk
  have hy' := fun i ↦ hy i k hk
  have hc' := hc k hk
  fin_cases m <;>
    simp only [termS, xorS, PowerField.quadTerms, add, Sym.eval, XorForm.apply_xor64,
      BitVec.toNat_xor, ← hb', ← hy', ← hc', Fin.isValue] <;>
    exact ⟨rfl, rfl⟩

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
