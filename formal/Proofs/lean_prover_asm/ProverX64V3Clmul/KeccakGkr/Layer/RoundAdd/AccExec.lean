module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.MulSplitExec
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RoundAdd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RoundAdd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `quad_sums`' accumulation loop, run by the symbolic executor (x86-64)

`b36` (`.LRoundAdd_36`, `.LBB240_36`) is one iteration of the loop that adds pair `m`'s products
into sum `m`'s accumulator: the pair's three left words `l` and three right words `r` (four
entries, one per word of a register) multiplied by Karatsuba's method into five 128-bit slots,
slot `t` the sum of `l_a · r_b` over `a + b = t`; each 128-bit lane of an accumulator register adds
its two entries' slots (`vpclmulqdq` `0x00` and `0x11`, added). RDX runs over the pairs by 192
bytes (`RSP + 2784` on), R13 over the accumulators by 160 (`RSP + 1376` on), R14 from `1280` down
by `160`.

The run starts from `accS`: region 0 the pair from `RDX - 160` (read-only), region 1 the
accumulator from `R13 - 160`, region 2 the stack word at `RSP + 4176` (R13's spill). `acc_sym`: the
accumulator's words are `accOut` up to `XorForm.check`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RoundAdd

@[expose] public section

/-- At `.LRoundAdd_36`: the pair, the accumulator (both 32-aligned), R13's spill. -/
def accS : SState :=
  initRo [0] [192, 160, 8] [] [] [alignFact 0 32, alignFact 1 32]
    [(.reg .rdx, 0, 160), (.reg .r13, 1, 160), (.reg .rsp, 2, -4176)]

end

set_option Elab.async false

sym_part acc := exec b36 accS

@[expose] public section

/-- Lane `e` of the pair's left word `a` and right word `b`. -/
def lS (a e : Nat) : Sym := .load 0 (32 * a + 8 * e) 8
def rS (b e : Nat) : Sym := .load 0 (96 + 32 * b + 8 * e) 8

/-- Slot `t` of entry `e`, its low (`clmul`) or high (`clmulhi`) word: `Σ_{a + b = t} l_a r_b`. -/
def slotS (op : BinOp) (t e : Nat) : Sym :=
  ((List.range 3).flatMap fun a ↦ (List.range 3).filterMap fun b ↦
    if a + b = t then some (Sym.bin op .W64 (lS a e) (rS b e)) else none).foldl
    (fun acc s ↦ .bin .xor .W64 acc s) (.lit 0)

/-- **Word `w` of slot `t` of the accumulator after the iteration**: before it, plus the slot of
the 128-bit lane's two entries, low words at even `w`, high at odd. -/
def accOut (t w : Nat) : Sym :=
  let op := if w % 2 = 0 then BinOp.clmul else .clmulhi
  .bin .xor .W64 (.load 1 (32 * t + 8 * w) 8)
    (.bin .xor .W64 (slotS op t (2 * (w / 2))) (slotS op t (2 * (w / 2) + 1)))

/-- The word the run stores at offset `o` of region `r`. -/
def accW (r o : Nat) : Sym := ((findWrite r o acc.out.mem).map Prod.fst).getD (.lit 0)

end

public section

theorem acc_out : acc.exit = .cond (SBool.cmp .eq .W64
      (.bin .add .W64 (.lit 18446744073709551456) (.reg .r14)) (.lit 0)).not ".LRoundAdd_36" ∧
    acc.out.reg .rdx = some (.bin .add .W64 (.lit 192) (.reg .rdx)) ∧
    acc.out.reg .r13 = some (.bin .add .W64 (.lit 160) (.reg .r13)) ∧
    acc.out.reg .r14 = some (.bin .add .W64 (.lit 18446744073709551456) (.reg .r14)) ∧
    (∀ r ∈ allRegs, r ≠ .rdx → r ≠ .r13 → r ≠ .r14 → acc.out.reg r = some (.reg r)) := by
  heavy_decide

/-- **The stores**: the accumulator's twenty words whole, and R13's spill. -/
theorem acc_writes_b : ((List.range 20).all fun s ↦ (List.range 8).all fun t ↦
      findWrite 1 (8 * s + t) acc.out.mem == some (accW 1 (8 * s), t)) = true ∧
    acc.out.mem.all (fun w ↦ (w.r == 1 && decide (w.off + w.n ≤ 160)) ||
      (w.r == 2 && decide (w.off + w.n ≤ 8))) = true := by
  heavy_decide

theorem acc_writes : (∀ s < 20, ∀ t < 8, findWrite 1 (8 * s + t) acc.out.mem = some (accW 1 (8 * s), t)) ∧
    ∀ w ∈ acc.out.mem, (w.r = 1 ∧ w.off + w.n ≤ 160) ∨ (w.r = 2 ∧ w.off + w.n ≤ 8) := by
  obtain ⟨h1, h2⟩ := acc_writes_b
  refine ⟨fun s hs t ht ↦ ?_, fun w hw ↦ ?_⟩
  · simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h1
    exact h1 s hs t ht
  · simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h2
    exact h2 w hw

/-- **The accumulator**: word `w` of slot `t` is `accOut t w`. -/
theorem acc_sym : ∀ t < 5, ∀ w < 4, XorForm.check (accW 1 (32 * t + 8 * w)) (accOut t w) = true := by
  heavy_decide

end

/-! ## The algebra -/

open Polynomial BinaryField ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Field (toPoly_clmul)

@[expose] public section

/-- Slot `t` of the product of three words `l` and three words `r`: `Σ_{a + b = t} l_a r_b`. -/
def slot (l r : ℕ → BitVec 64) (t : ℕ) : BitVec 128 :=
  ((List.range 3).flatMap fun a ↦ (List.range 3).filterMap fun b ↦
    if a + b = t then some (BitVec.clmul (l a) (r b)) else none).foldl (· ^^^ ·) 0#128

/-- An accumulator's polynomial: its five slots' 128-bit lanes added, slot `t` at `X^(64 t)`. -/
noncomputable def accPoly (acc : ℕ → ProverAsm.Model.KeccakGkr.Clmul.Ymm) : (ZMod 2)[X] :=
  ∑ t ∈ Finset.range 5, X ^ (64 * t) * toPoly (ProverAsm.Model.KeccakGkr.Clmul.Ymm.sum (acc t))

end

public section

/-- **The slots are the product**: `Σ_t X^(64 t)·slot t = l · r`. -/
theorem slots_poly (l r : ℕ → BitVec 64) :
    ∑ t ∈ Finset.range 5, X ^ (64 * t) * toPoly (slot l r t) = wordsPoly 3 l * wordsPoly 3 r := by
  simp only [slot, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.filterMap_cons, List.filterMap_nil, List.append_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, wordsPoly]
  norm_num
  simp only [toPoly_xor', toPoly_clmul]
  ring

variable [Kraken.Labels] {env : Env}

theorem eval_slotS (op : BinOp) (ho : op = .clmul ∨ op = .clmulhi) {t e : ℕ} (ht : t < 5)
    {l r : ℕ → BitVec 64} (hl : ∀ a < 3, (lS a e).eval env = l a)
    (hr : ∀ b < 3, (rS b e).eval env = r b) :
    (slotS op t e).eval env =
      (if op = .clmul then lo (slot l r t) else hi (slot l r t)) := by
  rcases ho with rfl | rfl <;> interval_cases t <;>
  · simp only [slotS, slot, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons,
      List.flatMap_nil, List.filterMap_cons, List.filterMap_nil, List.append_nil]
    norm_num
    simp only [Sym.eval, XorForm.apply_xor64, apply_clmul_lo, apply_clmul_hi, hl 0 (by omega),
      hl 1 (by omega), hl 2 (by omega), hr 0 (by omega), hr 1 (by omega), hr 2 (by omega)]
    try simp only [lo_xor, hi_xor]
    simp [lo, hi]


/-- **One iteration's accumulator**: word `w` of slot `t` gets the slot of its lane's two entries. -/
theorem eval_accOut {t w : ℕ} (ht : t < 5) {l r : ℕ → ℕ → BitVec 64}
    (hl : ∀ e < 4, ∀ a < 3, (lS a e).eval env = l e a)
    (hr : ∀ e < 4, ∀ b < 3, (rS b e).eval env = r e b) (hw : w < 4) :
    (accOut t w).eval env = env.load 1 (32 * t + 8 * w) 8 ^^^
      (if w % 2 = 0 then lo else hi)
        (slot (l (2 * (w / 2))) (r (2 * (w / 2))) t ^^^
          slot (l (2 * (w / 2) + 1)) (r (2 * (w / 2) + 1)) t) := by
  have h1 := fun op ho ↦ eval_slotS (env := env) op ho ht (e := 2 * (w / 2))
    (hl _ (by omega)) (hr _ (by omega))
  have h2 := fun op ho ↦ eval_slotS (env := env) op ho ht (e := 2 * (w / 2) + 1)
    (hl _ (by omega)) (hr _ (by omega))
  simp only [accOut, Sym.eval, XorForm.apply_xor64]
  congr 1
  split_ifs with hw2
  · rw [h1 _ (.inl rfl), h2 _ (.inl rfl), lo_xor]; rfl
  · rw [h1 _ (.inr rfl), h2 _ (.inr rfl), hi_xor]; rfl

omit [Kraken.Labels] in
/-- A register's two lanes added, as a polynomial. -/
theorem toPoly_ymmSum (a : Ymm) :
    toPoly (Ymm.sum a) = toPoly (a 0) + X ^ 64 * toPoly (a 1) + (toPoly (a 2) + X ^ 64 * toPoly (a 3)) := by
  rw [Ymm.sum, toPoly_xor', toPoly_append, toPoly_append]

omit [Kraken.Labels] in
/-- **An iteration adds its four entries' products to the accumulator's polynomial**: in slot `t`,
lane `0` (words `0`, `1`) gets entries `0` and `1`'s slot, lane `1` entries `2` and `3`'s. -/
theorem accPoly_step {acc acc' : ℕ → Ymm} {l r : ℕ → ℕ → BitVec 64}
    (h : ∀ t < 5, acc' t 0 = acc t 0 ^^^ lo (slot (l 0) (r 0) t ^^^ slot (l 1) (r 1) t) ∧
      acc' t 1 = acc t 1 ^^^ hi (slot (l 0) (r 0) t ^^^ slot (l 1) (r 1) t) ∧
      acc' t 2 = acc t 2 ^^^ lo (slot (l 2) (r 2) t ^^^ slot (l 3) (r 3) t) ∧
      acc' t 3 = acc t 3 ^^^ hi (slot (l 2) (r 2) t ^^^ slot (l 3) (r 3) t)) :
    accPoly acc' = accPoly acc + ∑ e ∈ Finset.range 4, wordsPoly 3 (l e) * wordsPoly 3 (r e) := by
  have hpoly : ∀ t ∈ Finset.range 5, X ^ (64 * t) * toPoly (Ymm.sum (acc' t)) =
      X ^ (64 * t) * toPoly (Ymm.sum (acc t)) +
        ∑ e ∈ Finset.range 4, X ^ (64 * t) * toPoly (slot (l e) (r e) t) := by
    intro t ht
    obtain ⟨h0, h1, h2, h3⟩ := h t (Finset.mem_range.mp ht)
    rw [toPoly_ymmSum, toPoly_ymmSum, h0, h1, h2, h3]
    simp only [toPoly_xor', Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [toPoly_lo_hi (slot (l 0) (r 0) t), toPoly_lo_hi (slot (l 1) (r 1) t),
      toPoly_lo_hi (slot (l 2) (r 2) t), toPoly_lo_hi (slot (l 3) (r 3) t)]
    simp only [lo_xor, hi_xor, toPoly_xor']
    ring
  rw [accPoly, accPoly, Finset.sum_congr rfl hpoly, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ slots_poly _ _

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
