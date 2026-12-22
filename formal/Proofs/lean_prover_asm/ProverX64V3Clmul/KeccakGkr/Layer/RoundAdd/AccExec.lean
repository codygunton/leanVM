module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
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

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
