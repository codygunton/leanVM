module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.States
public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.Model
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Body
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Loop
public import ProverX64V3Clmul.Execute.WalkMem.Back
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public import ProverX64V3Clmul.Execute.WalkMem.E2.HintStep

/-!
# `walk::<Mem>`'s `WitnessStack` and `WitnessHeap` handlers (x86-64): the values' loop's states

After `Stream::pop` (the loop at `s1`, the machine at `m1`), both handlers put the entry's values
`vs` at the cells `b + k` (`putRun`), `Machine::put` inlined, with the same loop.

- `putRun_error_le`: a run of puts that failed fails longer.
- `Vals`: the popped values in memory; `AtHead`: the loop's head at value `j`.
- `ule_eval`, `headC_eval`, `nextC_eval`, `popErrC_eval`, `emptyC_eval`, `len24_eval`: the walks'
  tests and values.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putRun runHint)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt trunc_eval sNone slot_add')
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (Match.slotWord add_eval)

@[expose] public section

/-! ## The model -/

/-- **A run of puts that failed fails longer.** -/
theorem putRun_error_le (x : Mem GPow) (b : Nat) (vs : List E) {n n' : Nat} {f : Fault}
    (h : putRun x b (vs.take n) = .error f) (hle : n ≤ n') : putRun x b (vs.take n') = .error f := by
  induction hle with
  | refl => exact h
  | @step n' _ ih =>
    by_cases hn : n' < vs.length
    · rw [putRun_take_succ x b vs hn, ih]; rfl
    · rw [List.take_of_length_le (show vs.length ≤ n' + 1 by omega)]
      rwa [List.take_of_length_le (show vs.length ≤ n' by omega)] at ih

/-! ## The loop's states -/

/-- **The popped values**: `vs` at `ptr` in `d`, 24 bytes each, the plan's reads; the run not
wrapping. -/
structure Vals (c : Ctx) (d : DataMem) (ptr : BitVec 64) (vs : List E) : Prop where
  nw : NoWrap ptr (24 * vs.length)
  val : ∀ v (hv : v < vs.length), WordE d (ptr + BitVec.ofNat 64 (24 * v)) vs[v]
  reads : ∀ v < vs.length, ∀ q < 24,
    c.K.reads (ptr + BitVec.ofNat 64 (24 * v) + BitVec.ofNat 64 q)

/-- **At the loop's head** (`iH`), value `j < len` next, from the pop's return `m1` with the loop
at `s1`: the loop at `s2`, a `Step` from `s1`, the locals kept, `s2`'s `Mem` the first `j` values
put at `b` (`putRun`), the run and the rest of `s1`; RBX the values, R13 `24 j`, R14 `24 len`, R15
the cell `b + j`, RBP the `Mem`. -/
def AtHead [Host] (c : Ctx) (k iH : Nat) (s1 : LS) (L : Nat) (m1 : MachineData) (ptr : BitVec 64)
    (b : Nat) (vs : List E) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + iH) ∧ j < vs.length ∧ ∃ s2 : LS, On c s2 L st.data ∧
    Step c s1 s2 [] m1 st.data ∧ KeepsLocals c true m1 st.data ∧
    putRun s1.mem b (vs.take j) = .ok s2.mem ∧ s2.r = s1.r ∧ Same s1 s2 ∧
    reg st.data .rbx = ptr ∧ reg st.data .r13 = BitVec.ofNat 64 (24 * j) ∧
    reg st.data .r14 = BitVec.ofNat 64 (24 * vs.length) ∧
    reg st.data .r15 = BitVec.ofNat 64 (b + j) ∧ reg st.data .rbp = c.ma

/-! ## The tests -/

section
variable [Kraken.Labels] {env : Env}

/-- **An unsigned `≤`**, both sides below `2^64`: `x < y ∨ x = y`. -/
theorem ule_eval {x y : Sym} {a b : Nat} (hx : x.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 64)
    (hy : y.eval env = BitVec.ofNat 64 b) (hb : b < 2 ^ 64) :
    (SBool.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)).eval env = decide (a ≤ b) := by
  show (CmpOp.apply .ult .W64 (x.eval env) (y.eval env) ||
    CmpOp.apply .eq .W64 (x.eval env) (y.eval env)) = _
  rw [hx, hy]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]
  by_cases h : a = b
  · subst h; simp
  · have hne : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

/-- **The head's test**: `used ≤ b + j`, the cell in R15. -/
theorem headC_eval {used a : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : env.regs .r15 = BitVec.ofNat 64 a) (hcl : a < 2 ^ 32) :
    headC.eval env = decide (used ≤ a) :=
  ule_eval hu hul (trunc_eval (e := .reg .r15) hc hcl) (by omega)

/-- **The next value's test**: `len ≠ j + 1`, R14 `24 len`, R13 `24 j`. -/
theorem nextC_eval {n j : Nat} (h14 : env.regs .r14 = BitVec.ofNat 64 (24 * n))
    (h13 : env.regs .r13 = BitVec.ofNat 64 (24 * j)) (hn : 24 * n < 2 ^ 64)
    (hj : 24 * (j + 1) < 2 ^ 64) : nextC.eval env = !decide (n = j + 1) := by
  show (!CmpOp.apply .eq .W64 (env.regs .r14)
    (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (env.regs .r13))) = _
  have e : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * j)) =
      BitVec.ofNat 64 (24 * (j + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [h14, h13, e]
  simp only [CmpOp.apply, low_W64]
  congr 1
  by_cases he : n = j + 1
  · subst he; simp
  · rw [decide_eq_false he, beq_eq_false_iff_ne]
    intro e'
    have := congrArg BitVec.toNat e'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hj] at this
    omega

/-- **The pop's result tag** at slot `oo`: `u32::MAX`, so not the error. -/
theorem popErrC_eval {oo : Nat} (h : env.load 0 (oo + 8) 4 = BitVec.ofNat 64 (2 ^ 32 - 1)) :
    (popErrC oo).eval env = false := by
  show (!CmpOp.apply .eq .W32 (env.load 0 (oo + 8) 4) (BitVec.ofNat 64 18446744073709551615)) = _
  rw [h]
  simp only [CmpOp.apply, low, Width.bits]
  decide

/-- **The entry's length** at slot `oo + 16`: zero or not. -/
theorem emptyC_eval {oo n : Nat} (h : env.load 0 (oo + 24) 8 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) : (emptyC oo).eval env = decide (n = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 0 (oo + 24) 8)
    (env.load 0 (oo + 24) 8)) (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  by_cases h0 : n = 0
  · subst h0; decide
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
    exact h0 this

/-- `24 len`, as the code computes it: `(len << 3) + 2 (len << 3)`. -/
theorem len24_eval {e : Sym} {n : Nat} (h : e.eval env = BitVec.ofNat 64 n) (hn : 24 * n < 2 ^ 64) :
    (Sym.bin .add .W64 (.bin .shl .W64 e (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 e (.lit 3)) (.lit 2))).eval env =
      BitVec.ofNat 64 (24 * n) := by
  have hn8 : 8 * n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right n (by decide)) hn
  have hs3 : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  have hs : (Sym.bin .shl .W64 e (.lit 3)).eval env = BitVec.ofNat 64 (8 * n) := by
    show BinOp.apply .shl .W64 (e.eval env) (BitVec.ofNat 64 3) = _
    rw [h]
    simp only [BinOp.apply, low_W64, ext_W64, hs3]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits,
      Nat.reducePow]
    omega
  show BinOp.apply .add .W64 ((Sym.bin .shl .W64 e (.lit 3)).eval env)
    (BinOp.apply .mul .W64 ((Sym.bin .shl .W64 e (.lit 3)).eval env) (BitVec.ofNat 64 2)) = _
  rw [hs]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

end

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
