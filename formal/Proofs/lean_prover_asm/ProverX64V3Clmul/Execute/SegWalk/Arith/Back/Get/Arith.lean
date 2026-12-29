module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith
public import Spec.Field

/-!
# `MUL`'s `get(k)` and `get(c)` (x86-64): the code's arithmetic

The values the walks' conditions and registers take, as numbers: `u32` and `u64` comparisons,
a cell's page and its offset in the page, the own tests, the state byte's tests, the zero test of
a word's lanes (`E_zero_iff`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt)
open LeanVM.Parameters
open ProverAsm.Model.Execute (CellState)

public section

/-! ## Bits -/

theorem low8_replaceLow (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y).getLsbD i)) = _
  rw [BitVec.getLsbD_append]
  simp [hi8, show i < 64 by omega]

theorem low32_ofNat (a : Nat) : low .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A `u32` comparison of two numbers. -/
theorem ult32 {x y : BitVec 64} {a b : Nat} (hx : low .W32 x = BitVec.ofNat 32 a)
    (hy : low .W32 y = BitVec.ofNat 32 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .ult .W32 x y = decide (a < b) := by
  simp only [CmpOp.apply, hx, hy, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

theorem eq32 {x y : BitVec 64} {a b : Nat} (hx : low .W32 x = BitVec.ofNat 32 a)
    (hy : low .W32 y = BitVec.ofNat 32 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 x y = decide (a = b) := by
  simp only [CmpOp.apply, hx, hy]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega)
    simp [h, this]

/-- A `u64` comparison of two numbers. -/
theorem ult64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, toNat_ofNat_lt ha,
    toNat_ofNat_lt hb]

theorem eq64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this)
    simp [h, this]

/-- A `u32`, truncated, is itself. -/
theorem trunc32 {a : Nat} (ha : a < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **A cell's page**, `c >> 16` at 32 bits. -/
theorem shr16 {a : Nat} (ha : a < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 16) =
      BitVec.ofNat 64 (a / pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, shiftCount, shiftMask, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, pageCells]
  norm_num
  omega

/-- **A cell's offset in its page**, `32 (c % 2^16)`, from its low 16 bits. -/
theorem off32 (a : Nat) :
    BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 a)) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (cellBytes * (a % pageCells)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, ext, low, Width.bits, shiftCount, shiftMask,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, cellBytes, pageCells]
  norm_num
  omega

/-! ## Loads -/

variable [Kraken.Labels] {env : Env}

/-- **A load of a word in memory.** -/
theorem load_of {r off n v : Nat} {b : BitVec 64} (hb : env.base r = b)
    (hw : ProverAsm.Runtime.WordAt env.mem0 (b + BitVec.ofNat 64 off) n v) :
    (Sym.load r off n).eval env = BitVec.ofNat 64 v := by
  show env.load r off n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, hw.2]

/-! ## The tests -/

variable {a b e x y : Sym} {lo hi c : Nat}

/-- **`c` below a range** that starts at `lo`. -/
theorem below_eval (ha : a.eval env = BitVec.ofNat 64 lo) (he : e.eval env = BitVec.ofNat 64 c)
    (hlo : lo < 2 ^ 32) (hc : c < 2 ^ 32) :
    (SBool.and (.not (.cmp .ult .W32 a e)) (.not (.cmp .eq .W32 a e))).eval env =
      decide (c < lo) := by
  simp only [SBool.eval]
  rw [ult32 (by rw [ha]; exact low32_ofNat lo) (by rw [he]; exact low32_ofNat c) hlo hc,
    eq32 (by rw [ha]; exact low32_ofNat lo) (by rw [he]; exact low32_ofNat c) hlo hc]
  by_cases h1 : lo < c <;> by_cases h2 : lo = c <;> simp [h1, h2] <;> omega

/-- **`c` past a range** that ends at `hi`. -/
theorem past_eval (hb : b.eval env = BitVec.ofNat 64 hi) (he : e.eval env = BitVec.ofNat 64 c)
    (hhi : hi < 2 ^ 32) (hc : c < 2 ^ 32) :
    (SBool.not (.cmp .ult .W32 e b)).eval env = decide (hi ≤ c) := by
  simp only [SBool.eval]
  rw [ult32 (by rw [he]; exact low32_ofNat c) (by rw [hb]; exact low32_ofNat hi) hc hhi]
  by_cases h : c < hi
  · simp [h]
  · simp [h]; omega

/-- **The page test**, `c >> 16 < n` (`cmpq 80(sa), page; jae`). -/
theorem page_eval {n : Nat} (he : e.eval env = BitVec.ofNat 64 c)
    (ha : a.eval env = BitVec.ofNat 64 n) (hc : c < 2 ^ 32) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 e) (.lit 16)) a).eval env =
      decide (c / pageCells < n) := by
  simp only [SBool.eval, Sym.eval, he, ha, trunc32 hc]
  rw [shr16 hc, ult64 (by unfold pageCells; omega) hn]

omit [Kraken.Labels] in
theorem low8_merge (x y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y :=
  low8_replaceLow x (low .W8 y)

omit [Kraken.Labels] in
theorem low8_or (x y : BitVec 64) :
    low .W8 (BinOp.apply .or .W8 x y) = low .W8 x ||| low .W8 y := low_ext _ _

omit [Kraken.Labels] in
theorem own_cond (lo hi c : Nat) :
    (decide (lo ≤ c) && decide (c < hi)) = (!decide (c < lo) && !decide (hi ≤ c)) := by
  by_cases h1 : lo ≤ c <;> by_cases h2 : c < hi <;> simp [h1, h2]
  omega

/-- **The own byte of the second range**: `1` if `c` is outside `[lo, hi)`, else `0`. -/
theorem own2B_low (ha : a.eval env = BitVec.ofNat 64 lo) (hb : b.eval env = BitVec.ofNat 64 hi)
    (he : e.eval env = BitVec.ofNat 64 c) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32)
    (hc : c < 2 ^ 32) :
    low .W8 ((own2B x y e a b).eval env) =
      if decide (lo ≤ c) && decide (c < hi) then 0#8 else 1#8 := by
  have h1 := past_eval (env := env) (e := e) hb he hhi hc
  have h2 := below_eval (env := env) (e := e) ha he hlo hc
  simp only [Sym.eval, h1, h2, low8_merge, low8_or, own_cond]
  generalize decide (hi ≤ c) = P
  generalize decide (c < lo) = Q
  cases P <;> cases Q <;> decide

/-- **The own test of the second range**: the byte not `1`. -/
theorem own2_eval (ha : a.eval env = BitVec.ofNat 64 lo) (hb : b.eval env = BitVec.ofNat 64 hi)
    (he : e.eval env = BitVec.ofNat 64 c) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32)
    (hc : c < 2 ^ 32) :
    (SBool.not (.cmp .eq .W8 (own2B x y e a b) (.lit 1))).eval env =
      (decide (lo ≤ c) && decide (c < hi)) := by
  have h := own2B_low (x := x) (y := y) ha hb he hlo hhi hc
  simp only [SBool.eval, CmpOp.apply]
  rw [h]
  simp only [Sym.eval]
  generalize (decide (lo ≤ c) && decide (c < hi)) = P
  cases P <;> decide

/-- A flag byte's test (`testb %r, %r`). -/
theorem flag_eval {r : Reg64} {f : Bool}
    (hr : low .W8 (env.regs r) = if f then 1#8 else 0#8) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg r) (.reg r)) (.lit 0)).eval env = !f := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_ext, hr]
  cases f <;> decide

/-- **The state byte's tests**: `0` (unwritten), `1` (linked). -/
theorem st0_eval {st : CellState} (hx : x.eval env = BitVec.ofNat 64 (stateCode st)) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.un (.zext .W8) .W32 x) (.un (.zext .W8) .W32 x))
      (.lit 0)).eval env = decide (st = .unwritten) := by
  simp only [SBool.eval, Sym.eval, hx]
  cases st <;> decide

theorem st1_eval {st : CellState} (hx : x.eval env = BitVec.ofNat 64 (stateCode st)) :
    (SBool.not (.cmp .eq .W32 (.un (.zext .W8) .W32 x) (.lit 1))).eval env =
      !decide (st = .linked) := by
  simp only [SBool.eval, Sym.eval, hx]
  cases st <;> decide

theorem st1b_eval {st : CellState} (hx : x.eval env = BitVec.ofNat 64 (stateCode st)) :
    (SBool.cmp .eq .W8 x (.lit 1)).eval env = decide (st = .linked) := by
  simp only [SBool.eval, Sym.eval, hx]
  cases st <;> decide

/-! ## A word's lanes -/

omit [Kraken.Labels] in
/-- **A word is zero** exactly when its three lanes are. -/
theorem E_zero_iff (v : E) :
    v = 0 ↔ v.c0.lane.toBitVec = 0#64 ∧ v.c1.lane.toBitVec = 0#64 ∧ v.c2.lane.toBitVec = 0#64 := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := v
  show (E.ofLimbs ⟨a⟩ ⟨b⟩ ⟨c⟩ = E.ofLimbs ⟨0⟩ ⟨0⟩ ⟨0⟩) ↔ _
  simp only [E.ofLimbs.injEq, K.ofLane.injEq]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨UInt64.toBitVec_inj.1 h1, UInt64.toBitVec_inj.1 h2, UInt64.toBitVec_inj.1 h3⟩

omit [Kraken.Labels] in
theorem or3_eq_zero (p q r : BitVec 64) : (p ||| q) ||| r = 0#64 ↔ p = 0#64 ∧ q = 0#64 ∧ r = 0#64 := by
  constructor
  · intro h
    have hb : ∀ i, ((p ||| q) ||| r).getLsbD i = false := fun i ↦ by rw [h]; simp
    refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
      have := hb i <;> simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at this <;>
      simp [this]
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- **The zero test of a word's lanes** (`orq`, `orq`, `jne`): lane `1`, lane `0`, lane `2`. -/
theorem zero_eval {v : E} (hy : y.eval env = v.c1.lane.toBitVec)
    (hx : x.eval env = v.c0.lane.toBitVec) (he : e.eval env = v.c2.lane.toBitVec) :
    (SBool.cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 y x) e) (.lit 0)).eval env =
      decide (v = 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, hx, hy, he]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
  refine Bool.eq_iff_iff.2 ?_
  rw [beq_iff_eq, decide_eq_true_iff, or3_eq_zero, E_zero_iff]
  exact ⟨fun ⟨h1, h0, h2⟩ ↦ ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨h1, h0, h2⟩⟩

/-- **A length against a capacity** (`cmpq`), both below `2^64`. -/
theorem cap_eval {len cap : Nat} (hl : a.eval env = BitVec.ofNat 64 len)
    (hc : b.eval env = BitVec.ofNat 64 cap) (hlen : len < 2 ^ 64) (hcap : cap < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval env = decide (len = cap) := by
  simp only [SBool.eval, hl, hc]
  exact eq64 hlen hcap

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
