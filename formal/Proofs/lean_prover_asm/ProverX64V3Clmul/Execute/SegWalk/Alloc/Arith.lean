module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Join
public import ProverX64V3Clmul.Execute.SegWalk.CovKit
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Arith
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Eval

/-!
# `walk::<Segment>`'s allocation path (x86-64): the numbers it tests and the model's steps

- the code's values from `chk2` on, `next_free` (ghost 37) and the size (ghost 36) below `2^32`:
  `nfS_eval`, `nf'S_eval64`, the tests (`regionS_eval`, `nfLtS_eval`, `covS_eval`,
  `growS_eval`), `ensure`'s `used` (`usedS_eval`), `g_grow`'s flag (`flagS_byte`), the stride's and
  the first power's addresses (`strideS_eval`, `firstS_eval`);
- the model: `noteS`, the machine after `g_grow`, `g_note` and `ensure`; `allocTail_eq`;
  `g_grow` where the table covers the region's end and where it does not.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (toNat_ofNat_lt ult_ofNat)
open LeanVM.Parameters (ofK)

@[expose] public section

/-- **The machine after `g_grow(nf')`, `g_note(nf)` and `ensure(nf' - 1)`** where `nf < nf'`. -/
def noteS (s : SegMem GPow) (nf nf' : Nat) : SegMem GPow :=
  if nf < nf' then ((s.gGrow nf').gNote nf).ensure (nf' - 1) else (s.gGrow nf').gNote nf

end

public section

/-! ## The model -/

theorem allocTail_eq (s : SegMem GPow) (nf nf' cell : Nat) :
    allocTail s nf nf' cell =
      ((noteS s nf nf').gPow nf).2.put cell (ofK ((noteS s nf nf').gPow nf).1) := by
  unfold allocTail noteS
  split <;> rfl

theorem gGrow_mem (s : SegMem GPow) (k : Nat) : (s.gGrow k).mem = s.mem := by
  unfold SegMem.gGrow; split <;> rfl

theorem gNote_mem (s : SegMem GPow) (k : Nat) : (s.gNote k).mem = s.mem := by
  unfold SegMem.gNote; split <;> rfl

theorem gGrow_covered {s : SegMem GPow} {k : Nat} (h : s.mem.g.covers k = true) :
    s.gGrow k = s := by
  simp only [SegMem.gGrow, show ProverAsm.Model.Segments.SharedGPowTable.covers s.mem.g k = true
    from h, ↓reduceIte]

theorem gGrow_uncovered {s : SegMem GPow} {k : Nat} (h : s.mem.g.covers k = false) :
    s.gGrow k = s.abandon := by
  simp only [SegMem.gGrow, show ProverAsm.Model.Segments.SharedGPowTable.covers s.mem.g k = false
    from h, Bool.false_eq_true, ↓reduceIte]

/-- `g_grow` changes only the flag. -/
theorem gGrow_body (s : SegMem GPow) (k : Nat) :
    SameBody s.seg (s.gGrow k).seg ∧ (s.gGrow k).seg.used = s.seg.used ∧
      (s.gGrow k).seg.counts = s.seg.counts ∧ (s.gGrow k).seg.nbump = s.seg.nbump := by
  unfold SegMem.gGrow
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem noteS_mem (s : SegMem GPow) (nf nf' : Nat) : (noteS s nf nf').mem = s.mem := by
  unfold noteS
  split
  · show ((s.gGrow nf').gNote nf).mem = _
    rw [gNote_mem, gGrow_mem]
  · rw [gNote_mem, gGrow_mem]

theorem noteS_own (s : SegMem GPow) (nf nf' : Nat) : (noteS s nf nf').seg.own = s.seg.own := by
  unfold noteS SegMem.gGrow SegMem.gNote SegMem.ensure SegMem.abandon
  split_ifs <;> rfl

theorem gPow_uncovered {s : SegMem GPow} {k : Nat} (h : s.mem.g.covers k = false) :
    s.gPow k = (1, s.abandon) := by
  simp only [SegMem.gPow, show ProverAsm.Model.Segments.SharedGPowTable.covers s.mem.g k = false
    from h, Bool.false_eq_true, ↓reduceIte]

theorem gPow_covered {s : SegMem GPow} {k : Nat} (h : s.mem.g.covers k = true) :
    s.gPow k = (s.mem.g.pow k, s) := by
  simp only [SegMem.gPow, show ProverAsm.Model.Segments.SharedGPowTable.covers s.mem.g k = true
    from h, ↓reduceIte]
  rfl

/-- The table covers `k` exactly when the code's test of `k / 64` against the strides passes. -/
theorem covers_eq (t : GPow) (k : Nat) : t.covers k = decide (k / 64 < t.strides.size) := by
  by_cases h : k / 64 < t.strides.size
  · rw [(FrameAddress.covers_iff t k).2 h, decide_eq_true h]
  · rw [decide_eq_false h]
    cases hc : t.covers k
    · rfl
    · exact absurd ((FrameAddress.covers_iff t k).1 hc) h

/-- `g_grow`'s flag: given up, or the table not covering `k` (the code's test). -/
theorem gGrow_abandoned (s : SegMem GPow) (k : Nat) :
    (s.gGrow k).seg.abandoned = (s.seg.abandoned || !decide (k / 64 < s.mem.g.strides.size)) := by
  cases h : s.mem.g.covers k
  · rw [gGrow_uncovered h, ← covers_eq, h]
    simp [SegMem.abandon]
  · rw [gGrow_covered h, ← covers_eq, h]
    simp

/-- **`noteS` where the table does not cover `nf`**: the flag set, then `ensure`. -/
theorem noteS_uncov {s : SegMem GPow} {nf nf' : Nat} (h : s.mem.g.covers nf = false)
    (hle : nf ≤ nf') :
    noteS s nf nf' = if nf < nf' then s.abandon.ensure (nf' - 1) else s.abandon := by
  have h' : s.mem.g.covers nf' = false := by
    rw [covers_eq] at h ⊢
    have : ¬ nf / 64 < s.mem.g.strides.size := by simpa using h
    simpa using fun h2 ↦ this (Nat.lt_of_le_of_lt (Nat.div_le_div_right hle) h2)
  have ha : (s.abandon.gNote nf) = s.abandon := FrameAddress.gNote_uncovered h
  unfold noteS
  rw [gGrow_uncovered h', ha]

/-- **`noteS` where the table covers `nf`**: `g_grow`, the cache's insert, then `ensure`. -/
theorem noteS_cov (s : SegMem GPow) (nf nf' : Nat) :
    noteS s nf nf' = if nf < nf' then ((s.gGrow nf').gNote nf).ensure (nf' - 1)
      else (s.gGrow nf').gNote nf := rfl

/-! ## The code's values -/

variable [Kraken.Labels] {env : Env} {nf size ns u : Nat}

theorem nfS_eval (h37 : env.vars 37 = BitVec.ofNat 64 nf) (hnf : nf < 2 ^ 32) :
    nfS.eval env = BitVec.ofNat 64 nf := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 nf) 0 4 = BitVec.ofNat 64 nf := by
    unfold Sym.bytesOf
    rw [toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show nf < 2 ^ (8 * 4) by omega)]
  simp only [nfS, Sym.eval, UnOp.apply, h37, hb]

theorem size_eval (h36 : ((env.vars 36).setWidth 32).toNat = size) :
    (Sym.un .trunc .W32 (.var 36)).eval env = BitVec.ofNat 64 size := by
  have hs : size < 2 ^ 32 := by rw [← h36]; exact BitVec.isLt _
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (env.vars 36)).toNat = _
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  rw [toNat_ofNat_lt (by omega), ← h36, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

theorem nf'S_eval64 (h37 : env.vars 37 = BitVec.ofNat 64 nf)
    (h36 : ((env.vars 36).setWidth 32).toNat = size) (hnf : nf < 2 ^ 32) :
    nf'S.eval env = BitVec.ofNat 64 (nf + size) := by
  show BinOp.apply .add .W64 (nfS.eval env) ((Sym.un .trunc .W32 (.var 36)).eval env) = _
  rw [nfS_eval h37 hnf, size_eval h36]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [← BitVec.ofNat_add]

theorem regionS_eval (h37 : env.vars 37 = BitVec.ofNat 64 nf)
    (h36 : ((env.vars 36).setWidth 32).toNat = size) (hnf : nf < 2 ^ 32) :
    regionS.eval env = decide (nf + size < 268435457) := by
  have hs : size < 2 ^ 32 := by rw [← h36]; exact BitVec.isLt _
  show CmpOp.apply .ult .W64 (nf'S.eval env) (BitVec.ofNat 64 268435457) = _
  rw [nf'S_eval64 h37 h36 hnf, ult_ofNat (by omega) (by decide)]

theorem nfLtS_eval (h37 : env.vars 37 = BitVec.ofNat 64 nf)
    (h36 : ((env.vars 36).setWidth 32).toNat = size) (hnf : nf < 2 ^ 32)
    (hlt : nf + size < 2 ^ 32) : nfLtS.eval env = decide (nf < nf + size) := by
  show CmpOp.apply .ult .W32 (nfS.eval env) (nf'S.eval env) = _
  rw [nfS_eval h37 hnf, nf'S_eval64 h37 h36 hnf, Arith.Put.ult32 hnf hlt]

omit [Kraken.Labels] in
/-- `x >> 6` of a number, at width `w`, the number below `2^w.bits`. -/
theorem shr6 {w : Width} {x : Nat} (hx : x < 2 ^ w.bits) (hw : w.bits ≤ 64) :
    BinOp.apply .shr w (BitVec.ofNat 64 x) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (x / 64) := by
  have h6 : shiftCount w (BitVec.ofNat 64 6) = 6 := by cases w <;> rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, h6, low, ext, BitVec.toNat_setWidth]
  have hu : ∀ {n : Nat} (y : BitVec n), (y.ushiftRight 6).toNat = y.toNat / 64 := fun y ↦ by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h64 : 2 ^ w.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw
  rw [hu, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hx,
    toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))

theorem hiS_eval (h37 : env.vars 37 = BitVec.ofNat 64 nf) (hnf : nf < 2 ^ 32) :
    hiS.eval env = BitVec.ofNat 64 (nf / 64) := by
  show BinOp.apply .shr .W32 (nfS.eval env) (BitVec.ofNat 64 6) = _
  rw [nfS_eval h37 hnf]
  exact shr6 (w := .W32) hnf (by decide)

theorem loS_eval (h37 : env.vars 37 = BitVec.ofNat 64 nf) (hnf : nf < 2 ^ 32) :
    loS.eval env = BitVec.ofNat 64 (nf % 64) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .and .W32 (nfS.eval env) (BitVec.ofNat 64 63)).toNat = _
  rw [nfS_eval h37 hnf]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), Nat.mod_eq_of_lt hnf,
    show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem covS_eval (h37 : env.vars 37 = BitVec.ofNat 64 nf) (hnf : nf < 2 ^ 32)
    (h34 : env.vars 34 = BitVec.ofNat 64 ns) (hns : ns < 2 ^ 64) :
    covS.eval env = decide (nf / 64 < ns) := by
  show CmpOp.apply .ult .W64 (hiS.eval env) (env.vars 34) = _
  rw [hiS_eval h37 hnf, h34, ult_ofNat (by omega) hns]

theorem growS_eval (h37 : env.vars 37 = BitVec.ofNat 64 nf)
    (h36 : ((env.vars 36).setWidth 32).toNat = size) (hnf : nf < 2 ^ 32)
    (h34 : env.vars 34 = BitVec.ofNat 64 ns) (hns : ns < 2 ^ 64) :
    growS.eval env = decide ((nf + size) / 64 < ns) := by
  have hs : size < 2 ^ 32 := by rw [← h36]; exact BitVec.isLt _
  show CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (nf'S.eval env) (BitVec.ofNat 64 6))
    (env.vars 34) = _
  rw [nf'S_eval64 h37 h36 hnf, shr6 (w := .W64) (by show nf + size < 2 ^ 64; omega) le_rfl, h34,
    ult_ofNat (by omega) hns]

/-- **`ensure`'s new `used`**: `max used next_free'`. -/
theorem usedS_eval (h37 : env.vars 37 = BitVec.ofNat 64 nf)
    (h36 : ((env.vars 36).setWidth 32).toNat = size) (hnf : nf < 2 ^ 32)
    (hL : (Sym.load 1 248 8).eval env = BitVec.ofNat 64 u) (hu : u < 2 ^ 64) :
    usedS.eval env = BitVec.ofNat 64 (max u (nf + size)) := by
  have hs : size < 2 ^ 32 := by rw [← h36]; exact BitVec.isLt _
  have hc : nf + size < 2 ^ 64 := by omega
  show (if ((CmpOp.apply .ult .W64 (nf'S.eval env) ((Sym.load 1 248 8).eval env)) = false &&
      (CmpOp.apply .eq .W64 (nf'S.eval env) ((Sym.load 1 248 8).eval env)) = false) then
      nf'S.eval env else (Sym.load 1 248 8).eval env) = _
  rw [nf'S_eval64 h37 h36 hnf, hL, ult_ofNat hc hu, Arith.Put.eq64 hc hu]
  by_cases h1 : nf + size < u
  · simp [h1, Nat.max_eq_left (Nat.le_of_lt h1)]
  · by_cases h2 : nf + size = u
    · simp [h2]
    · simp [h1, h2, Nat.max_eq_right (by omega : u ≤ nf + size)]

/-- **`g_grow`'s flag**: the old flag `a` or'd with the cover test's failure. -/
theorem flagS_byte {a : Bool} (hL : (Sym.load 1 264 1).eval env = BitVec.ofNat 64 (if a then 1 else 0))
    {b : Bool} (hG : growS.eval env = b) :
    (flagS.eval env).toNat % 256 ^ 1 = if (a || !b) then 1 else 0 := by
  have hor : ∀ x y : BitVec 64, BinOp.apply .or .W8 x y = ext .W8 (low .W8 x ||| low .W8 y) :=
    fun _ _ ↦ rfl
  show (BinOp.apply .or .W8 ((Sym.load 1 264 1).eval env)
    (BinOp.apply .merge .W8 _ (if (!growS.eval env) = true then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0))).toNat % 256 ^ 1 = _
  rw [hor, Arith.Put.low8_merge, hL, hG]
  cases a <;> cases b <;> rfl

/-- The stride's address. -/
theorem strideS_eval (h37 : env.vars 37 = BitVec.ofNat 64 nf) (hnf : nf < 2 ^ 32) :
    strideS.eval env = env.vars 35 + BitVec.ofNat 64 (8 * (nf / 64)) := by
  show env.vars 35 + BinOp.apply .mul .W64 (hiS.eval env) (BitVec.ofNat 64 8) = _
  rw [hiS_eval h37 hnf]
  congr 1
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [Nat.mul_comm, BitVec.ofNat_mul]

/-- The first power's address. -/
theorem firstS_eval (h37 : env.vars 37 = BitVec.ofNat 64 nf) (hnf : nf < 2 ^ 32) :
    firstS.eval env = env.base 2 + BitVec.ofNat 64 (136 + 8 * (nf % 64)) := by
  show env.base 2 + BitVec.ofInt 64 0 +
      BinOp.apply .mul .W64 (loS.eval env) (BitVec.ofNat 64 8) + BitVec.ofNat 64 136 = _
  rw [loS_eval h37 hnf, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 2
  omega

/-- A load of a word memory holds. -/
theorem load_word {r o n v : Nat} {b : BitVec 64} (hb : env.base r = b)
    (h : WordAt env.mem0 (b + BitVec.ofNat 64 o) n v) : (Sym.load r o n).eval env = BitVec.ofNat 64 v := by
  show env.load r o n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, h.2]

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
