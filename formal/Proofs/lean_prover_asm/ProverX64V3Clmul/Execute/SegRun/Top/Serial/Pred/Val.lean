module

public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Lemmas
public import Elf.X64.Sym.ReplaceLow
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts1
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Model

/-!
# `segments::run`'s serial part (x86-64): the byte tests of `predict`'s loop

The loop keeps its tests of the cells' states and counts in low bytes of registers (`xorb`, `sete`, `andb`, …):
`b8`, `b32` are a value's low 8 and 32 bits, and each operation's low bits are given by its operands' (`b8_…`,
`b32_…`). `byte_dec` decides a leaf's conditions from the two cells' states and whether their counts agree or are `0`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Execute (Cell CellState)
open ProverX64V3Clmul.Execute.SegRun (stateCode)

@[expose] public section

/-- A value's low 8 bits. -/
def b8 (x : BitVec 64) : BitVec 8 := x.setWidth 8

/-- A value's low 32 bits. -/
def b32 (x : BitVec 64) : BitVec 32 := x.setWidth 32

end

public section

theorem not_T [Kraken.Labels] {E : Env} {b : SBool} (h : (SBool.not b).eval E = true) : b.eval E = false := by
  simpa [SBool.eval] using h

theorem not_F [Kraken.Labels] {E : Env} {b : SBool} (h : (SBool.not b).eval E = false) : b.eval E = true := by
  simpa [SBool.eval] using h

theorem b8_merge (x y : BitVec 64) : b8 (BinOp.apply .merge .W8 x y) = b8 y := setWidth_replaceLow x (b8 y)

theorem b8_ext (v : BitVec 8) : b8 (ext .W8 v) = v := by
  show BitVec.setWidth 8 (BitVec.setWidth 64 v) = v
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem b32_ext (v : BitVec 32) : b32 (ext .W32 v) = v := by
  show BitVec.setWidth 32 (BitVec.setWidth 64 v) = v
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem b8_xor (x y : BitVec 64) : b8 (BinOp.apply .xor .W8 x y) = b8 x ^^^ b8 y := b8_ext _
theorem b8_and (x y : BitVec 64) : b8 (BinOp.apply .and .W8 x y) = b8 x &&& b8 y := b8_ext _
theorem b8_or (x y : BitVec 64) : b8 (BinOp.apply .or .W8 x y) = b8 x ||| b8 y := b8_ext _

theorem b8_b32 (x : BitVec 64) : (b32 x).setWidth 8 = b8 x := by
  unfold b8 b32
  rw [BitVec.setWidth_setWidth_of_le _ (by decide)]

theorem b8_ext32 (v : BitVec 32) : b8 (ext .W32 v) = v.setWidth 8 := by
  rw [← b8_b32, b32_ext]

theorem b8_trunc (x : BitVec 64) : b8 (UnOp.apply .trunc .W32 x) = b8 x := by
  show b8 (ext .W32 (b32 x)) = _
  rw [b8_ext32, b8_b32]

theorem b8_zext (x : BitVec 64) : b8 (UnOp.apply (.zext .W8) .W32 x) = b8 x := by
  show b8 (ext .W32 ((b8 x).setWidth 32)) = _
  rw [b8_ext32, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem b8_lit (n : Nat) : b8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  unfold b8
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

theorem b32_lit (n : Nat) : b32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  unfold b32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

theorem b8_ite (c : Bool) (x y : BitVec 64) :
    b8 (if c = true then x else y) = if c = true then b8 x else b8 y := by cases c <;> rfl

theorem b32_and_self (x : BitVec 64) : b32 (BinOp.apply .and .W32 x x) = b32 x :=
  (b32_ext _).trans (BitVec.and_self (x := b32 x))

theorem eq_b8 (x y : BitVec 64) : CmpOp.apply .eq .W8 x y = (b8 x == b8 y) := rfl
theorem eq_b32 (x y : BitVec 64) : CmpOp.apply .eq .W32 x y = (b32 x == b32 y) := rfl

/-- Two counts, from the 32 bits the code compares. -/
theorem count_eq {n1 n2 : Nat} (h1 : n1 < 2 ^ 32) (h2 : n2 < 2 ^ 32) :
    BitVec.ofNat 32 n1 = BitVec.ofNat 32 n2 ↔ n1 = n2 :=
  ⟨fun h ↦ by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this, fun h ↦ h ▸ rfl⟩

/-- What the code knows of the two cells. -/
structure Cells (k1 k2 : Cell) (s1 s2 n1 n2 : BitVec 64) : Prop where
  s1 : b8 s1 = BitVec.ofNat 8 (stateCode k1.state)
  s2 : b8 s2 = BitVec.ofNat 8 (stateCode k2.state)
  n1 : b32 n1 = BitVec.ofNat 32 k1.count
  n2 : b32 n2 = BitVec.ofNat 32 k2.count
  lt1 : k1.count < 2 ^ 32
  lt2 : k2.count < 2 ^ 32

/-- `touched`, from the state and whether the count is `0`. -/
@[expose] def tB (t : CellState) (z : Bool) : Bool := t != .unwritten || !z

/-- `isArg`, from the states and whether the counts agree. -/
@[expose] def aB (t1 t2 : CellState) (e : Bool) : Bool := t1 == .written && t2 == .written && e

theorem touched_eq (k : Cell) : ProverAsm.Model.Segments.touched k = tB k.state (decide (k.count = 0)) := by
  unfold ProverAsm.Model.Segments.touched tB
  by_cases h : k.count = 0 <;> simp [h]

theorem isArg_iff (k1 k2 : Cell) : isArg k1 k2 ↔ aB k1.state k2.state (decide (k1.count = k2.count)) = true := by
  unfold isArg aB
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- Two counts' test. -/
theorem count_dec {n1 n2 : Nat} (h1 : n1 < 2 ^ 32) (h2 : n2 < 2 ^ 32) :
    (BitVec.ofNat 32 n1 == BitVec.ofNat 32 n2) = decide (n1 = n2) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact count_eq h1 h2

/-- A leaf's condition `hc` in the states and counts of the cells `k1`, `k2`, then every case. -/
macro "byte_dec " k1:ident k2:ident h:ident hc:ident : tactic => `(tactic| (
  obtain ⟨hs1, hs2, hn1, hn2, hl1, hl2⟩ := $h
  have e12 := count_dec hl1 hl2
  have e10 := count_dec hl1 (n2 := 0) (by decide)
  have e20 := count_dec hl2 (n2 := 0) (by decide)
  simp only [SBool.eval, Sym.eval, eq_b8, eq_b32, b8_merge, b8_xor, b8_and, b8_or, b8_trunc, b8_zext, b8_lit,
    b8_ite, b32_lit, b32_and_self, hs1, hs2, hn1, hn2, e12, e10, e20] at $hc:ident
  have ec : decide (($k1).count = ($k2).count) = true → decide (($k1).count = 0) = decide (($k2).count = 0) := fun h ↦ by
    rw [of_decide_eq_true h]
  have ez : decide (($k1).count = 0) = true → decide (($k2).count = 0) = true → decide (($k1).count = ($k2).count) = true := fun h h' ↦
    decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true h').symm)
  try simp only [touched_eq, isArg_iff]
  clear * - $hc ec ez
  generalize decide (($k1).count = ($k2).count) = q12 at *
  generalize decide (($k1).count = 0) = q1 at *
  generalize decide (($k2).count = 0) = q2 at *
  generalize ($k1).state = t1 at *
  generalize ($k2).state = t2 at *
  revert $hc:ident ec ez
  cases t1 <;> cases t2 <;> cases q12 <;> cases q1 <;> cases q2 <;> decide))

section
variable [Kraken.Labels] {E : Env} {j v : Nat}

/-- The low 32 bits of a word, as a `movl` loads them. -/
theorem ev_lo32 (h : (E.vars j).toNat % 2 ^ 32 = v) : (lo32 j).eval E = BitVec.ofNat 64 v := by
  show BitVec.ofNat 64 ((E.vars j).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 4)) = _
  rw [show 2 ^ (8 * 0) = 1 from rfl, Nat.div_one]
  exact congrArg _ h

/-- The high 32 bits of a word. -/
theorem ev_hi32 (h : (E.vars j).toNat / 2 ^ 32 = v) : (hi32 j).eval E = BitVec.ofNat 64 v := by
  show BitVec.ofNat 64 ((E.vars j).toNat / 2 ^ (8 * 4) % 2 ^ (8 * 4)) = _
  have hv := (E.vars j).isLt
  rw [show 8 * 4 = 32 from rfl, h, Nat.mod_eq_of_lt (by omega)]

omit [Kraken.Labels] in
theorem b32_toNat (x : BitVec 64) : (b32 x).toNat = x.toNat % 2 ^ 32 := BitVec.toNat_setWidth ..

/-- **The test `at1.fp + o < LOW`.** -/
theorem ev_low {fp o : Nat} (h61 : (E.vars 61).toNat / 2 ^ 32 = fp) (h156 : E.vars 156 = BitVec.ofNat 64 o)
    (hlt : fp + o < 2 ^ 32) :
    (SBool.cmp .ult .W32 (.bin .add .W32 (.var 156) (hi32 61)) (.lit 65536)).eval E = decide (fp + o < 65536) := by
  show BitVec.ult (b32 (ext .W32 (b32 (E.vars 156) + b32 ((hi32 61).eval E)))) (b32 (BitVec.ofNat 64 65536)) = _
  rw [b32_ext, h156, ev_hi32 h61, b32_lit, b32_lit, b32_lit]
  unfold BitVec.ult
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (o % 2 ^ 32 + fp % 2 ^ 32) % 2 ^ 32 = fp + o by omega]

/-- **The offset's cell in iteration 2's frame.** -/
theorem ev_c2S {fp o : Nat} (h105 : (E.vars 105).toNat / 2 ^ 32 = fp) (h156 : E.vars 156 = BitVec.ofNat 64 o)
    (hlt : fp + o < 2 ^ 32) : c2S.eval E = BitVec.ofNat 64 (fp + o) := by
  show ext .W32 (b32 (BinOp.apply .add .W64 ((hi32 105).eval E) (E.vars 156))) = _
  rw [ev_hi32 h105, h156]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add, b32_lit]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.setWidth 64 (BitVec.ofNat 32 (fp + o))).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The loop's end test. -/
theorem ev_last {o n : Nat} (h102 : E.vars 102 = BitVec.ofNat 64 n) (h156 : E.vars 156 = BitVec.ofNat 64 o)
    (hn : n < 2 ^ 64) (ho : o < n) :
    (SBool.cmp .eq .W64 (.var 102) (.bin .add .W64 (.var 156) (.lit 1))).eval E = decide (n = o + 1) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, h102, h156]
  rw [← BitVec.ofNat_add, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)] at this

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
