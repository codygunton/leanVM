module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.LinkScan
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaLoop
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): the middle segments' first frames

`unseen_is_empty`'s second half: no cell of a middle bound's first frame, at or above `LOW`, is touched. The code has
the loop twice (with and without cursors), so the cuts are `fs` or `fs'` and so on, with one invariant.

- `FrN`: the frames' words where the steps start; `fr_x` to `fr_left`: the code's `u32` arithmetic;
- `FrOk`, `BdDone`: the frame of a bound, of the bounds before one, untouched;
- `FrQ`, `FcQ`, `FpQ`, `RsQ`: at a bound, at a cell, at a cell's page, after the scan.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Cell Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg low touched)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame MemHdrs)
open ProverX64V3Clmul.Execute.SegRun (cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (add32_toNat mul32_toNat sub32_ofNat)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lit_add)

@[expose] public section

/-- **The frames' words**: `at2.fp`, the stride; the last segment's frames are `u32`s. -/
structure FrN [Host] (X : Px a2Fx) (p : Prediction Arg) (n : Nat) : Prop where
  h210 : X.g0 210 = pair32 p.at2.fp p.at2.nextFree
  h218 : X.g0 218 = pair32 p.stride p.dnf
  nf : p.at2.nextFree < 2 ^ 32
  dnf : p.dnf < 2 ^ 32
  fit : p.at2.fp + (n - 2) * p.stride < 2 ^ 32

/-- **Iteration `k`'s frame is untouched** at and above `LOW`. -/
def FrOk (p : Prediction Arg) (mm : Mem GPow) (k : Nat) : Prop :=
  ∀ c, max (p.start k).fp low ≤ c → c < (p.start k).fp + p.stride → touched (mm.cells c) = false

/-- The middle bounds before `i` are done. -/
def BdDone (p : Prediction Arg) (mm : Mem GPow) (n s i : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < i → FrOk p mm (bd n s j)

/-- At bound `i` (1782, 1826). -/
def FrQ (b : BitVec 64) (n s : Nat) (p : Prediction Arg) (mm : Mem GPow) (hd : MemHdrs) (i : Nat) (g : Nat → BitVec 64)
    (d : DataMem) : Prop := FsQ b n s p mm hd i g d ∧ BdDone p mm n s i

/-- At cell `c` of bound `i`'s frame (1803, 1847). -/
def FcQ (b : BitVec 64) (n s : Nat) (p : Prediction Arg) (mm : Mem GPow) (hd : MemHdrs) (i c : Nat)
    (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  FrQ b n s p mm hd i g d ∧ g 304 = BitVec.ofNat 64 c ∧
    g 305 = BitVec.ofNat 64 ((p.start (bd n s i)).fp + p.stride - c) ∧
    c < (p.start (bd n s i)).fp + p.stride ∧ max (p.start (bd n s i)).fp low ≤ c ∧
    ∀ x, max (p.start (bd n s i)).fp low ≤ x → x < c → touched (mm.cells x) = false

/-- At cell `c`'s page (1810, 1854). -/
def FpQ (b : BitVec 64) (n s : Nat) (p : Prediction Arg) (mm : Mem GPow) (hd : MemHdrs) (i c : Nat)
    (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  FcQ b n s p mm hd i c g d ∧ c < mm.used ∧ g 308 = cellAddr hd.pg c

/-- After the scan (1862). -/
def RsQ (b : BitVec 64) (n s : Nat) (p : Prediction Arg) (mm : Mem GPow) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  OwQ b n s p g d ∧ g 302 = BitVec.ofNat 64 mm.pages

/-! ## The code's values -/

/-- `at2.fp`. -/
def fpS : Sym := .un (.bytes 0 4) .W64 (.var 210)
/-- The stride. -/
def strS : Sym := .un (.bytes 0 4) .W64 (.var 218)
/-- The bound's frame. -/
def frS : Sym :=
  .bin .add .W32 fpS (.bin .mul .W32 (.un .trunc .W32 (.bin .add .W64 (.load 13 0 4) (.lit 18446744073709551614))) strS)
/-- Its first cell at or above `LOW`. -/
def mxS : Sym := .ite (.not (.cmp .ult .W32 frS (.lit 65537))) frS (.lit 65536)
/-- Its end. -/
def feS : Sym := .bin .add .W32 strS frS
/-- The cells left. -/
def lfS : Sym := .bin .sub .W32 (.bin .add .W32 fpS (.bin .mul .W32 (.bin .sub .W32 (.load 13 0 4) (.lit 1)) strS)) mxS
/-- The bound is the last middle one. -/
def lbS : SBool :=
  .cmp .eq .W64 (.bin .add .W64 (.lit 8) (.var 299)) (.bin .add .W64 (.lit 18446744073709551608)
    (.bin .add .W64 (.var 280) (.bin .mul .W64 (.bin .add .W64 (.var 282) (.lit 2)) (.lit 8))))

end

public section

/-! ## `u32` arithmetic -/

section

variable {a b : Nat}

theorem add32_eq (h : a + b < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [add32_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem mul32_eq (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a * b < 2 ^ 32) :
    BinOp.apply .mul .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [mul32_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a) (by omega),
    Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

theorem sub32_eq (ha : a < 2 ^ 32) (h : b ≤ a) :
    BinOp.apply .sub .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [sub32_ofNat ha h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem trunc32_eq (ha : a < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `lea r10d, [r9 - 2]`. -/
theorem sub2_eq (ha : a < 2 ^ 32) (h2 : 2 ≤ a) : UnOp.apply .trunc .W32
    (BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 18446744073709551614)) = BitVec.ofNat 64 (a - 2) := by
  have e : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 18446744073709551614) = BitVec.ofNat 64 (a - 2) := by
    rw [ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e, trunc32_eq (by omega)]

end

/-- A word below `2^32` read as a `u32`. -/
theorem word8_low {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 2 ^ 32) : WordAt d a 4 v := by
  have h1 : WordAt d a 4 (wordOf d a 4) := ⟨fun i hi ↦ h.1 i (by omega), rfl⟩
  have h2 : WordAt d (a + BitVec.ofNat 64 4) 4 (wordOf d (a + BitVec.ofNat 64 4) 4) := ⟨fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.1 (4 + i) (by omega), rfl⟩
  have e : v = _ := h.2.symm.trans (word_pair h1 h2).2
  have hl := Merge.wordAt4_lt h1
  rw [show v = wordOf d a 4 by omega]
  exact h1

/-! ## The frame's cells -/

section

variable [Kraken.Labels] {E : Env} {p : Prediction Arg} {k : Nat}

/-- **The bound's frame fits**: iteration `k` with its frame's end. -/
structure FrE (E : Env) (p : Prediction Arg) (k : Nat) : Prop where
  h210 : E.vars 210 = pair32 p.at2.fp p.at2.nextFree
  h218 : E.vars 218 = pair32 p.stride p.dnf
  nf : p.at2.nextFree < 2 ^ 32
  dnf : p.dnf < 2 ^ 32
  k2 : 2 < k
  k32 : k < 2 ^ 32
  hk : (Sym.load 13 0 4).eval E = BitVec.ofNat 64 k
  fit : (p.start k).fp + p.stride < 2 ^ 32

theorem FrE.lts (F : FrE E p k) : p.at2.fp < 2 ^ 32 ∧ p.stride < 2 ^ 32 ∧ (k - 2) * p.stride < 2 ^ 32 := by
  have h : p.at2.fp + (k - 2) * p.stride + p.stride < 2 ^ 32 := F.fit
  omega

theorem FrE.fp (F : FrE E p k) : fpS.eval E = BitVec.ofNat 64 p.at2.fp := (half_eval F.h210 F.lts.1 F.nf).1

theorem FrE.str (F : FrE E p k) : strS.eval E = BitVec.ofNat 64 p.stride := (half_eval F.h218 F.lts.2.1 F.dnf).1

/-- **The frame.** -/
theorem FrE.fr (F : FrE E p k) : frS.eval E = BitVec.ofNat 64 (p.start k).fp := by
  obtain ⟨h1, h2, h3⟩ := F.lts
  have hf : p.at2.fp + (k - 2) * p.stride + p.stride < 2 ^ 32 := F.fit
  have h4 := F.k2
  have h5 := F.k32
  show BinOp.apply .add .W32 (fpS.eval E) (BinOp.apply .mul .W32 (UnOp.apply .trunc .W32
    (BinOp.apply .add .W64 ((Sym.load 13 0 4).eval E) (BitVec.ofNat 64 18446744073709551614))) (strS.eval E)) = _
  rw [F.fp, F.str, F.hk, sub2_eq h5 (by omega), mul32_eq (by omega) h2 h3, add32_eq (by omega)]
  rfl

/-- **Its first cell at or above `LOW`.** -/
theorem FrE.mx (F : FrE E p k) : mxS.eval E = BitVec.ofNat 64 (max (p.start k).fp low) := by
  have hlt : (p.start k).fp < 2 ^ 32 := by have := F.fit; omega
  have e : (SBool.not (.cmp .ult .W32 frS (.lit 65537))).eval E = !decide ((p.start k).fp < 65537) := by
    show (!(SBool.cmp .ult .W32 frS (.lit 65537)).eval E) = _
    rw [lt32_eval F.fr (y := .lit 65537) (b := 65537) rfl hlt (by norm_num)]
  show (if (SBool.not (.cmp .ult .W32 frS (.lit 65537))).eval E then frS.eval E else BitVec.ofNat 64 65536) = _
  have hl : ProverAsm.Model.Segments.low = 65536 := rfl
  rw [e, hl]
  by_cases h : (p.start k).fp < 65537
  · rw [decide_eq_true h, ite_eq_right (by decide), max_eq_right (by omega)]
  · rw [decide_eq_false h, ite_eq_left (by decide), max_eq_left (by omega), F.fr]

/-- Its end. -/
theorem FrE.fe (F : FrE E p k) : feS.eval E = BitVec.ofNat 64 ((p.start k).fp + p.stride) := by
  show BinOp.apply .add .W32 (strS.eval E) (frS.eval E) = _
  have := F.fit
  rw [F.str, F.fr, add32_eq (by omega), Nat.add_comm]

theorem FrE.mx_lt (F : FrE E p k) : max (p.start k).fp low < 2 ^ 32 :=
  max_lt (by have := F.fit; omega) (by decide)

/-- **The test of an empty range.** -/
theorem FrE.none (F : FrE E p k) : (SBool.not (.cmp .ult .W32 mxS feS)).eval E =
    !decide (max (p.start k).fp low < (p.start k).fp + p.stride) := by
  show (!(SBool.cmp .ult .W32 mxS feS).eval E) = _
  rw [lt32_eval F.mx F.fe F.mx_lt F.fit]

/-- The first cell. -/
theorem FrE.cell (F : FrE E p k) : (Sym.un .trunc .W32 mxS).eval E = BitVec.ofNat 64 (max (p.start k).fp low) := by
  show UnOp.apply .trunc .W32 (mxS.eval E) = _
  rw [F.mx, trunc32_eq F.mx_lt]

/-- **The cells left.** -/
theorem FrE.left (F : FrE E p k) (h : max (p.start k).fp low < (p.start k).fp + p.stride) :
    lfS.eval E = BitVec.ofNat 64 ((p.start k).fp + p.stride - max (p.start k).fp low) := by
  obtain ⟨h1, h2, h3⟩ := F.lts
  have hf : p.at2.fp + (k - 2) * p.stride + p.stride < 2 ^ 32 := F.fit
  have h4 := F.k2
  have h5 := F.k32
  have e : p.at2.fp + (k - 1) * p.stride = (p.start k).fp + p.stride := by
    show _ = p.at2.fp + (k - 2) * p.stride + p.stride
    rw [show k - 1 = k - 2 + 1 by omega, Nat.succ_mul, Nat.add_assoc]
  have e' : (p.start k).fp = p.at2.fp + (k - 2) * p.stride := rfl
  show BinOp.apply .sub .W32 (BinOp.apply .add .W32 (fpS.eval E) (BinOp.apply .mul .W32
    (BinOp.apply .sub .W32 ((Sym.load 13 0 4).eval E) (BitVec.ofNat 64 1)) (strS.eval E))) (mxS.eval E) = _
  have hm : (k - 1) * p.stride < 2 ^ 32 := by omega
  rw [F.fp, F.str, F.hk, F.mx, sub32_eq h5 (by omega), mul32_eq (by omega) h2 hm, add32_eq (by omega), e,
    sub32_eq F.fit h.le]

omit [Kraken.Labels] in
/-- **Not touched**, from the state's byte and the count. -/
theorem untouched_of {c : Cell} (h1 : c.state = .unwritten) (h2 : c.count = 0) : touched c = false := by
  unfold touched
  rw [h1, h2]
  rfl

end

section

variable [Host] {X : Px a2Fx} {nb : List Region} {g : Nat → BitVec 64} {d : DataMem} {p : Prediction Arg} {s n i : Nat}
  {b : BitVec 64} {mm : Mem GPow} {hd : MemHdrs}

/-- A middle bound's iteration. -/
theorem BdN.mid (B : BdN X s n) (hi : i < s) : 5 ≤ bd n s i ∧ bd n s i ≤ n - 1 := by
  have h2 := B.two
  have h6 := B.n6
  have h : i * (n - 6) / s ≤ n - 6 := by
    refine Nat.div_le_of_le_mul ?_
    exact Nat.mul_le_mul_right _ hi.le
  unfold bd
  generalize i * (n - 6) / s = q at h ⊢
  omega

/-- Its frame ends below `2^32`. -/
theorem FrN.end32 (N : FrN X p n) (B : BdN X s n) (hi : i < s) : (p.start (bd n s i)).fp + p.stride < 2 ^ 32 := by
  obtain ⟨h1, h2⟩ := B.mid hi
  have h6 := B.n6
  have h := N.fit
  have h' : (bd n s i - 2 + 1) * p.stride ≤ (n - 2) * p.stride := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h'
  show p.at2.fp + (bd n s i - 2) * p.stride + p.stride < _
  omega

/-- **The frame's facts at a template with the bound's window.** -/
theorem frE_of (N : FrN X p n) (B : BdN X s n) (hgs : ∀ j, a2Fx j = true → g j = X.g0 j) (hi : i < s)
    (hO : OwQ b n s p g d) (h303 : g 303 = b + BitVec.ofNat 64 (8 * i)) {E : Env} (hv : E.vars = g) (hd' : E.mem0 = d)
    (hb : E.base 13 = g 303) : FrE E p (bd n s i) := by
  obtain ⟨h1, h2⟩ := B.mid hi
  have h6 := B.n6
  have h32 := B.n32
  have hw : WordAt d (b + BitVec.ofNat 64 (8 * i)) 4 (bd n s i) := word8_low (hO.1 i (by omega)) (by omega)
  refine ⟨by rw [hv, hgs 210 rfl, N.h210], by rw [hv, hgs 218 rfl, N.h218], N.nf, N.dnf, by omega, by omega, ?_,
      N.end32 B hi⟩
  refine load_of (hb.trans h303) ?_
  rw [BitVec.add_zero, hd']
  exact hw

omit [Host] in
/-- **The last middle bound.** -/
theorem last_bd [Kraken.Labels] {E : Env} (h299 : E.vars 299 = b + BitVec.ofNat 64 (8 * i)) (h280 : E.vars 280 = b)
    (h282 : E.vars 282 = BitVec.ofNat 64 (s - 1)) (hs : 1 ≤ s) (hs' : s < 2 ^ 59) (hi : i < s) :
    lbS.eval E = decide (i + 1 = s) := by
  have e1 : (Sym.bin .add .W64 (.lit 8) (.var 299)).eval E = b + BitVec.ofNat 64 (8 * (i + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.vars 299) = _
    rw [ProverX64V3Clmul.Trace.add_apply, h299, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have e2 : (Sym.bin .add .W64 (.lit 18446744073709551608) (.bin .add .W64 (.var 280)
      (.bin .mul .W64 (.bin .add .W64 (.var 282) (.lit 2)) (.lit 8)))).eval E = b + BitVec.ofNat 64 (8 * s) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (BinOp.apply .add .W64 (E.vars 280)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 282) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 8))) = _
    have h8 : BitVec.ofNat 64 18446744073709551608 + (b + BitVec.ofNat 64 (8 * (s - 1 + 2))) =
        b + BitVec.ofNat 64 (8 * (s - 1 + 2)) - BitVec.ofNat 64 8 := lit_add (k := 8) (by decide) (by norm_num) _
    rw [h280, h282, ProverX64V3Clmul.Trace.add_apply (BitVec.ofNat 64 (s - 1)), ← BitVec.ofNat_add,
      mul8_of (i := s - 1 + 2) rfl, ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply,
      h8, show 8 * (s - 1 + 2) = 8 * s + 8 by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.add_sub_cancel]
  show CmpOp.apply .eq .W64 (Sym.eval _ _) (Sym.eval _ _) = _
  rw [e1, e2]
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have h' := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp h)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h'
    omega
  · rintro rfl
    rfl

omit [Host] in
/-- One bound more. -/
theorem BdDone.succ (h : BdDone p mm n s i) (hi : FrOk p mm (bd n s i)) : BdDone p mm n s (i + 1) := fun j h1 h2 ↦ by
  rcases Nat.lt_or_ge j i with h' | h'
  · exact h j h1 h'
  · rw [show j = i by omega]
    exact hi

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
