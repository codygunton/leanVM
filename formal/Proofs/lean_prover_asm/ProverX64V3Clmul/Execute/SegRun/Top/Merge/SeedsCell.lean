module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpStep
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainKit
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith
public import Common.FieldLaws
public import Common.KBits

/-!
# `merge`'s second half in `segments::run` (x86-64): comparing two cells

The compiled `Cell` comparison (`derive(PartialEq)`: the count at 32 bits, the first lane, the other
two by `vpcmpeqq`, `vmovmskpd` and a test of each bit, the state's byte), as the walks' conditions
state it:

- `CellVals x v0 v1 v2 vn vs`: the five values are `x`'s fields; from memory (`CellVals.of_load`),
  or an unwritten cell's zeros (`CellVals.zero`);
- `cond_c1`, `cond_c2`: the two lanes' tests of the mask; `cond_state`: the state's;
- `CellVals.ext`: the fields equal, the cells are; `CellVals.congr`: the converse;
- `cond_used`, `cond_page`, `cond_none`: a cell past `used`, its page below the count, no item left.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Model.Execute (Cell CellState)
open ProverX64V3Clmul.Execute.SegRun (CellAt stateCode pageCells)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (ult64 eq64 shr16 load_of)

@[expose] public section

/-- **The five values are cell `x`'s fields**: its word's lanes, its count (a `u32`), its state's
code. -/
structure CellVals (x : Cell) (v0 v1 v2 vn vs : BitVec 64) : Prop where
  c0 : v0 = BitVec.ofNat 64 x.word.c0.lane.toNat
  c1 : v1 = BitVec.ofNat 64 x.word.c1.lane.toNat
  c2 : v2 = BitVec.ofNat 64 x.word.c2.lane.toNat
  n : vn = BitVec.ofNat 64 x.count
  s : vs = BitVec.ofNat 64 (stateCode x.state)
  lt : x.count < 2 ^ 32

end

public section

/-! ## Two cells -/

/-- Two words below `2 ^ 64` equal as 64-bit values. -/
theorem ofNat64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have e := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e

/-- A `u32`'s low 32 bits. -/
theorem low32_u32 {a : Nat} (ha : a < 2 ^ 32) : (BitVec.ofNat 64 a).toNat % 2 ^ 32 = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans ha (by norm_num)), Nat.mod_eq_of_lt ha]

section
variable {x y : Cell} {v0 v1 v2 vn vs u0 u1 u2 un us : BitVec 64}

/-- An unwritten cell's fields are zeros. -/
theorem CellVals.zero : CellVals Cell.unwritten (BitVec.ofNat 64 0) (BitVec.ofNat 64 0)
    (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.two_pow_pos 32⟩

/-- **Two cells with equal fields are equal**, the counts compared at 32 bits. -/
theorem CellVals.ext (hx : CellVals x v0 v1 v2 vn vs) (hy : CellVals y u0 u1 u2 un us)
    (h0 : v0 = u0) (h1 : v1 = u1) (h2 : v2 = u2) (hn : vn.toNat % 2 ^ 32 = un.toNat % 2 ^ 32)
    (hs : x.state = y.state) : x = y := by
  have lane : ∀ {a b : UInt64}, BitVec.ofNat 64 a.toNat = BitVec.ofNat 64 b.toNat → a = b :=
    fun {a b} h ↦ UInt64.toNat_inj.mp (ofNat64_inj a.toNat_lt b.toNat_lt h)
  rw [hx.c0, hy.c0] at h0
  rw [hx.c1, hy.c1] at h1
  rw [hx.c2, hy.c2] at h2
  rw [hx.n, hy.n, low32_u32 hx.lt, low32_u32 hy.lt] at hn
  have hw : x.word = y.word := LeanVM.Parameters.E.ext_c
    (LeanVM.Parameters.K.lane_injective (lane h0)) (LeanVM.Parameters.K.lane_injective (lane h1))
    (LeanVM.Parameters.K.lane_injective (lane h2))
  clear hx hy h0 h1 h2 lane
  obtain ⟨wx, nx, sx⟩ := x
  obtain ⟨wy, ny, sy⟩ := y
  dsimp only at hw hn hs
  rw [hw, hn, hs]

/-- **Equal cells have equal fields.** -/
theorem CellVals.congr (hx : CellVals x v0 v1 v2 vn vs) (hy : CellVals y u0 u1 u2 un us)
    (h : x = y) : v0 = u0 ∧ v1 = u1 ∧ v2 = u2 ∧ vn = un := by
  subst h
  exact ⟨hx.c0.trans hy.c0.symm, hx.c1.trans hy.c1.symm, hx.c2.trans hy.c2.symm,
    hx.n.trans hy.n.symm⟩

end

/-! ## The conditions -/

section
variable [Kraken.Labels] {E : Env}

/-- **A cell in memory gives its loads**: the cell at byte `o` of region `r`. -/
theorem CellVals.of_load {r o : Nat} {b : BitVec 64} {x : Cell} (hb : E.base r = b)
    (h : CellAt E.mem0 (b + BitVec.ofNat 64 o) x) :
    CellVals x ((Sym.load r o 8).eval E) ((Sym.load r (o + 8) 8).eval E)
      ((Sym.load r (o + 16) 8).eval E) ((Sym.load r (o + 24) 4).eval E)
      ((Sym.load r (o + 28) 1).eval E) := by
  have a : ∀ i, b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) :=
    fun i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h1 := h.c1
  have h2 := h.c2
  have h3 := h.count
  have h4 := h.state
  rw [a 8] at h1
  rw [a 16] at h2
  rw [a 24] at h3
  rw [a 28] at h4
  exact ⟨load_of hb h.c0, load_of hb h1, load_of hb h2, load_of hb h3, load_of hb h4,
    wordAt4_lt h3⟩

/-- **The second lane's test** (`vmovmskpd`'s bit 0, `test $1; je`), from the comparison `p`. -/
theorem cond_c1 {p q : SBool} {b : Bool}
    (h : (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .or .W64
      (.bin .shl .W64 (.bin .shr .W64 (.ite p (.lit 18446744073709551615) (.lit 0)) (.lit 63))
        (.lit 0))
      (.bin .shl .W64 (.bin .shr .W64 (.ite q (.lit 18446744073709551615) (.lit 0)) (.lit 63))
        (.lit 1))) (.lit 1)) (.lit 0)).eval E = b) : p.eval E = !b := by
  subst h
  simp only [SBool.eval, Sym.eval]
  generalize p.eval E = x
  generalize q.eval E = y
  cases x <;> cases y <;> decide +kernel

/-- **The third lane's test** (`vmovmskpd`'s bit 1, `shr %bl; je`), from the comparison `q`. -/
theorem cond_c2 {p q : SBool} {b : Bool}
    (h : (SBool.cmp .eq .W8 (.bin .shr .W8 (.bin .or .W64
      (.bin .shl .W64 (.bin .shr .W64 (.ite p (.lit 18446744073709551615) (.lit 0)) (.lit 63))
        (.lit 0))
      (.bin .shl .W64 (.bin .shr .W64 (.ite q (.lit 18446744073709551615) (.lit 0)) (.lit 63))
        (.lit 1))) (.lit 1)) (.lit 0)).eval E = b) : q.eval E = !b := by
  subst h
  simp only [SBool.eval, Sym.eval]
  generalize p.eval E = x
  generalize q.eval E = y
  cases x <;> cases y <;> decide +kernel

/-- **The states' test.** -/
theorem cond_state {a k : Sym} {s s' : CellState} {b : Bool}
    (ha : a.eval E = BitVec.ofNat 64 (stateCode s)) (hk : k.eval E = BitVec.ofNat 64 (stateCode s'))
    (h : (SBool.cmp .eq .W8 a k).eval E = b) : s = s' ↔ b = true := by
  subst h
  simp only [SBool.eval, ha, hk]
  cases s <;> cases s' <;> decide +kernel

/-- A state's byte, zero-extended. -/
theorem zext8_state {a : Sym} {s : CellState} (ha : a.eval E = BitVec.ofNat 64 (stateCode s)) :
    (Sym.un (.zext .W8) .W32 a).eval E = BitVec.ofNat 64 (stateCode s) := by
  simp only [Sym.eval, ha]
  cases s <;> decide +kernel

/-- **`Mem::covered`'s test** (`cmp; jbe`): cell `k` is past `used`. -/
theorem cond_used {a k : Sym} {u v : Nat} {b : Bool} (ha : a.eval E = BitVec.ofNat 64 u)
    (hk : k.eval E = BitVec.ofNat 64 v) (hu : u < 2 ^ 64) (hv : v < 2 ^ 64)
    (h : (SBool.or (.cmp .ult .W64 a k) (.cmp .eq .W64 a k)).eval E = b) : u ≤ v ↔ b = true := by
  subst h
  simp only [SBool.eval, ha, hk]
  rw [ult64 hu hv, eq64 hu hv, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  exact Nat.le_iff_lt_or_eq

/-- **The page's bounds check**: cell `v`'s page is below the pages' count `u`. -/
theorem cond_page {a k : Sym} {u v : Nat} {b : Bool} (ha : a.eval E = BitVec.ofNat 64 u)
    (hk : k.eval E = BitVec.ofNat 64 v) (hu : u < 2 ^ 64) (hv : v < 2 ^ 32)
    (h : (SBool.not (.cmp .ult .W64 (.bin .shr .W32 k (.lit 16)) a)).eval E = b) :
    v / pageCells < u ↔ b = false := by
  subst h
  have h1 : (Sym.bin .shr .W32 k (.lit 16)).eval E = BitVec.ofNat 64 (v / pageCells) := by
    show BinOp.apply .shr .W32 (k.eval E) (BitVec.ofNat 64 16) = _
    rw [hk, shr16 hv]
  have h2 : v / pageCells < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans hv (by norm_num))
  show _ ↔ (!(CmpOp.apply .ult .W64 ((Sym.bin .shr .W32 k (.lit 16)).eval E) (a.eval E))) = false
  rw [h1, ha, ult64 h2 hu, Bool.not_eq_false', decide_eq_true_iff]

/-- **No item left** (`sub $1; jb`). -/
theorem cond_none {a : Sym} {u : Nat} {b : Bool} (ha : a.eval E = BitVec.ofNat 64 u)
    (hu : u < 2 ^ 64) (h : (SBool.cmp .ult .W64 a (.lit 1)).eval E = b) : u = 0 ↔ b = true := by
  subst h
  show _ ↔ CmpOp.apply .ult .W64 (a.eval E) (BitVec.ofNat 64 1) = true
  rw [ha, ult64 hu (by norm_num), decide_eq_true_iff]
  exact Nat.lt_one_iff.symm

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
