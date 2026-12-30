module

public import ProverX64V3Clmul.Execute.SegRun.Own.LoopB
import Mathlib.Tactic.IntervalCases

/-!
# `Prediction::own` (x86-64): the result's words are `own32`

The code's result words (`resLoV`, `resHiV`, over the prediction's two words, ghosts 25 and 26)
hold `own32`'s four `u32`:

- `word25`, `word26`: the prediction's words are `fp + 2³² next_free` and `stride + 2³² dnf`;
- `lane_toNat`: a lane is `max((f + (a - 2) s) mod 2³², LOW)`;
- `resLoV_toNat`, `resHiV_toNat`: the two words are `own32`'s first two and last two entries;
- `own32_words`: the 16 bytes of the two words are `own32`'s four `u32`, as `OwnPost` reads them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable {A : Type}

/-! ## Halves and lanes -/

theorem lo32_toNat (z : BitVec 64) : (lo32 z).toNat = z.toNat % 2 ^ 32 := by
  simp [lo32, BitVec.toNat_setWidth]

theorem hi32_toNat (z : BitVec 64) : (hi32 z).toNat = z.toNat / 2 ^ 32 := by
  have := z.isLt
  simp only [hi32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by omega)

theorem mxLow_toNat (x : BitVec 32) : (mxLow x).toNat = max x.toNat ProverAsm.Model.Segments.low := by
  unfold mxLow
  split
  · rename_i h
    rw [BitVec.lt_def] at h
    simp only [ProverAsm.Model.Segments.low, BitVec.toNat_ofNat] at h ⊢
    omega
  · rename_i h
    rw [BitVec.lt_def] at h
    simp only [ProverAsm.Model.Segments.low, BitVec.toNat_ofNat] at h ⊢
    omega

theorem pack_toNat (x y : BitVec 32) : (pack x y).toNat = x.toNat + 2 ^ 32 * y.toNat := by
  have hl := congrArg BitVec.toNat (lo32_pack x y)
  have hh := congrArg BitVec.toNat (hi32_pack x y)
  rw [lo32_toNat] at hl
  rw [hi32_toNat] at hh
  have := Nat.div_add_mod (pack x y).toNat (2 ^ 32)
  rw [hl, hh] at this
  omega

theorem minus2_toNat {x : BitVec 64} (h : 2 ≤ x.toNat) : (minus2 x).toNat = x.toNat - 2 := by
  have := x.isLt
  simp only [minus2, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **A lane**: `max((f + (a - 2) s) mod 2³², LOW)`. -/
theorem lane_toNat (s f : BitVec 32) {a : BitVec 64} (ha : 2 ≤ a.toNat) :
    (mxLow (s * lo32 (minus2 a) + f)).toNat =
      max ((f.toNat + (a.toNat - 2) * s.toNat) % 2 ^ 32) ProverAsm.Model.Segments.low := by
  rw [mxLow_toNat, BitVec.toNat_add, BitVec.toNat_mul, lo32_toNat, minus2_toNat ha]
  congr 1
  have h : Nat.ModEq (2 ^ 32) (s.toNat * ((a.toNat - 2) % 2 ^ 32) % 2 ^ 32) ((a.toNat - 2) * s.toNat) :=
    (Nat.mod_modEq _ _).trans (by rw [Nat.mul_comm]; exact (Nat.mod_modEq _ _).mul_right _)
  rw [Nat.add_comm _ f.toNat]
  exact h.add_left _

/-! ## The prediction's words -/

/-- A word of 8 bytes is its two halves of 4. -/
theorem wordOf_8 (d : DataMem) (a : BitVec 64) :
    wordOf d a 8 = wordOf d a 4 + 2 ^ 32 * wordOf d (a + 4#64) 4 := by
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, BitVec.add_assoc]
  simp only [show (4#64 : BitVec 64) + BitVec.ofNat 64 0 = BitVec.ofNat 64 4 from rfl,
    show (4#64 : BitVec 64) + BitVec.ofNat 64 1 = BitVec.ofNat 64 5 from rfl,
    show (4#64 : BitVec 64) + BitVec.ofNat 64 2 = BitVec.ofNat 64 6 from rfl,
    show (4#64 : BitVec 64) + BitVec.ofNat 64 3 = BitVec.ofNat 64 7 from rfl]
  omega

/-- Two 4-byte words, `u` at `a` and `v` at `a + 4`, are the 8-byte word `u + 2³² v`. -/
theorem word_pair {d : DataMem} {a : BitVec 64} {u v : Nat} (hu : WordAt d a 4 u)
    (hv : WordAt d (a + 4#64) 4 v) : wordOf d a 8 = u + 2 ^ 32 * v := by
  rw [wordOf_8, hu.2, hv.2]

section
variable [Kraken.Labels] {c : Call A} (he : Entry c)
include he

/-- The prediction's word at `24`: `fp + 2³² next_free`. -/
theorem word25 : wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 24) 8 =
    c.p.at2.fp + 2 ^ 32 * c.p.at2.nextFree :=
  word_pair he.pred.fp (by rw [BitVec.add_assoc]; exact he.pred.nextFree)

/-- The prediction's word at `88`: `stride + 2³² dnf`. -/
theorem word26 : wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 88) 8 = c.p.stride + 2 ^ 32 * c.p.dnf :=
  word_pair he.pred.stride (by rw [BitVec.add_assoc]; exact he.pred.dnf)

theorem fp_lt : c.p.at2.fp < 2 ^ 32 := by rw [← he.pred.fp.2]; exact wordOf_lt _ _ 4
theorem nf_lt : c.p.at2.nextFree < 2 ^ 32 := by rw [← he.pred.nextFree.2]; exact wordOf_lt _ _ 4
theorem stride_lt : c.p.stride < 2 ^ 32 := by rw [← he.pred.stride.2]; exact wordOf_lt _ _ 4
theorem dnf_lt : c.p.dnf < 2 ^ 32 := by rw [← he.pred.dnf.2]; exact wordOf_lt _ _ 4

/-- The halves of the prediction's words. -/
theorem halves {g : Nat → BitVec 64}
    (h25 : g 25 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 24) 8))
    (h26 : g 26 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 88) 8)) :
    (lo32 (g 25)).toNat = c.p.at2.fp ∧ (hi32 (g 25)).toNat = c.p.at2.nextFree ∧
      (lo32 (g 26)).toNat = c.p.stride ∧ (hi32 (g 26)).toNat = c.p.dnf := by
  have f1 := fp_lt he
  have f2 := nf_lt he
  have f3 := stride_lt he
  have f4 := dnf_lt he
  rw [h25, h26, lo32_toNat, hi32_toNat, lo32_toNat, hi32_toNat, word25 he, word26 he,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **The result's low word**: `own32`'s first two entries. -/
theorem resLoV_toNat {g : Nat → BitVec 64}
    (h25 : g 25 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 24) 8))
    (h26 : g 26 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 88) 8)) :
    (resLoV c g).toNat = max (fp32 c.p (reg c.m0 .rdx).toNat) ProverAsm.Model.Segments.low +
      2 ^ 32 * max (fp32 c.p (reg c.m0 .rcx).toNat) ProverAsm.Model.Segments.low := by
  obtain ⟨e1, -, e3, -⟩ := halves he h25 h26
  rw [resLoV, pack_toNat, lane_toNat _ _ he.a2, lane_toNat _ _ he.b2, e1, e3]
  rfl

/-- **The result's high word**: `own32`'s last two entries. -/
theorem resHiV_toNat {g : Nat → BitVec 64}
    (h25 : g 25 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 24) 8))
    (h26 : g 26 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 88) 8)) :
    (resHiV c g).toNat = max (nf32 c.p (reg c.m0 .rdx).toNat) ProverAsm.Model.Segments.low +
      2 ^ 32 * max (nf32 c.p (reg c.m0 .rcx).toNat) ProverAsm.Model.Segments.low := by
  obtain ⟨-, e2, -, e4⟩ := halves he h25 h26
  rw [resHiV, pack_toNat, lane_toNat _ _ he.a2, lane_toNat _ _ he.b2, e2, e4]
  rfl

end

/-! ## The result's bytes -/

/-- The low half of an 8-byte word in memory is a 4-byte word. -/
theorem word_lo {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i)) :
    WordAt d a 4 (x.toNat % 2 ^ 32) := by
  refine wordAt_of_digits (by omega) fun i hi => ?_
  rw [h i (by omega), Sym.byteOf]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  interval_cases i <;> omega

/-- The high half of an 8-byte word in memory is a 4-byte word. -/
theorem word_hi {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i)) :
    WordAt d (a + 4#64) 4 (x.toNat / 2 ^ 32) := by
  have hx := x.isLt
  refine wordAt_of_digits (by omega) fun i hi => ?_
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (4 + i) by
    rw [BitVec.ofNat_add], h (4 + i) (by omega), Sym.byteOf]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  interval_cases i <;> omega

/-- **The result's 16 bytes are four `u32`**: the low word `lo` at `out`, the high word `hi` at
`out + 8`. -/
theorem own32_words {d : DataMem} {out lo hi : BitVec 64} {u0 u1 u2 u3 : Nat}
    (hlo : ∀ i < 8, d.get? (out + BitVec.ofNat 64 i) = some (Sym.byteOf lo i))
    (hhi : ∀ i < 8, d.get? (out + 8#64 + BitVec.ofNat 64 i) = some (Sym.byteOf hi i))
    (h0 : u0 < 2 ^ 32) (h2 : u2 < 2 ^ 32)
    (hl : lo.toNat = u0 + 2 ^ 32 * u1) (hh : hi.toNat = u2 + 2 ^ 32 * u3) :
    ∀ i (hi : i < 4), WordAt d (out + BitVec.ofNat 64 (4 * i)) 4 ([u0, u1, u2, u3][i]'(by simpa)) := by
  have l0 := word_lo hlo
  have l1 := word_hi hlo
  have l2 := word_lo hhi
  have l3 := word_hi hhi
  rw [hl] at l0 l1
  rw [hh] at l2 l3
  have e0 : (u0 + 2 ^ 32 * u1) % 2 ^ 32 = u0 := by omega
  have e1 : (u0 + 2 ^ 32 * u1) / 2 ^ 32 = u1 := by omega
  have e2 : (u2 + 2 ^ 32 * u3) % 2 ^ 32 = u2 := by omega
  have e3 : (u2 + 2 ^ 32 * u3) / 2 ^ 32 = u3 := by omega
  rw [e0] at l0
  rw [e1] at l1
  rw [e2] at l2
  rw [e3, BitVec.add_assoc] at l3
  intro i hi
  match i, hi with
  | 0, _ => rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero]; exact l0
  | 1, _ => exact l1
  | 2, _ => exact l2
  | 3, _ => exact l3

end

end ProverX64V3Clmul.Execute.SegRun.Own
