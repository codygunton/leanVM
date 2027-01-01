module

public import ProverAsm.Bus.X64.Table.Jobs.Basic
public import ProverAsm.Commit.X64.Mem
public import ProverX64V3Clmul.KeccakGkr.RowsSums.TermsSpec
import all ProverAsm.Contract.Bus.Lanes
import Elf.X64.Sym.Lanes
import Elf.X64.Sym.Sound.VecOps

/-!
# Eight lanes in memory, word by word

A stretch of vector code is proved on 64-bit words. `WAt` is a word at a byte of an object.

- `x8At_iff`: the 192 bytes of an `F192x8` are the limbs of eight elements, limb `c` of lane `l` at `vecO l c`;
- `prod8At_iff`: the 384 bytes of a `Prod8` are the double words of eight unreduced elements, a word of coefficient `c` of lane `l` at `prodO l c h`.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldE
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb coef half)

@[expose] public section

/-- The word `w` is at byte `o` of the object at `a`. -/
def WAt (d : DataMem) (a : BitVec 64) (o : Nat) (w : BitVec 64) : Prop := ∀ t < 8, d.get? (a + BitVec.ofNat 64 (o + t)) = some (byteOf w t)

/-- Where limb `c` of lane `l` of an `F192x8` is. -/
def vecO (l c : Nat) : Nat := 96 * (l / 4) + (32 * c + 8 * (l % 4))

/-- Where coefficient `c` of lane `l` of a `Prod8` is: its low word, or its high one. -/
def prodO (l c : Nat) (h : Bool) : Nat := 192 * (l / 4) + (96 * (l % 2) + (32 * c + 8 * (2 * (l % 4 / 2) + h.toNat)))

/-- The 192 bytes at `a` are the limbs of the elements `f`. -/
def VecW (d : DataMem) (a : BitVec 64) (f : Nat → F192) : Prop := ∀ l < 8, ∀ c < 3, WAt d a (vecO l c) (limb (f l) c)

/-- The 384 bytes at `a` are the words of the unreduced elements `u`. -/
def ProdW (d : DataMem) (a : BitVec 64) (u : Nat → F192Unreduced) : Prop := ∀ l < 8, ∀ c < 3, ∀ h, WAt d a (prodO l c h) (half h (coef (u l) c))

end

public section

variable {d : DataMem} {a : BitVec 64}

theorem WAt.word {o : Nat} {w : BitVec 64} (h : WAt d a o w) : word d (a + BitVec.ofNat 64 o) = w :=
  ProverAsm.Commit.X64.word_of_bytes fun t ht ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h t ht

theorem WAt.mapped {o : Nat} {w : BitVec 64} (h : WAt d a o w) : Mapped d (a + BitVec.ofNat 64 o) 8 := fun t ht ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h t ht]
  rfl

theorem WAt.of {o : Nat} {w : BitVec 64} (h : Mapped d (a + BitVec.ofNat 64 o) 8) (hw : _root_.NativeRustcX64.word d (a + BitVec.ofNat 64 o) = w) : WAt d a o w :=
  fun t ht ↦ by rw [BitVec.ofNat_add, ← BitVec.add_assoc, get?_of_word h ht, hw]

theorem WAt.off {o o' : Nat} {w : BitVec 64} : WAt d (off a o) o' w ↔ WAt d a (o + o') w := by
  unfold WAt
  simp only [Statement.Commit.off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

/-- Another memory with the same bytes. -/
theorem WAt.of_agree {d' : DataMem} {o : Nat} {w : BitVec 64} (h : WAt d a o w) (hd : ∀ t < 8, d'.get? (a + BitVec.ofNat 64 (o + t)) = d.get? (a + BitVec.ofNat 64 (o + t))) :
    WAt d' a o w := fun t ht ↦ (hd t ht).trans (h t ht)

private theorem getElem_regBytes (r : Fin 3 → BitVec 256) (k : Fin 3) {u : Nat} (hu : u < 32) :
    (regBytes r)[32 * k.val + u]? = (Int.toBytes 32 (r k).toNat)[u]? := by
  have h0 : ∀ v, (Int.toBytes 32 v).length = 32 := fun v ↦ Int.toBytes_length ..
  unfold regBytes
  fin_cases k
  · rw [List.append_assoc, List.getElem?_append_left (by rw [h0]; simpa using hu)]
    simp
  · rw [List.append_assoc, List.getElem?_append_right (by rw [h0]; simp), List.getElem?_append_left (by rw [h0, h0]; simpa using hu), h0]
    simp
  · rw [List.getElem?_append_right (by rw [List.length_append, h0, h0]; simp), List.length_append, h0, h0]
    congr 1
    simp

private theorem byte_lane (x : BitVec 256) {j t : Nat} (ht : t < 8) (hj : j < 4) : (Int.toBytes 32 x.toNat)[8 * j + t]? = some (byteOf (lane64 x j) t) := by
  rw [toBytes_getElem? 32 _ _ (by omega), byteOf_mod]
  have e : ((x.toNat : Int) / 2 ^ (8 * (8 * j + t)) % 256).toNat = x.toNat / 2 ^ (8 * (8 * j + t)) % 256 := by
    rw [← natCast_div_mod, Int.toNat_natCast]
  rw [e]
  unfold lane64
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, show 8 * (8 * j + t) = 64 * j + 8 * t by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize x.toNat / 2 ^ (64 * j) = y
  congr 2
  rw [show 64 = 8 * t + 8 * (8 - t) by omega, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact ⟨2 ^ (8 * (8 - t) - 8), by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega⟩

/-- **Three vector registers in memory, word by word.** -/
theorem regBytes_iff {r : Fin 3 → BitVec 256} : BytesAt d a (regBytes r) ↔ ∀ k : Fin 3, ∀ j < 4, WAt d a (32 * k.val + 8 * j) (lane64 (r k) j) := by
  constructor
  · intro h k j hj t ht
    have hi : 32 * k.val + (8 * j + t) < (regBytes r).length := by rw [regBytes_length]; omega
    rw [Nat.add_assoc, h _ hi, ← List.getElem?_eq_getElem hi, getElem_regBytes r k (by omega), byte_lane _ ht hj]
  · intro h i hi
    have hi' := hi
    rw [regBytes_length] at hi'
    have := h ⟨i / 32, by omega⟩ (i % 32 / 8) (by omega) (i % 8) (by omega)
    rw [← List.getElem?_eq_getElem hi]
    have e : i = 32 * (⟨i / 32, by omega⟩ : Fin 3).val + (8 * (i % 32 / 8) + i % 8) := by simp only; omega
    conv_rhs => rw [e, getElem_regBytes r _ (by omega), byte_lane _ (by omega) (by omega)]
    rw [← this]
    congr 3
    simp only
    omega

private theorem reg_of (f : Nat → BitVec 64) : ∃ x : BitVec 256, ∀ j < 4, lane64 x j = f j :=
  ⟨BitVec.ofLanes .W256 .W64 (fun i ↦ f i.val) (by decide), fun j hj ↦ lane64_ofLanes .W256 _ (by decide) (j := j) (by simp only [AvxWidth.bits]; omega)⟩

private theorem regs_of (f : Nat → Nat → BitVec 64) : ∃ r : Fin 3 → BitVec 256, ∀ k : Fin 3, ∀ j < 4, lane64 (r k) j = f k.val j := by
  have h := fun k : Fin 3 ↦ reg_of (f k.val)
  choose r hr using h
  exact ⟨r, hr⟩

private theorem x4At_iff {v : Fin 4 → E} : X4At d a v ↔ ∃ f : Nat → F192, (∀ i < 4, ∀ c < 3, WAt d a (32 * c + 8 * i) (limb (f i) c)) ∧ ∀ i : Fin 4, (f i.val).toE = v i := by
  unfold X4At
  constructor
  · rintro ⟨x, h, hv⟩
    rw [regBytes_iff] at h
    refine ⟨fun i ↦ ⟨lane64 (x.regs 0) i, lane64 (x.regs 1) i, lane64 (x.regs 2) i⟩, fun i hi c hc ↦ ?_, fun i ↦ (hv i).symm ▸ rfl⟩
    have := h ⟨c, hc⟩ i hi
    interval_cases c <;> exact this
  · rintro ⟨f, h, hv⟩
    obtain ⟨r, hr⟩ := regs_of fun c i ↦ limb (f i) c
    refine ⟨⟨r⟩, regBytes_iff.2 fun k j hj ↦ ?_, fun i ↦ ?_⟩
    · rw [hr k j hj]
      exact h j hj k.val k.isLt
    · rw [← hv i]
      show E.ofLimbs (K.ofBitVec (lane64 (r 0) i.val)) (K.ofBitVec (lane64 (r 1) i.val)) (K.ofBitVec (lane64 (r 2) i.val)) = _
      rw [hr 0 _ i.isLt, hr 1 _ i.isLt, hr 2 _ i.isLt]
      rfl

/-- **An `F192x8` in memory** is eight elements, limb by limb. -/
theorem x8At_iff {v : Nat → E} : X8At d a v ↔ ∃ f, VecW d a f ∧ ∀ l < 8, (f l).toE = v l := by
  unfold X8At
  rw [x4At_iff, x4At_iff]
  constructor
  · rintro ⟨⟨f, h1, h2⟩, g, h3, h4⟩
    refine ⟨fun l ↦ if l < 4 then f l else g (l - 4), fun l hl c hc ↦ ?_, fun l hl ↦ ?_⟩
    · by_cases h : l < 4
      · simp only [h, ite_true]
        have := h1 l h c hc
        unfold vecO
        rwa [show l / 4 = 0 by omega, show l % 4 = l by omega, Nat.mul_zero, Nat.zero_add]
      · simp only [h, ite_false]
        have := WAt.off.1 (h3 (l - 4) (by omega) c hc)
        unfold vecO
        rwa [show l / 4 = 1 by omega, show l % 4 = l - 4 by omega]
    · by_cases h : l < 4
      · simp only [h, ite_true]; exact h2 ⟨l, h⟩
      · simp only [h, ite_false]
        rw [h4 ⟨l - 4, by omega⟩]
        congr 1
        simp only
        omega
  · rintro ⟨f, h1, h2⟩
    refine ⟨⟨f, fun i hi c hc ↦ ?_, fun i ↦ h2 _ (by omega)⟩, fun i ↦ f (4 + i), fun i hi c hc ↦ WAt.off.2 ?_, fun i ↦ h2 _ (by omega)⟩
    · have := h1 i (by omega) c hc
      unfold vecO at this
      rwa [show i / 4 = 0 by omega, show i % 4 = i by omega, Nat.mul_zero, Nat.zero_add] at this
    · have := h1 (4 + i) (by omega) c hc
      unfold vecO at this
      rwa [show (4 + i) / 4 = 1 by omega, show (4 + i) % 4 = i by omega] at this

/-- A half of a `Prod8`. -/
private theorem bytesAt_append {xs ys : List UInt8} : BytesAt d a (xs ++ ys) ↔ BytesAt d a xs ∧ BytesAt d (off a xs.length) ys := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]
    · show d.get? (a + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 i) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (xs.length + i) (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
      congr 2
      omega
  · rintro ⟨h1, h2⟩ i hi
    rw [List.length_append] at hi
    by_cases h : i < xs.length
    · rw [h1 i h, List.getElem_append_left h]
    · have := h2 (i - xs.length) (by omega)
      change d.get? (a + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 (i - xs.length)) = _ at this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show xs.length + (i - xs.length) = i by omega] at this
      rw [this, List.getElem_append_right (by omega)]

private theorem prodBytes_iff {p : Prod8} : BytesAt d a (prodBytes p) ↔
    ∀ h : Fin 2, (∀ k : Fin 3, ∀ j < 4, WAt d a (192 * h.val + (32 * k.val + 8 * j)) (lane64 ((p.half h).even k) j)) ∧
      ∀ k : Fin 3, ∀ j < 4, WAt d a (192 * h.val + (96 + (32 * k.val + 8 * j))) (lane64 ((p.half h).odd k) j) := by
  have e : prodBytes p = (regBytes (p.half 0).even ++ regBytes (p.half 0).odd) ++ (regBytes (p.half 1).even ++ regBytes (p.half 1).odd) := by
    simp [prodBytes, List.finRange_succ]
  have o0 : off a 0 = a := by simp [off]
  rw [e, bytesAt_append, bytesAt_append, bytesAt_append, Fin.forall_fin_two]
  simp only [List.length_append, regBytes_length, regBytes_iff, WAt.off, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd]

theorem half_lane (x : BitVec 256) {j : Nat} (h : Bool) : half h (x.lane 128 j) = lane64 x (2 * j + h.toNat) := by
  rw [lane64_lane128, show (2 * j + h.toNat) / 2 = j by cases h <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega, show (2 * j + h.toNat) % 2 = h.toNat by cases h <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega]
  generalize x.lane 128 j = y
  cases h
  · show y.setWidth 64 = y.extractLsb' (64 * 0) 64
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat]
  · show (y >>> 64).setWidth 64 = y.extractLsb' (64 * 1) 64
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat]

/-- The coefficients of lane `l` of a `Prod8`. -/
private def coefs (p : Prod8) (l c : Nat) : BitVec 128 :=
  let k : Fin 3 := if c = 0 then 0 else if c = 1 then 1 else 2
  let m := p.half (if l / 4 = 0 then 0 else 1)
  (if l % 2 = 0 then m.even k else m.odd k).lane 128 (l % 4 / 2)

private theorem coef_mk (w : Nat → BitVec 128) {c : Nat} (hc : c < 3) : coef ⟨w 0, w 1, w 2⟩ c = w c := by interval_cases c <;> rfl

private theorem get_coefs (p : Prod8) (l : Fin 8) : p.get l = (F192Unreduced.reduce ⟨coefs p l 0, coefs p l 1, coefs p l 2⟩).toE := by
  rw [F192Unreduced.reduce_eq]
  fin_cases l <;> rfl

/-- **A `Prod8` in memory** is eight unreduced elements, word by word. -/
theorem prod8At_iff {v : Nat → E} : Prod8At d a v ↔ ∃ u, ProdW d a u ∧ ∀ l < 8, (u l).reduce.toE = v l := by
  unfold Prod8At
  constructor
  · rintro ⟨p, h, hv⟩
    rw [prodBytes_iff] at h
    refine ⟨fun l ↦ ⟨coefs p l 0, coefs p l 1, coefs p l 2⟩, fun l hl c hc b ↦ ?_, fun l hl ↦ (get_coefs p ⟨l, hl⟩).symm.trans (hv ⟨l, hl⟩)⟩
    have hb : b.toNat < 2 := by cases b <;> decide
    have h4 : 2 * (l % 4 / 2) + b.toNat < 4 := by omega
    obtain ⟨h1, h2⟩ := h ⟨l / 4, by omega⟩
    have hk : (if c = 0 then 0 else if c = 1 then 1 else 2 : Fin 3) = ⟨c, hc⟩ := by interval_cases c <;> rfl
    have hh : (if l / 4 = 0 then 0 else 1 : Fin 2) = ⟨l / 4, by omega⟩ := by
      apply Fin.ext
      split
      · simp only [Fin.val_zero]; omega
      · simp only [Fin.val_one]; omega
    rw [coef_mk (coefs p l) hc]
    unfold coefs prodO
    simp only [hk, hh]
    by_cases h0 : l % 2 = 0
    · simp only [h0, ite_true, Nat.mul_zero, Nat.zero_add, half_lane]
      exact h1 ⟨c, hc⟩ _ h4
    · simp only [half_lane, show l % 2 = 1 by omega, Nat.mul_one]
      exact h2 ⟨c, hc⟩ _ h4
  · rintro ⟨u, h, hv⟩
    have hr := fun (o : Nat) (g : Fin 2) ↦ regs_of fun c j ↦ half (j % 2 = 1) (coef (u (4 * g.val + (2 * (j / 2) + o))) c)
    choose r hr using hr
    refine ⟨⟨fun g ↦ ⟨r 0 g, r 1 g⟩⟩, prodBytes_iff.2 fun g ↦ ⟨fun k j hj ↦ ?_, fun k j hj ↦ ?_⟩, fun l ↦ ?_⟩
    · have := h (4 * g.val + (2 * (j / 2) + 0)) (by omega) k.val k.isLt (j % 2 = 1)
      rw [hr 0 g k j hj]
      unfold prodO at this
      rw [show (4 * g.val + (2 * (j / 2) + 0)) / 4 = g.val by omega, show (4 * g.val + (2 * (j / 2) + 0)) % 2 = 0 by omega,
        show (4 * g.val + (2 * (j / 2) + 0)) % 4 / 2 = j / 2 by omega, Nat.mul_zero, Nat.zero_add] at this
      have hb : 2 * (j / 2) + (decide (j % 2 = 1)).toNat = j := by by_cases h : j % 2 = 1 <;> simp [h] <;> omega
      rwa [hb] at this
    · have := h (4 * g.val + (2 * (j / 2) + 1)) (by omega) k.val k.isLt (j % 2 = 1)
      rw [hr 1 g k j hj]
      unfold prodO at this
      rw [show (4 * g.val + (2 * (j / 2) + 1)) / 4 = g.val by omega, show (4 * g.val + (2 * (j / 2) + 1)) % 2 = 1 by omega,
        show (4 * g.val + (2 * (j / 2) + 1)) % 4 / 2 = j / 2 by omega, Nat.mul_one] at this
      have hb : 2 * (j / 2) + (decide (j % 2 = 1)).toNat = j := by by_cases h : j % 2 = 1 <;> simp [h] <;> omega
      rwa [hb] at this
    · rw [get_coefs, ← hv l.val l.isLt]
      congr 2
      have whole : ∀ x y : BitVec 128, half false x = half false y → half true x = half true y → x = y := fun x y h1 h2 ↦ by
        have h1 := congrArg BitVec.toNat h1
        have h2 := congrArg BitVec.toNat h2
        simp only [half, Bool.false_eq_true, ite_false, ite_true, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1 h2
        apply BitVec.eq_of_toNat_eq
        have := x.isLt
        have := y.isLt
        omega
      have key : ∀ c < 3, coefs ⟨fun g ↦ ⟨r 0 g, r 1 g⟩⟩ l c = coef (u l) c := fun c hc ↦ by
        have hk : (if c = 0 then 0 else if c = 1 then 1 else 2 : Fin 3) = ⟨c, hc⟩ := by interval_cases c <;> rfl
        refine whole _ _ ?_ ?_ <;> unfold coefs <;> simp only [hk] <;> fin_cases l <;> simp only [Nat.reduceDiv, Nat.reduceMod, ite_true, ite_false,
          one_ne_zero, half_lane] <;> rw [hr _ _ ⟨c, hc⟩ _ (by decide)] <;> rfl
      rw [show u l = ⟨coef (u l) 0, coef (u l) 1, coef (u l) 2⟩ from rfl, key 0 (by decide), key 1 (by decide), key 2 (by decide)]

end

end ProverAsm.Bus.X64.Table
