module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutState
public import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
public import ProverAsm.Runtime.X64.GotSlots
public import ProverAsm.Bus.X64.ProductsInto.Facts
import ProverAsm.Heavy

/-!
# Elements of the field in memory and in a cut's ghosts (x86-64)

- `words_of`, `known_of`: eight known bytes are a word and the other way;
- `elem_ghost`: an element in memory whose words are ghosts is the ghosts' element; `elem_mem`: the other way;
- `ElemAt.congr`, `ElemsAt.congr`: an element in memory depends only on its bytes.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverAsm.FieldE (F192 F192.toE)
open ProverX64V3Clmul.KeccakGkr.RowsSums (inG byteOf_inj)
open LeanVM.Parameters

public section

theorem toF_toE (x : F192) : toF x.toE = x := rfl

theorem toF_inj {x y : E} (h : toF x = toF y) : x = y := congrArg F192.toE h

theorem words_of {d : DataMem} {a w : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf w i)) : WordAt d a 8 w.toNat :=
  wordAt_of_digits (by have := w.isLt; simpa using this) fun i hi ↦ by rw [h i hi, Sym.byteOf, Nat.pow_mul]

theorem known_of {d : DataMem} {a w : BitVec 64} (h : WordAt d a 8 w.toNat) {i : Nat} (hi : i < 8) : d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf w i) := by
  rw [h.get? hi, Sym.byteOf, Nat.pow_mul]

theorem word_ghost {d : DataMem} {a w v : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf w i)) (hv : WordAt d a 8 v.toNat) : w = v :=
  byteOf_inj fun i hi ↦ Option.some.inj ((h i hi).symm.trans (known_of hv hi))

/-- **An element in memory**: the bytes of its three words. -/
theorem elemAt_iff {d : DataMem} {p : BitVec 64} {x : E} :
    ElemAt d p x ↔ ∀ k < 3, ∀ i < 8, d.get? (p + BitVec.ofNat 64 (8 * k + i)) = some (Sym.byteOf (RowsSums.limb (toF x) k) i) := by
  have key : ∀ {a w : BitVec 64}, NativeRustcX64.KeccakF.WordAt d a w ↔ ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf w i) := fun {a w} ↦ by
    unfold NativeRustcX64.KeccakF.WordAt BytesAt
    constructor
    · intro h i hi
      have := h i (by simpa using hi)
      simpa using this
    · intro h i hi
      have hi' : i < 8 := by simpa using hi
      simpa using h i hi'
  unfold ElemAt ProverX64V3Clmul.Field.Powers.F192At
  rw [key, key, key]
  have e : ∀ (k i : Nat), p + BitVec.ofNat 64 (8 * k + i) = p + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 i := fun k i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  constructor
  · rintro ⟨h0, h1, h2⟩ k hk i hi
    rw [e]
    interval_cases k
    · rw [show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero p]; exact h0 i hi
    · exact h1 i hi
    · exact h2 i hi
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have := h 0 (by decide) i hi
      rw [e, show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero p] at this
      exact this
    · have := h 1 (by decide) i hi
      rw [e] at this
      exact this
    · have := h 2 (by decide) i hi
      rw [e] at this
      exact this

theorem ElemAt.congr {d d' : DataMem} {p : BitVec 64} {x : E} (h : ElemAt d p x) (he : ∀ i < 24, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : ElemAt d' p x :=
  elemAt_iff.mpr fun k hk i hi ↦ (he _ (by omega)).trans (elemAt_iff.mp h k hk i hi)

theorem ElemAt.unique {d : DataMem} {p : BitVec 64} {x y : E} (h : ElemAt d p x) (h' : ElemAt d p y) : x = y := by
  have e : ∀ k < 3, RowsSums.limb (toF x) k = RowsSums.limb (toF y) k := fun k hk ↦
    byteOf_inj fun i hi ↦ Option.some.inj ((elemAt_iff.mp h k hk i hi).symm.trans (elemAt_iff.mp h' k hk i hi))
  refine toF_inj ?_
  have e0 := e 0 (by decide); have e1 := e 1 (by decide); have e2 := e 2 (by decide)
  generalize toF x = a at *; generalize toF y = b at *
  obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b
  exact _root_.congr (_root_.congr (congrArg F192.mk e0) e1) e2

/-- **The ghosts of an element's words are its limbs.** -/
theorem elem_ghost {d : DataMem} {p : BitVec 64} {x : E} {g : Nat → BitVec 64} {i : Nat} (h : ElemAt d p x)
    (hk : ∀ k < 3, ∀ o < 8, d.get? (p + BitVec.ofNat 64 (8 * k + o)) = some (Sym.byteOf (g (100 + 3 * i + k)) o)) : inG g i = toF x := by
  have e : ∀ k < 3, g (100 + 3 * i + k) = RowsSums.limb (toF x) k := fun k hq ↦
    byteOf_inj fun o ho ↦ Option.some.inj ((hk k hq o ho).symm.trans (elemAt_iff.mp h k hq o ho))
  unfold inG
  rw [show 101 + 3 * i = 100 + 3 * i + 1 by omega, show 102 + 3 * i = 100 + 3 * i + 2 by omega]
  exact congr (congr (congrArg F192.mk (e 0 (by decide))) (e 1 (by decide))) (e 2 (by decide))

/-- **An element in memory by its words.** -/
theorem elem_mem {d : DataMem} {p : BitVec 64} {y : F192} {w : Nat → BitVec 64} (hw : ∀ k < 3, w k = RowsSums.limb y k)
    (hk : ∀ k < 3, ∀ o < 8, d.get? (p + BitVec.ofNat 64 (8 * k + o)) = some (Sym.byteOf (w k) o)) : ElemAt d p y.toE :=
  elemAt_iff.mpr fun k hk' o ho ↦ by rw [hk k hk' o ho, hw k hk']; rfl

theorem ElemsAt.congr {d d' : DataMem} {p : BitVec 64} {n : Nat} {f : Nat → E} (h : ElemsAt d p n f) (he : ∀ i < 24 * n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    ElemsAt d' p n f := fun i hi ↦ ElemAt.congr (h i hi) fun j hj ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact he _ (by omega)

/-- **An element in memory**, by its bytes. -/
theorem elemAt_bytes {d : DataMem} {p : BitVec 64} {x : E} : ElemAt d p x ↔ BytesAt d p x.toBytes := by
  have e : ∀ k < 3, ∀ i < 8, x.toBytes[8 * k + i]? = some (Sym.byteOf (RowsSums.limb (toF x) k) i) := fun k hk i hi ↦ by
    rw [ProverAsm.Bus.X64.ProductsInto.E.toBytes_getElem? x hk hi]
    congr 2
    interval_cases k <;> rfl
  have hl := ProverAsm.Bus.X64.ProductsInto.E.toBytes_length x
  rw [elemAt_iff]
  constructor
  · intro h i hi
    have hi' : i < 24 := by rw [← hl]; exact hi
    have h1 := h (i / 8) (by omega) (i % 8) (by omega)
    have h2 := e (i / 8) (by omega) (i % 8) (by omega)
    rw [Nat.div_add_mod] at h1 h2
    rw [h1, ← h2]
    exact List.getElem?_eq_getElem hi
  · intro h k hk i hi
    rw [h (8 * k + i) (by rw [hl]; omega), ← e k hk i hi]
    exact (List.getElem?_eq_getElem _).symm

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows
