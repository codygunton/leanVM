module

public import Elf.X64.Linear

/-!
# Relative words within `2^31`

A relative jump table holds, for each target, the target's address minus the table's, truncated to 32 bits
(`RelroItem.rel32`), and the code reads it back sign-extended (`movslq`). That gives the offset only when it is
within `2^31`. `verifyX64ElfBytes` compares the 32-bit words and does not bound the offsets, so the bound is a
check of its own on the layout:

- `X64ElfLayout.lowOk`: every code function, read-only table and relocated table of the layout is below `2^31`;
- `X64ElfLayout.rel32_near`: on the host of such a layout, the sign extension of a relative word is the whole
  offset, for a table of `relroSecs` and a target that the code or the read-only tables define;
- `X64ElfLayout.relroPlaceOk`: every relocated table of the layout is off the address `0` and aligned;
  `X64ElfLayout.relro_place`: so is its label on the host of such a layout below `2^31`.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64

@[expose] public section

/-- A word within `2^31` of zero, either side, is the sign extension of its low 32 bits. -/
theorem signExtend_low32 {x : BitVec 64} (h : x.toNat < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ x.toNat) :
    (x.setWidth 32).signExtend 64 = x := by
  have hx := x.isLt
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod,
    Int.bmod_def, Int.bmod_def]
  split <;> split <;> omega

/-- The offset between two addresses below `2^31`. -/
theorem signExtend_sub_low32 {a b : BitVec 64} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    ((a - b).setWidth 32).signExtend 64 = a - b := by
  apply signExtend_low32
  rw [BitVec.toNat_sub]
  omega

/-- **Every code function, read-only table and relocated table of the layout is below `2^31`** (each function
with its last byte). -/
def X64ElfLayout.lowOk (spec : X64ElfSpec) (lay : X64ElfLayout) : Bool :=
  ((List.range spec.codeFns.length).all fun i =>
    decide (lay.codeAddrs.getD i 0 + codeOffset (spec.codeFns.getD i ("", [])).2
      (lay.instrSizes.getD i []) (spec.codeFns.getD i ("", [])).2.length < 2 ^ 31)) &&
  (lay.rodataAddrs.all fun a => decide (a < 2 ^ 31)) &&
  lay.relroAddrs.all fun a => decide (a < 2 ^ 31)

theorem codeOffset_mono (prog : Program) (szs : List Nat) {j k : Nat} (h : j ≤ k) :
    codeOffset prog szs j ≤ codeOffset prog szs k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold codeOffset
  rw [List.take_add, List.sum_append]
  exact Nat.le_add_right _ _

theorem toNat_ofNat_low {n : Nat} (h : n < 2 ^ 31) : (Int64.ofNat n).toBitVec.toNat < 2 ^ 31 := by
  rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  omega

theorem getD_low {as : List Nat} (h : ∀ a ∈ as, a < 2 ^ 31) (j : Nat) : as.getD j 0 < 2 ^ 31 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : as[j]? with
  | none => decide
  | some a => exact h a (List.mem_of_getElem? e)

/-- **Every relocated table of the layout is off the address `0` and a multiple of its label's `align`.** -/
def X64ElfLayout.relroPlaceOk (spec : X64ElfSpec) (align : _root_.Label → Nat) (lay : X64ElfLayout) : Bool :=
  (List.range spec.relroSecs.length).all fun j =>
    decide (0 < lay.relroAddrs.getD j 0 ∧ lay.relroAddrs.getD j 0 % align (spec.relroSecs.getD j ("", [])).1 = 0)

/-- **A relocated table's label is off the address `0` and aligned** on the host of a layout that passes
`relroPlaceOk`. -/
theorem X64ElfLayout.relro_place (spec : X64ElfSpec) (align : _root_.Label → Nat) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) (hlow : lay.lowOk spec = true)
    (hpl : lay.relroPlaceOk spec align = true) {j : Nat} (hj : j < spec.relroSecs.length) :
    letI : Host := mkX64Host spec lay hst
    0 < (label! spec.relroSecs[j].1).toBitVec.toNat ∧
      (label! spec.relroSecs[j].1).toBitVec.toNat % align spec.relroSecs[j].1 = 0 := by
  letI : Host := mkX64Host spec lay hst
  simp only [X64ElfLayout.lowOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlow
  have hlt := getD_low hlow.2 j
  have h := of_decide_eq_true (List.all_eq_true.mp hpl j (List.mem_range.mpr hj))
  rw [show spec.relroSecs.getD j ("", []) = spec.relroSecs[j] by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]] at h
  have e : (Int64.ofNat (lay.relroAddrs.getD j 0)).toBitVec.toNat = lay.relroAddrs.getD j 0 := by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))
  rw [X64ElfLayout.structuralOk_relro spec lay hst j hj, e]
  exact h

/-- A label of a code function is below `2^31`. -/
theorem X64ElfLayout.lowOk_code (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) (hlow : lay.lowOk spec = true) {f : String × Program}
    (hf : f ∈ spec.codeFns) {l : _root_.Label} (hl : Kraken.Directive.label l ∈ f.2) :
    letI : Host := mkX64Host spec lay hst
    (label! l).toBitVec.toNat < 2 ^ 31 := by
  letI : Host := mkX64Host spec lay hst
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨d, hd, hdl⟩ := List.mem_iff_getElem.mp hl
  simp only [X64ElfLayout.lowOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hlow
  have hend := hlow.1.1 i hi
  rw [show spec.codeFns.getD i ("", []) = spec.codeFns[i] by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]] at hend
  obtain ⟨k, ⟨_, hlab⟩, haddr⟩ := X64ElfLayout.structuralOk_addrOf spec lay hst hi
  have hfirst := hlab d hd
  rw [hdl] at hfirst
  rw [label_eq_addrOf hfirst, haddr d (Nat.le_of_lt hd)]
  exact toNat_ofNat_low (Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (codeOffset_mono _ _ (Nat.le_of_lt hd)) _) hend)

/-- **A relative word of an accepted layout below `2^31`, sign-extended, is the whole offset**: for table `j`
of `spec.relroSecs` and a target `l` that a code function or a read-only table defines. -/
theorem X64ElfLayout.rel32_near (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) (hlow : lay.lowOk spec = true) {j : Nat}
    (hj : j < spec.relroSecs.length) {l : _root_.Label}
    (hl : (∃ f ∈ spec.codeFns, Kraken.Directive.label l ∈ f.2) ∨ ∃ r ∈ spec.rodataSecs, r.1 = l) :
    letI : Host := mkX64Host spec lay hst
    (((label! l).toBitVec - (label! spec.relroSecs[j].1).toBitVec).setWidth 32).signExtend 64 =
      (label! l).toBitVec - (label! spec.relroSecs[j].1).toBitVec := by
  letI : Host := mkX64Host spec lay hst
  have hlow' := hlow
  simp only [X64ElfLayout.lowOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlow'
  refine signExtend_sub_low32 ?_ ?_
  · rcases hl with ⟨f, hf, hl⟩ | ⟨r, hr, rfl⟩
    · exact X64ElfLayout.lowOk_code spec lay hst hlow hf hl
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      rw [(X64ElfLayout.structuralOk_layout spec lay hst).2.1 i hi]
      exact toNat_ofNat_low (getD_low hlow'.1.2 i)
  · rw [X64ElfLayout.structuralOk_relro spec lay hst j hj]
    exact toNat_ofNat_low (getD_low hlow'.2 j)

end

end NativeRustcX64.BinaryBridge
