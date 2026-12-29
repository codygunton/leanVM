module

public import Bridge.Elf.X64.BinaryBridge

/-!
# The alignment of a layout's read-only tables

`verifyX64ElfBytes` compares the read-only tables' bytes and not their alignment, so the alignment is a check of
its own on the layout:

- `X64ElfLayout.alignOk`: each read-only table's address is a multiple of the alignment `align` gives its label;
- `X64ElfLayout.rodata_aligned`: on the host of such a layout, so is each table's label's address.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustcX64

@[expose] public section

/-- **Each read-only table's address in the layout is a multiple of its alignment** `align`. -/
def X64ElfLayout.alignOk (align : _root_.Label → Nat) (spec : X64ElfSpec) (lay : X64ElfLayout) : Bool :=
  (spec.rodataSecs.zip lay.rodataAddrs).all fun t => decide (t.2 % align t.1.1 = 0)

/-- An address's residue modulo a divisor of `2^64` is the number's. -/
theorem toNat_ofNat_mod {n : Nat} (hn : n ∣ 2 ^ 64) (a : Nat) :
    (Int64.ofNat a).toBitVec.toNat % n = a % n := by
  rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hn]

theorem X64ElfLayout.alignOk_getD {align : _root_.Label → Nat} {spec : X64ElfSpec} {lay : X64ElfLayout}
    (h : lay.alignOk align spec = true) {j : Nat} (hj : j < spec.rodataSecs.length) :
    lay.rodataAddrs.getD j 0 % align spec.rodataSecs[j].1 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : lay.rodataAddrs[j]? with
  | none => exact Nat.zero_mod _
  | some a =>
    have hz : (spec.rodataSecs.zip lay.rodataAddrs)[j]? = some (spec.rodataSecs[j], a) :=
      List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hj, e⟩
    exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_of_getElem? hz))

/-- **The label of each read-only table is aligned** on the host of a structurally checked layout that meets
`alignOk`, for alignments that divide `2^64`. -/
theorem X64ElfLayout.rodata_aligned (align : _root_.Label → Nat) (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) (h : lay.alignOk align spec = true) {j : Nat}
    (hj : j < spec.rodataSecs.length) (hd : align spec.rodataSecs[j].1 ∣ 2 ^ 64) :
    letI : Host := mkX64Host spec lay hst
    (label! spec.rodataSecs[j].1).toBitVec.toNat % align spec.rodataSecs[j].1 = 0 := by
  letI : Host := mkX64Host spec lay hst
  rw [(X64ElfLayout.structuralOk_layout spec lay hst).2.1 j hj, toNat_ofNat_mod hd]
  exact X64ElfLayout.alignOk_getD h hj

end

end NativeRustcX64.BinaryBridge
