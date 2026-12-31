module

public import ProverAsm.Runtime.X64.LoadedFile
import ProverAsm.Heavy

/-!
# Where the link puts the relocated tables and the statics, on main's names

The frozen text `LinkedPlaces` (`LinkedPlaces-1r4.patch`) speaks of `proverRelro`, `proverData` and `RelroItem`, which main does not have: main's lists of the pinned prover's objects are the `Image`s (`proveImageAll`, `execOnly`).
`LinkedPlacesOf Is` is its four fields on them, word for word where main has the name: the jump tables are `Image.jumps` (a table with its targets in order, so its size is `4 * targets`), a relocated word of a vtable is `Image.slots`, the statics are `Image.statics`.

- `near`: each target of a jump table is within `2 ^ 31` bytes of its table, sign-extended (`movslq`);
- `placed`: each such table is off the address `0`, at a multiple of `tableAlign`, and ends below `2 ^ 64`; for a table of `slots` the end is that of its last relocated word, a lower bound of its size;
- `apart`: two jump tables of different labels share no byte;
- `statics`: each static is off the address `0`.

`linkedPlaces_of_tests`: the Boolean tests `placesOk` on the addresses `adr` of a layout give them in the host of that layout.
-/

namespace ProverAsm.P02CertSrc

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (tableAlign)

@[expose] public section

/-- The jump tables, the relocated words of tables, and the statics, of some images. -/
def jumpsOf (Is : List Image) : List (Label × List Label) := Is.flatMap (·.jumps)
def slotsOf (Is : List Image) : List (Label × Nat × Label) := Is.flatMap (·.slots)
def staticsOf (Is : List Image) : List (Label × Nat) := Is.flatMap (·.statics)

/-- **`LinkedPlaces` of the frozen text, for the objects of the images `Is`.** -/
structure LinkedPlacesOf [Kraken.Labels] (Is : List Image) : Prop where
  near : ∀ j ∈ jumpsOf Is, ∀ l ∈ j.2,
    (((addrOf l - addrOf j.1).setWidth 32).signExtend 64 = addrOf l - addrOf j.1)
  placed : (∀ j ∈ jumpsOf Is, 0 < (addrOf j.1).toNat ∧ (addrOf j.1).toNat % tableAlign j.1 = 0 ∧
      (addrOf j.1).toNat + 4 * j.2.length < 2 ^ 64) ∧
    ∀ s ∈ slotsOf Is, 0 < (addrOf s.1).toNat ∧ (addrOf s.1).toNat % tableAlign s.1 = 0 ∧ (addrOf s.1).toNat + (s.2.1 + 8) < 2 ^ 64
  apart : ∀ j ∈ jumpsOf Is, ∀ j' ∈ jumpsOf Is, j.1 ≠ j'.1 → Apart (addrOf j.1) (4 * j.2.length) (addrOf j'.1) (4 * j'.2.length)
  statics : ∀ s ∈ staticsOf Is, 0 < (addrOf s.1).toNat

/-- P.02/P.03, as in the frozen text: the 32-byte `vmovdqa` constant lookup of `isa::keccak::place_value`. -/
def ExecutePlaceValueAligned [Kraken.Labels] (bias : Nat) : Prop :=
  (bias + (addrOf ".LCPI195_0").toNat) % 32 = 0

/-- The checked `proverData` static of `bounded_dlog`'s `TABLE`, as in the frozen text. -/
abbrev ExecuteTableLabel : Label :=
  "_RNvNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints12bounded_dlog5TABLE"

/-- The base alignment consumed by the executor and the aligned, nonwrapping extent of the atomic `Once` word, as in the frozen text. -/
def ExecuteTableAligned [Kraken.Labels] (bias : Nat) : Prop :=
  let base := bias + (addrOf ExecuteTableLabel).toNat
  base % 8 = 0 ∧ (base + 656) % 8 = 0 ∧ base + 664 ≤ 2 ^ 64

/-- The tests on the addresses `adr`. -/
def nearK (adr : Label → Option Nat) (j : Label × List Label) : Bool :=
  match adr j.1 with
  | some a => j.2.all fun l ↦ match adr l with
    | some t => Nat.blt ((t + 2 ^ 64 - a) % 2 ^ 64) (2 ^ 31) || Nat.ble (2 ^ 64 - 2 ^ 31) ((t + 2 ^ 64 - a) % 2 ^ 64)
    | none => false
  | none => false

def placedK (adr : Label → Option Nat) (l : Label) (n : Nat) : Bool :=
  match adr l with
  | some a => Nat.blt 0 a && Nat.beq (a % tableAlign l) 0 && Nat.blt (a + n) (2 ^ 64)
  | none => false

def apartK (adr : Label → Option Nat) (j j' : Label × List Label) : Bool :=
  j.1 == j'.1 || match adr j.1, adr j'.1 with
    | some a, some a' => Nat.ble (a + 4 * j.2.length) a' || Nat.ble (a' + 4 * j'.2.length) a
    | _, _ => false

def staticK (adr : Label → Option Nat) (s : Label × Nat) : Bool :=
  match adr s.1 with
  | some a => Nat.blt 0 a
  | none => false

/-- **The four tests** on the images `Is`. -/
def placesOk (adr : Label → Option Nat) (Is : List Image) : Bool :=
  (jumpsOf Is).all (nearK adr) && (jumpsOf Is).all (fun j ↦ placedK adr j.1 (4 * j.2.length)) &&
    (slotsOf Is).all (fun s ↦ placedK adr s.1 (s.2.1 + 8)) && (jumpsOf Is).all (fun j ↦ (jumpsOf Is).all (apartK adr j)) &&
    (staticsOf Is).all (staticK adr)

private theorem signExt_core (d : BitVec 64) (h : d.toNat < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ d.toNat) :
    (d.setWidth 32).signExtend 64 = d := by
  apply BitVec.eq_of_toNat_eq
  have e : (d.setWidth 32).toNat = d.toNat % 2 ^ 32 := BitVec.toNat_setWidth ..
  have hd := d.isLt
  unfold BitVec.signExtend
  rw [BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond, e]
  split <;> omega

/-- The two alignments of the execution proof line. -/
def execK (adr : Label → Option Nat) : Bool :=
  match adr ".LCPI195_0", adr ExecuteTableLabel with
  | some a, some b => Nat.beq (a % 32) 0 && Nat.beq (b % 8) 0 && Nat.beq ((b + 656) % 8) 0 && Nat.ble (b + 664) (2 ^ 64)
  | _, _ => false

variable [Kraken.Labels]

theorem execute_of_tests {adr : Label → Option Nat} (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a) (h : execK adr = true) :
    ExecutePlaceValueAligned 0 ∧ ExecuteTableAligned 0 := by
  unfold execK at h
  split at h
  · next a b ha hb =>
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    unfold ExecutePlaceValueAligned ExecuteTableAligned
    rw [hadr _ _ ha, hadr _ _ hb]
    simp only [Nat.zero_add]
    omega
  · cases h

theorem linkedPlaces_of_tests {adr : Label → Option Nat} (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a) {Is : List Image}
    (h : placesOk adr Is = true) : LinkedPlacesOf Is := by
  simp only [placesOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun j hj l hl ↦ ?_, ⟨fun j hj ↦ ?_, fun s hs ↦ ?_⟩, fun j hj j' hj' hne ↦ ?_, fun s hs ↦ ?_⟩
  · have := List.all_eq_true.mp h1 j hj
    unfold nearK at this
    split at this
    · next a ha =>
      have := List.all_eq_true.mp this l hl
      split at this
      · next t ht =>
        have ea := hadr _ _ ha
        have et := hadr _ _ ht
        apply signExt_core
        rw [BitVec.toNat_sub]
        simp only [Nat.blt_eq, Nat.ble_eq, Bool.or_eq_true] at this
        omega
      · cases this
    · cases this
  · have := List.all_eq_true.mp h2 j hj
    unfold placedK at this
    split at this
    · next a ha =>
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this
      rw [hadr _ _ ha]
      exact ⟨this.1.1, this.1.2, this.2⟩
    · cases this
  · have := List.all_eq_true.mp h3 s hs
    unfold placedK at this
    split at this
    · next a ha =>
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this
      rw [hadr _ _ ha]
      exact ⟨this.1.1, this.1.2, this.2⟩
    · cases this
  · have := List.all_eq_true.mp (List.all_eq_true.mp h4 j hj) j' hj'
    unfold apartK at this
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with e | this
    · exact absurd e hne
    · split at this
      · next a a' ha ha' =>
        simp only [Bool.or_eq_true, Nat.ble_eq] at this
        unfold Apart
        rw [hadr _ _ ha, hadr _ _ ha']
        exact this
      · cases this
  · have := List.all_eq_true.mp h5 s hs
    unfold staticK at this
    split at this
    · next a ha =>
      rw [hadr _ _ ha]
      exact Nat.blt_eq.mp this
    · cases this

end

#guard_axioms linkedPlaces_of_tests
#guard_axioms execute_of_tests

end ProverAsm.P02CertSrc
