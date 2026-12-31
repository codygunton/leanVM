module

public import ProverAsm.P02CertSrc.PinnedRelro
import ProverAsm.Heavy

/-!
# `LinkedPlaces` of the frozen text, on numbers

The four fields of `LinkedPlaces` (`docs/ai/prover-fv/drafts/proof-b/LinkedPlaces/LinkedPlaces-1r4.patch`) on the tables `pinnedRelro` (the held `proverRelro`) and `pinnedData` (the held `proverData`), for the addresses `A` of a layout, in numbers:
`near` (the sign-extended low 32 bits of the distance of a target from its table are the distance), `placed` (off 0, a multiple of the alignment, ends below `2 ^ 64`), `apart` (two tables of different labels share no byte), `statics` (off 0).

The alignment is the OLD `tableAlign` (`formal/Bridge/ProverAsm/Statement/Tables.lean` of the held tree `e584b425c5`, ported word for word as `tableAlignOld`): it has 8 for ten relocated tables where main has 1.
`placesNat_of_tests`: the Boolean tests `placesNatK` give them.
-/

namespace ProverAsm.P02CertSrc

@[expose] public section

/-- The held `tableAlign` (held tree `e584b425c5`, `Statement/Tables.lean`), word for word. -/
def tableAlignOld (l : Label) : Nat :=
  if l ∈ [".LCPI202_0", ".LCPI202_1", ".LCPI202_2", ".LCPI203_0", ".LCPI203_1", ".LCPI638_0", ".LCPI648_2",
      ".LCPI660_2", ".LCPI384_0", ".LCPI384_1", ".LCPI384_3", ".LCPI384_5", ".LCPI384_7", ".LCPI336_0",
      ".LCPI336_6", ".LCPI308_0",
      ".LCPI1167_0", ".LCPI311_0", ".LCPI355_0", ".LCPI356_0", ".LCPI357_0", ".LCPI358_0", ".LCPI382_1",
      ".LCPI394_0", ".LCPI396_0", ".LCPI398_0", ".LCPI398_1", ".LCPI398_2", ".LCPI398_3", ".LCPI400_1", ".LCPI402_0",
      ".LCPI404_0", ".LCPI758_0", ".LCPI759_0",
      ".LCPI615_0", ".LCPI615_1", ".LCPI615_2", ".LCPI615_3", ".LCPI615_4", ".LCPI615_5", ".LCPI615_6",
      ".LCPI615_7", ".LCPI615_8", ".LCPI615_9", ".LCPI615_10", ".LCPI615_11", ".LCPI615_12", ".LCPI635_0",
      ".LCPI636_0", ".LCPI637_0",
      ".LCPI664_1", ".LCPI664_2", ".LCPI664_3", ".LCPI664_4", ".LCPI664_5", ".LCPI664_6", ".LCPI664_7",
      ".LCPI664_8", ".LCPI668_0", ".LCPI669_0", ".LCPI685_0", ".LCPI688_0", ".LCPI688_6", ".LCPI690_0",
      ".LCPI695_0", ".LCPI720_0", ".LCPI723_0", ".LCPI731_0",
      ".LCPI256_0", ".LCPI256_1", ".LCPI256_2", ".LCPI256_3", ".LCPI256_4", ".LCPI256_5", ".LCPI256_6",
      ".LCPI256_7", ".LCPI207_4", ".LCPI209_4", ".LCPI213_4", ".LCPI214_4", ".LCPI420_0", ".LCPI420_1",
      ".LCPI418_0", ".LCPI418_1", ".LCPI418_2", ".LCPI418_3", ".LCPI418_4", ".LCPI418_5", ".LCPI1181_0",
      ".LCPI1182_0", ".LCPI1184_0", ".LCPI1187_0", ".LCPI1188_0", ".LCPI1191_0", ".LCPI1194_0",
      ".LCPI1189_0", ".LCPI1189_1", ".LCPI1189_2", ".LCPI1189_3", ".LCPI1189_4", ".LCPI1189_5", ".LCPI1189_6",
      ".LCPI1189_7", ".LCPI1189_8", ".LCPI1189_9", ".LCPI1189_10", ".LCPI1189_11",
      ".LCPI1172_0", ".LCPI1172_1", ".LCPI1172_2", ".LCPI1172_3", ".LCPI1172_4", ".LCPI1172_5", ".LCPI1172_6",
      ".LCPI1172_7", ".LCPI1172_8", ".LCPI1172_9", ".LCPI1172_10", ".LCPI1172_11", ".LCPI1172_12", ".LCPI1172_13",
      ".LCPI1172_14", ".LCPI1172_15", ".LCPI1172_16", ".LCPI1172_17", ".LCPI1172_18", ".LCPI1172_19",
      ".LCPI1172_20", ".LCPI1172_21", ".LCPI1172_22",
      ".LCPI327_2", ".LCPI469_0", ".LCPI228_0", ".LCPI228_22", ".LCPI228_23", ".LCPI1159_8", ".LCPI195_0",
      ".LCPI205_0", ".LCPI206_4", ".LCPI231_2", ".LCPI231_3", ".LCPI231_4", ".LCPI231_5", ".LCPI231_7",
      ".LCPI231_8", ".LCPI231_9", ".LCPI231_10", ".LCPI231_12", ".LCPI231_13", ".LCPI231_14", ".LCPI231_15",
      ".LCPI231_18", ".LCPI231_19", ".LCPI231_24", ".LCPI236_1", ".LCPI236_2", ".LCPI236_3", ".LCPI236_4",
      ".LCPI236_6", ".LCPI236_7", ".LCPI236_8", ".LCPI236_9", ".LCPI236_11", ".LCPI236_12", ".LCPI236_13",
      ".LCPI236_14", ".LCPI240_0", ".LCPI240_1", ".LCPI240_2", ".LCPI240_3", ".LCPI240_4", ".LCPI240_5",
      ".LCPI240_6", ".LCPI240_7", ".LCPI240_8", ".LCPI240_9", ".LCPI240_10", ".LCPI240_11", ".LCPI325_5",
      ".LCPI325_6", ".LCPI325_7", ".LCPI584_9", ".LCPI593_1"] then 32
  else if l ∈ [".LCPI1155_1", ".LCPI1155_2", ".LCPI1155_3", ".LCPI1161_0", ".LCPI648_0", ".LCPI648_1", ".LCPI660_0", ".LCPI660_1", ".LCPI384_2", ".LCPI384_6",
      ".LCPI336_5",
      ".LCPI332_1", ".LCPI332_6", ".LCPI382_0", ".LCPI382_2", ".LCPI383_0", ".LCPI385_0", ".LCPI386_0", ".LCPI747_0",
      ".LCPI751_0", ".LCPI756_0", ".LCPI758_1", ".LCPI761_0", ".LCPI763_1",
      ".LCPI615_15",
      ".LCPI114_0", ".LCPI656_0", ".LCPI664_0", ".LCPI667_0", ".LCPI668_1", ".LCPI670_0", ".LCPI672_0",
      ".LCPI677_0", ".LCPI685_8", ".LCPI686_0", ".LCPI687_0", ".LCPI690_1", ".LCPI693_0", ".LCPI720_1",
      ".LCPI723_1", ".LCPI764_1",
      ".LCPI223_0", ".LCPI227_0", ".LCPI253_0", ".LCPI254_0", ".LCPI259_0", ".LCPI325_0",
      ".LCPI420_3", ".LCPI420_4", ".LCPI420_5", ".LCPI426_0",
      ".LCPI327_5", ".LCPI228_3", ".LCPI1159_0", ".LCPI1159_1", ".LCPI1159_2", ".LCPI1159_3", ".LCPI1159_4",
      ".LCPI334_0", ".LCPI485_0", ".LCPI485_1", ".LCPI485_2",
      ".LCPI276_0", ".LCPI480_0", ".LCPI484_0", ".LCPI484_1", ".LCPI498_0", ".LCPI502_0", ".LCPI502_1", ".LCPI502_2",
      ".LCPI520_0", ".LCPI540_0", ".LCPI546_0", ".LCPI551_0", ".Lanon.607ba1a7bd7acfc380732952602b524f.14",
      ".LCPI5_0", ".LCPI18_0", ".LCPI22_0", ".LCPI220_0", ".LCPI231_17", ".LCPI241_0", ".LCPI273_0",
      ".LCPI275_0", ".LCPI277_0", ".LCPI278_0", ".LCPI325_2", ".LCPI325_8", ".LCPI475_0", ".LCPI475_6",
      ".LCPI487_0", ".LCPI505_0", ".LCPI520_1", ".LCPI522_0", ".LCPI530_0", ".LCPI531_0", ".LCPI545_0",
      ".LCPI557_0", ".LCPI572_0", ".LCPI584_0", ".LCPI584_1", ".LCPI584_3", ".LCPI584_4", ".LCPI584_5",
      ".LCPI584_17", ".LCPI739_0", ".LCPI740_0", ".LCPI765_0", ".LCPI766_0",
      ".LCPI55_0", ".LCPI66_0", ".LCPI859_0", ".LCPI1071_0", ".LCPI1110_0", ".LCPI1117_0", ".LCPI1125_0"] then 16
  else if l ∈ [".Lanon.d74135bdccc798679365a46b1d65ca28.4", ".Lanon.d74135bdccc798679365a46b1d65ca28.54",
      ".Lanon.d74135bdccc798679365a46b1d65ca28.74", ".Lanon.d74135bdccc798679365a46b1d65ca28.446",
      ".LCPI1167_1", ".LCPI1167_2", ".LCPI1167_3", ".LCPI1167_4",
      ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.283", ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.236",
      ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.266", ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.224",
      ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.249", ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.253"] then 8 else 1


/-- The bytes of the items of a table. -/
def PItem.total (t : List PItem) : Nat := (t.map PItem.size).sum

/-- **The four fields of the frozen `LinkedPlaces`, in numbers**, for the addresses `A` of the layout. -/
structure PlacesNat (A : Label → Option Nat) (relro data : List (Label × List PItem)) : Prop where
  near : ∀ t ∈ relro, ∀ l, PItem.rel32 l ∈ t.2 → ∃ a b, A l = some a ∧ A t.1 = some b ∧
    ((a + 2 ^ 64 - b) % 2 ^ 64 < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ (a + 2 ^ 64 - b) % 2 ^ 64)
  placed : ∀ t ∈ relro, ∃ a, A t.1 = some a ∧ 0 < a ∧ a % tableAlignOld t.1 = 0 ∧ a + PItem.total t.2 < 2 ^ 64
  apart : ∀ t ∈ relro, ∀ t' ∈ relro, t.1 ≠ t'.1 → ∃ a a', A t.1 = some a ∧ A t'.1 = some a' ∧
    (a + PItem.total t.2 ≤ a' ∨ a' + PItem.total t'.2 ≤ a)
  statics : ∀ t ∈ data, ∃ a, A t.1 = some a ∧ 0 < a

/-- The rows: label, address, bytes. -/
def placeRows (A : Label → Option Nat) (ts : List (Label × List PItem)) : List (Label × Option Nat × Nat) :=
  ts.map fun t ↦ (t.1, A t.1, PItem.total t.2)

def nearK (A : Label → Option Nat) (t : Label × List PItem) : Bool :=
  (t.2.all fun
    | .rel32 l => match A l, A t.1 with
      | some a, some b => Nat.blt ((a + 2 ^ 64 - b) % 2 ^ 64) (2 ^ 31) || Nat.ble (2 ^ 64 - 2 ^ 31) ((a + 2 ^ 64 - b) % 2 ^ 64)
      | _, _ => false
    | _ => true)

def placedR (r : Label × Option Nat × Nat) : Bool :=
  match r.2.1 with
  | some a => Nat.blt 0 a && Nat.beq (a % tableAlignOld r.1) 0 && Nat.blt (a + r.2.2) (2 ^ 64)
  | none => false

def apartR (r r' : Label × Option Nat × Nat) : Bool :=
  r.1 == r'.1 || match r.2.1, r'.2.1 with
    | some a, some a' => Nat.ble (a + r.2.2) a' || Nat.ble (a' + r'.2.2) a
    | _, _ => false

def staticR (r : Label × Option Nat × Nat) : Bool :=
  match r.2.1 with
  | some a => Nat.blt 0 a
  | none => false

/-- **The tests.** -/
def placesNatK (A : Label → Option Nat) (relro data : List (Label × List PItem)) : Bool :=
  relro.all (nearK A) && (placeRows A relro).all placedR && (placeRows A relro).all (fun r ↦ (placeRows A relro).all (apartR r)) &&
    (placeRows A data).all staticR

theorem placesNat_of_tests {A : Label → Option Nat} {relro data : List (Label × List PItem)} (h : placesNatK A relro data = true) :
    PlacesNat A relro data := by
  simp only [placesNatK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have mem : ∀ {ts : List (Label × List PItem)} {t}, t ∈ ts → (t.1, A t.1, PItem.total t.2) ∈ placeRows A ts := fun hm ↦
    List.mem_map.mpr ⟨_, hm, rfl⟩
  refine ⟨fun t ht l hl ↦ ?_, fun t ht ↦ ?_, fun t ht t' ht' hne ↦ ?_, fun t ht ↦ ?_⟩
  · have := List.all_eq_true.mp h1 t ht
    unfold nearK at this
    have := List.all_eq_true.mp this (.rel32 l) hl
    simp only at this
    split at this
    · next a b ha hb =>
      simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at this
      exact ⟨a, b, ha, hb, this⟩
    · cases this
  · have := List.all_eq_true.mp h2 _ (mem ht)
    unfold placedR at this
    split at this
    · next a ha =>
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this
      exact ⟨a, ha, this.1.1, this.1.2, this.2⟩
    · cases this
  · have := List.all_eq_true.mp (List.all_eq_true.mp h3 _ (mem ht)) _ (mem ht')
    unfold apartR at this
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with e | this
    · exact absurd e hne
    · split at this
      · next a a' ha ha' =>
        simp only [Bool.or_eq_true, Nat.ble_eq] at this
        exact ⟨a, a', ha, ha', this⟩
      · cases this
  · have := List.all_eq_true.mp h4 _ (mem ht)
    unfold staticR at this
    split at this
    · next a ha => exact ⟨a, ha, Nat.blt_eq.mp this⟩
    · cases this

end

#guard_axioms placesNat_of_tests

end ProverAsm.P02CertSrc
