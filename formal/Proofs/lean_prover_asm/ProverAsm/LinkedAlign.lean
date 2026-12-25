module

public import Bridge.ProverAsm.StatementX64.BinaryX64

/-!
# `tableAlign`'s claims, from the accepted ELF

`verifyX64Elf` checks each read-only table's address against `tableAlign` (`x64RodataCheck`, through
`proverX64ElfSpec.rodataAlign`). So on any host that puts the tables where the accepted layout does, the
alignment that `ImageData` states of each table holds (`tableAligned_of_verify`), and `ImageData` needs the
tables' bytes and the relocated words only (`imageData_of_verify`). The hypothesis `hlab` is
`LinkedElfTheorems`' first conjunct, which holds on the extension host for every further `X`.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement ProverAsm.Statement.TranscriptTier

public section

/-- **Every table alignment is positive and divides a page**: `tableAlign` takes the values `32`, `16` and `1`,
so a page-aligned load bias keeps every table aligned. -/
theorem tableAlign_pos_dvd (l : Label) : 0 < ProverAsm.Statement.tableAlign l ∧
    ProverAsm.Statement.tableAlign l ∣ 4096 := by
  unfold ProverAsm.Statement.tableAlign
  split
  · decide
  · split
    · decide
    · decide

/-- **The accepted prover layout aligns every read-only table** at the alignment the statement gives it
(`tableAlign`, through `proverX64ElfSpec.rodataAlign`), a consequence of the checker (`verifyX64Elf_rodata`):
the table's address in `lay` is a multiple of it, and the host `mkX64Host` builds puts the table's label there
(`verifyX64Elf_layout`). On the extension host the label is at the same address (owed with lane A's
`mem_rawSections_rodata`, private today). -/
theorem rodata_align_of_verify {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ()) :
    ∀ j (hj : j < proverX64ElfSpec.rodataSecs.length),
      lay.rodataAddrs.getD j 0 % ProverAsm.Statement.tableAlign proverX64ElfSpec.rodataSecs[j].1 = 0 ∧
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64Host proverX64ElfSpec lay (verifyX64Elf_structuralOk hok)))
        proverX64ElfSpec.rodataSecs[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0) := by
  obtain ⟨_, _, hall⟩ := verifyX64Elf_rodata hok
  intro j hj
  -- Read off the spec first: matching the two sides would unfold `tableAlign`'s lists.
  have hal : proverX64ElfSpec.rodataAlign = ProverAsm.Statement.tableAlign := by
    dsimp only [proverX64ElfSpec]
  have h := (hall j hj).2.2.1
  rw [hal] at h
  exact ⟨h, (verifyX64Elf_layout proverX64ElfSpec elfBytes lay hok).2.1 j hj⟩

/-- **Every read-only table's label has its alignment** where an accepted layout puts the tables. -/
theorem tableAligned_of_verify [Kraken.Labels] {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hlab : ∀ j (hj : j < proverRodata.length),
      Kraken.label! proverRodata[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0)) :
    ∀ t ∈ proverRodata, (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 := by
  have hall : ∀ j (hj : j < proverX64ElfSpec.rodataSecs.length),
      lay.rodataAddrs.getD j 0 % tableAlign proverX64ElfSpec.rodataSecs[j].1 = 0 :=
    fun j hj ↦ (rodata_align_of_verify hok j hj).1
  -- `dsimp` reads the field off the spec: matching it by unfolding could evaluate `proverRodata`'s `eraseDups`.
  dsimp only [proverX64ElfSpec] at hall
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
  have hall := hall j (by rw [List.length_append]; omega)
  rw [List.getElem_append_left hj] at hall
  have hd : tableAlign proverRodata[j].1 ∣ 2 ^ 64 :=
    Nat.dvd_trans (tableAlign_pos_dvd _).2 (by decide)
  rw [hlab j hj, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hd]
  exact hall j hj

/-- **Every relocated table's label is off the address `0` and at its alignment** where an accepted layout puts the
tables (`x64RelroPlaceCheck`). `hlab` is `LinkedElfTheorems`' second conjunct. -/
theorem relroPlaced_of_verify [Kraken.Labels] {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hlab : ∀ j (hj : j < proverRelro.length),
      Kraken.label! proverRelro[j].1 = Int64.ofNat (lay.relroAddrs.getD j 0)) :
    ∀ t ∈ proverRelro, 0 < (Kraken.label! t.1).toBitVec.toNat ∧
      (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 := by
  have hst := verifyX64Elf_structuralOk hok
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨⟨⟨⟨_, hlen⟩, _⟩, _⟩, _⟩, _⟩ := hst
  have hall : ∀ t ∈ proverX64ElfSpec.relroSecs.zip lay.relroAddrs,
      0 < t.2 ∧ t.2 % proverX64ElfSpec.rodataAlign t.1.1 = 0 ∧ t.2 < 2 ^ 64 := fun t ht ↦ by
    obtain ⟨h0, -, ha, hlt⟩ := x64RelroPlaceCheck_sound (verifyX64Elf_relroPlaceCheck hok) ht
    exact ⟨h0, ha, hlt⟩
  -- `dsimp` reads the fields off the spec, as in `tableAligned_of_verify`.
  dsimp only [proverX64ElfSpec] at hall hlen
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
  have hj' : j < lay.relroAddrs.length := by rw [hlen, List.length_append]; omega
  have hz : ((proverRelro ++ proverStaticTargets).zip lay.relroAddrs)[j]? = some (proverRelro[j], lay.relroAddrs[j]) :=
    List.getElem?_zip_eq_some.mpr
      ⟨(List.getElem?_append_left hj).trans (List.getElem?_eq_getElem hj), List.getElem?_eq_getElem hj'⟩
  obtain ⟨h0, ha, hlt⟩ := hall _ (List.mem_of_getElem? hz)
  have e : (Kraken.label! proverRelro[j].1).toBitVec.toNat = lay.relroAddrs[j] := by
    rw [hlab j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some, Int64.toBitVec_ofNat',
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  rw [e]
  exact ⟨h0, ha⟩

/-- **The destructors' key is at a multiple of `8`** where an accepted layout puts the statics. `hlab` is
`LinkedElfTheorems`' third conjunct. -/
theorem dtorsKey_aligned_of_verify [Kraken.Labels] {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hlab : ∀ j (hj : j < proverData.length),
      Kraken.label! proverData[j].1 = Int64.ofNat (lay.dataAddrs.getD j 0)) :
    (Kraken.label! dtorsKeyStatic).toBitVec.toNat % 8 = 0 := by
  have hst := verifyX64Elf_structuralOk hok
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨⟨⟨_, hlen⟩, _⟩, _⟩, _⟩ := hst
  have hall : ∀ t ∈ proverX64ElfSpec.dataSecs.zip lay.dataAddrs, t.2 % proverX64ElfSpec.dataAlign t.1.1 = 0 :=
    fun t ht ↦ (verifyX64Elf_dataAlign hok ht).2
  dsimp only [proverX64ElfSpec] at hall hlen
  have hm : ∃ t ∈ proverData, t.1 = dtorsKeyStatic := by decide +kernel
  obtain ⟨t, ht, hl⟩ := hm
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ht
  have hj' : j < lay.dataAddrs.length := by rw [hlen]; exact hj
  have hz : (proverData.zip lay.dataAddrs)[j]? = some (proverData[j], lay.dataAddrs[j]) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'⟩
  have ha := hall _ (List.mem_of_getElem? hz)
  dsimp only at ha
  rw [hl, proverDataAlign, ite_eq_left rfl] at ha
  rw [← hl, hlab j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
    Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]
  exact ha

/-- **`ImageData` from the bytes alone** where an accepted layout puts the tables. -/
theorem imageData_of_verify [Kraken.Labels] {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hlab : ∀ j (hj : j < proverRodata.length),
      Kraken.label! proverRodata[j].1 = Int64.ofNat (lay.rodataAddrs.getD j 0)) {m : MachineData}
    (hb : ∀ t ∈ proverRodata, BytesAt m.dmem (Kraken.label! t.1).toBitVec t.2)
    (hr : ∀ t ∈ proverRelro, RelroAt m.dmem t) : ImageData m :=
  ⟨fun t ht ↦ ⟨hb t ht, tableAligned_of_verify hok hlab t ht⟩, hr⟩

end

end ProverAsm.Statement.X64
