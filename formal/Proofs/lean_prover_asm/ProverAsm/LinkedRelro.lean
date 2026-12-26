module

public import Bridge.ProverAsm.StatementX64.BinaryX64
import Elf.X64.ExtLayout
import Elf.X64.Linear
import Elf.X64.Low31
import ProverX64V3Clmul.Execute.ExecOnce.EntryRel32

/-!
# Where an accepted ELF puts the relocated tables and the statics

On the host of an accepted layout with any further sections `X` (`mkX64HostExt`), for the tables of `proverRelro`:

- `relro_near`: a relative word, sign-extended, is the whole offset of its target (`x64Low31Check` keeps the code and
  the tables below `2^31`, and each target is a label of the ingested code or a read-only table, `rel32_defined`);
- `relro_placed`: each table is off the address `0`, at its alignment (`tableAlign`), and ends below `2^64`
  (`x64RelroPlaceCheck`, `x64Low31Check`);
- `relro_apart`: two tables of different labels share no byte (`structuralOkExt`);
- `statics_pos`: each static of `proverData` is off the address `0` (`x64DataAlignCheck`).

Two read-only tables may share bytes in an accepted layout (`rodataFold`), so for them there is no third fact.
-/

namespace ProverAsm.Statement.X64

open Kraken NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverX64V3Clmul.Execute.ExecOnce (rel32_defined)

variable {elfBytes : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-! ## The spec's lists -/

-- `simp` reads the fields off the spec: matching them by unfolding could evaluate `proverRodata`'s `eraseDups`.
theorem spec_code : proverX64ElfSpec.codeFns = proverFunctions := by simp only [proverX64ElfSpec]

theorem spec_rodata : proverX64ElfSpec.rodataSecs = proverRodata ++ proverRelroLocals := by
  simp only [proverX64ElfSpec]

theorem spec_relro : proverX64ElfSpec.relroSecs = proverRelro ++ proverStaticTargets := by
  simp only [proverX64ElfSpec]

/-- A relocated table of the image is one of the spec's. -/
theorem relro_mem {t : _root_.Label × List RelroItem} (ht : t ∈ proverRelro) : t ∈ proverX64ElfSpec.relroSecs := by
  rw [spec_relro]
  exact List.mem_append_left _ ht

theorem spec_align : proverX64ElfSpec.rodataAlign = ProverAsm.Statement.tableAlign := by
  simp only [proverX64ElfSpec]

theorem spec_rel32 : x64HasRel32 proverX64ElfSpec = true := by decide +kernel

/-! ## Any spec -/

variable {spec : X64ElfSpec}

/-- Table `j` of `spec.relroSecs` is a section of a layout as long as the list. -/
theorem relroSec_mem (hlen : lay.relroAddrs.length = spec.relroSecs.length) {j : Nat}
    (hj : j < spec.relroSecs.length) :
    x64RelroFlatSec spec.relroSecs[j].1 spec.relroSecs[j].2 (lay.relroAddrs.getD j 0) ∈ lay.rawSections spec := by
  have hj2 : j < lay.relroAddrs.length := by omega
  rw [show lay.relroAddrs.getD j 0 = lay.relroAddrs[j] by simp [List.getD, hj2]]
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ ?_)))
  have hz : j < (spec.relroSecs.zip lay.relroAddrs).length := by rw [List.length_zip]; omega
  refine List.mem_map.mpr ⟨(spec.relroSecs.zip lay.relroAddrs)[j], List.getElem_mem hz, ?_⟩
  simp [List.getElem_zip]

theorem relro_length (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    lay.relroAddrs.length = spec.relroSecs.length := by
  have hst := verifyX64Elf_structuralOk hok
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨⟨⟨⟨⟨_, hlen⟩, _⟩, _⟩, _⟩, _⟩ := hst
  exact hlen

/-- Table `j` with its address, in the list the checks go through. -/
theorem relro_zip (hlen : lay.relroAddrs.length = spec.relroSecs.length) {j : Nat}
    (hj : j < spec.relroSecs.length) :
    (spec.relroSecs[j], lay.relroAddrs.getD j 0) ∈ spec.relroSecs.zip lay.relroAddrs := by
  have hj2 : j < lay.relroAddrs.length := by omega
  rw [show lay.relroAddrs.getD j 0 = lay.relroAddrs[j] by simp [List.getD, hj2]]
  exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
    ⟨List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj2⟩)

/-- Table `j`'s last byte is below `2^31`. -/
theorem relro_low (hok : verifyX64Elf spec elfBytes lay = .ok ()) (hs : x64HasRel32 spec = true) {j : Nat}
    (hj : j < spec.relroSecs.length) :
    lay.relroAddrs.getD j 0 + (spec.relroSecs[j].2.map RelroItem.size).sum < 2 ^ 31 := by
  have h := verifyX64Elf_low31 hok hs
    (t := (spec.relroSecs[j].1, lay.relroAddrs.getD j 0, (spec.relroSecs[j].2.map RelroItem.size).sum))
  unfold x64Low31Sections at h
  exact h (List.mem_append_right _ (List.mem_map.mpr ⟨_, relro_zip (relro_length hok) hj, rfl⟩))

theorem toNat_ofNat_of_low {n : Nat} (h : n < 2 ^ 31) : (Int64.ofNat n).toBitVec.toNat = n := by
  rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  omega

/-- A label of a code function is below `2^31`. -/
theorem code_low (hok : verifyX64Elf spec elfBytes lay = .ok ()) (hs : x64HasRel32 spec = true)
    (hX : lay.structuralOkExt spec X = true) {f : String × Program} (hf : f ∈ spec.codeFns) {l : _root_.Label}
    (hl : Kraken.Directive.label l ∈ f.2) :
    letI : Host := mkX64HostExt spec lay X hX
    (Kraken.label! l).toBitVec.toNat < 2 ^ 31 := by
  letI : Host := mkX64HostExt spec lay X hX
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨d, hd, hdl⟩ := List.mem_iff_getElem.mp hl
  have hlow := lowOk_of_verify hok hs
  simp only [X64ElfLayout.lowOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hlow
  have hend := hlow.1.1 i hi
  rw [show spec.codeFns.getD i ("", []) = spec.codeFns[i] by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]] at hend
  obtain ⟨k, hP, haddr⟩ := X64ElfLayout.structuralOkExt_addrOf spec lay X hX hi
  have hlab : Kraken.label! l = Host.addrOf (k + d) := hP.label (by rw [List.getElem?_eq_getElem hd, hdl])
  rw [hlab, haddr d (Nat.le_of_lt hd)]
  exact toNat_ofNat_low (Nat.lt_of_le_of_lt (Nat.add_le_add_left (codeOffset_mono _ _ (Nat.le_of_lt hd)) _) hend)

/-- The label of a read-only table is below `2^31`. -/
theorem rodata_low (hok : verifyX64Elf spec elfBytes lay = .ok ()) (hs : x64HasRel32 spec = true)
    (hX : lay.structuralOkExt spec X = true) {r : _root_.Label × List UInt8} (hr : r ∈ spec.rodataSecs) :
    letI : Host := mkX64HostExt spec lay X hX
    (Kraken.label! r.1).toBitVec.toNat < 2 ^ 31 := by
  letI : Host := mkX64HostExt spec lay X hX
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hlow := lowOk_of_verify hok hs
  simp only [X64ElfLayout.lowOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hlow
  rw [structuralOkExt_rodata hX i hi]
  exact toNat_ofNat_low (getD_low hlow.1.2 i)

/-- **Two relocated tables of an accepted layout, of different labels, share no byte.** -/
theorem relroSecs_apart (hok : verifyX64Elf spec elfBytes lay = .ok ()) (hs : x64HasRel32 spec = true)
    (hX : lay.structuralOkExt spec X = true) {i j : Nat} (hi : i < spec.relroSecs.length)
    (hj : j < spec.relroSecs.length) (hne : spec.relroSecs[i].1 ≠ spec.relroSecs[j].1) :
    letI : Host := mkX64HostExt spec lay X hX
    Apart (Kraken.label! spec.relroSecs[i].1).toBitVec (spec.relroSecs[i].2.map RelroItem.size).sum
      (Kraken.label! spec.relroSecs[j].1).toBitVec (spec.relroSecs[j].2.map RelroItem.size).sum := by
  letI : Host := mkX64HostExt spec lay X hX
  have hlen := relro_length hok
  have hsi : _ ∈ lay.rawSectionsExt spec X := List.mem_append_left X (relroSec_mem hlen hi)
  have hsj : _ ∈ lay.rawSectionsExt spec X := List.mem_append_left X (relroSec_mem hlen hj)
  have hdis : lay.relroAddrs.getD i 0 + (spec.relroSecs[i].2.map RelroItem.size).sum ≤ lay.relroAddrs.getD j 0 ∨
      lay.relroAddrs.getD j 0 + (spec.relroSecs[j].2.map RelroItem.size).sum ≤ lay.relroAddrs.getD i 0 := by
    have hpw := List.pairwise_iff_getElem.mp (X64ElfLayout.structuralOkExt_pairwise hX)
    obtain ⟨a, ha, ea⟩ := List.mem_iff_getElem.mp hsi
    obtain ⟨b, hb, eb⟩ := List.mem_iff_getElem.mp hsj
    rcases Nat.lt_trichotomy a b with h | h | h
    · have h := hpw a b ha hb h
      rw [ea, eb] at h
      exact h
    · subst h
      have h := congrArg (fun s : FlatSec Instr ConstExpr ↦ s.prog.head?) (ea.symm.trans eb)
      exact absurd (by simpa [x64RelroFlatSec] using h) hne
    · have h := hpw b a hb ha h
      rw [ea, eb] at h
      exact h.symm
  have h1 := relro_low hok hs hi
  have h2 := relro_low hok hs hj
  unfold Apart
  rw [structuralOkExt_relro hX i hi, structuralOkExt_relro hX j hj,
    toNat_ofNat_of_low (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1),
    toNat_ofNat_of_low (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2)]
  exact hdis

/-! ## The prover's tables -/

/-- **Each target of a relative word is within `2^31` bytes of its table**: the low 32 bits of the offset, read back
sign-extended, are the offset. -/
public theorem relro_near (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    ∀ t ∈ proverRelro, ∀ l, RelroItem.rel32 l ∈ t.2 →
      (((Kraken.label! l).toBitVec - (Kraken.label! t.1).toBitVec).setWidth 32).signExtend 64 =
        (Kraken.label! l).toBitVec - (Kraken.label! t.1).toBitVec := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  intro t ht l hl
  refine signExtend_sub_low32 ?_ ?_
  · rcases rel32_defined ht hl with ⟨f, hf, hl⟩ | ⟨r, hr, rfl⟩
    · exact code_low hok spec_rel32 hX (by rw [spec_code]; exact hf) hl
    · exact rodata_low hok spec_rel32 hX (by rw [spec_rodata]; exact List.mem_append_left _ hr)
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (relro_mem ht)
    rw [structuralOkExt_relro hX j hj]
    exact toNat_ofNat_low (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (relro_low hok spec_rel32 hj))

/-- **Each relocated table is off the address `0`, at a multiple of its alignment, and ends below `2^64`.** -/
public theorem relro_placed (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    ∀ t ∈ proverRelro, 0 < (Kraken.label! t.1).toBitVec.toNat ∧
      (Kraken.label! t.1).toBitVec.toNat % ProverAsm.Statement.tableAlign t.1 = 0 ∧
        (Kraken.label! t.1).toBitVec.toNat + (t.2.map RelroItem.size).sum < 2 ^ 64 := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (relro_mem ht)
  have hlow := relro_low hok spec_rel32 hj
  obtain ⟨h0, -, ha, -⟩ := x64RelroPlaceCheck_sound (verifyX64Elf_relroPlaceCheck hok)
    (relro_zip (relro_length hok) hj)
  rw [spec_align] at ha
  rw [structuralOkExt_relro hX j hj, toNat_ofNat_of_low (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlow)]
  exact ⟨h0, ha, Nat.lt_trans hlow (by decide)⟩

/-- **Two relocated tables of different labels share no byte.** -/
public theorem relro_apart (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    ∀ t ∈ proverRelro, ∀ t' ∈ proverRelro, t.1 ≠ t'.1 →
      Apart (Kraken.label! t.1).toBitVec (t.2.map RelroItem.size).sum
        (Kraken.label! t'.1).toBitVec (t'.2.map RelroItem.size).sum := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  intro t ht t' ht' hne
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (relro_mem ht)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (relro_mem ht')
  exact relroSecs_apart hok spec_rel32 hX hi hj hne

/-- Static `j` of the spec is off the address `0`, and below `2 ^ 64`. -/
theorem dataSec_pos (hok : verifyX64Elf spec elfBytes lay = .ok ()) (hX : lay.structuralOkExt spec X = true) {j : Nat}
    (hj : j < spec.dataSecs.length) : 0 < lay.dataAddrs.getD j 0 ∧ lay.dataAddrs.getD j 0 < 2 ^ 64 := by
  have h := hX
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hlen⟩, _⟩, _⟩, hflat⟩, _⟩ := h
  have hj2 : j < lay.dataAddrs.length := by omega
  have e : lay.dataAddrs.getD j 0 = lay.dataAddrs[j] := by simp [List.getD, hj2]
  have hz : j < (spec.dataSecs.zip lay.dataAddrs).length := by rw [List.length_zip]; omega
  have hzip : (spec.dataSecs[j], lay.dataAddrs[j]) ∈ spec.dataSecs.zip lay.dataAddrs :=
    List.mem_iff_getElem.mpr ⟨j, hz, List.getElem_zip⟩
  have hmem : x64RelroFlatSec spec.dataSecs[j].1 spec.dataSecs[j].2 lay.dataAddrs[j] ∈
      lay.sortedSectionsExt spec X := by
    refine (mem_sortByVaddr _ _).mpr (List.mem_append_left X ?_)
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hzip, rfl⟩)))))
  obtain ⟨m, hm, he⟩ := List.mem_iff_getElem.mp hmem
  have hlt := (flatSecsOk_chain _ _ _ hflat m hm).2.1
  rw [he] at hlt
  rw [e]
  exact ⟨verifyX64Elf_dataPos hok hzip, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt⟩

/-- **Each static is off the address `0`.** -/
public theorem statics_pos (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    ∀ t ∈ proverData, 0 < (Kraken.label! t.1).toBitVec.toNat := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  intro t ht
  have hd : proverX64ElfSpec.dataSecs = proverData := by simp only [proverX64ElfSpec]
  rw [← hd] at ht
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
  obtain ⟨h0, h64⟩ := dataSec_pos hok hX hj
  rw [structuralOkExt_data hX j hj, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  exact h0

end ProverAsm.Statement.X64
