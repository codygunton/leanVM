import ProverAsm.Wave0.LinkFacts
import ProverAsm.Wave0.Model

/-!
# P.03: the image's sections are apart

`imageSectionsApart`: `ImageSectionsApart`, a part of `EntryImg` (`ImageApart`, `ImageSafe`), from the accepted layout.
The checker does not compare the thread-locals' ranges, so their clause stays a premise.
-/

namespace Wave0.LoadBind

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64

theorem inRange_bounds {a p : BitVec 64} {n : Nat} (hw : NoWrap a n) (h : InRange a n p) :
    a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n := by
  unfold NoWrap at hw
  unfold InRange at h
  rw [BitVec.toNat_sub] at h
  have h1 := a.isLt
  have h2 := p.isLt
  omega

theorem not_both {a b p : BitVec 64} {n m : Nat} (ha : NoWrap a n) (hb : NoWrap b m) (hab : Apart a n b m)
    (h : InRange a n p) : ¬ InRange b m p := by
  intro h'
  have h1 := inRange_bounds ha h
  have h2 := inRange_bounds hb h'
  unfold Apart at hab
  omega

variable {elfBytes : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- The sections of the relocated tables `ts` at `as`. -/
abbrev relSecs (ts : List (Label × List RelroItem)) (as : List Nat) : List (FlatSec Instr ConstExpr) :=
  (ts.zip as).map fun t => x64RelroFlatSec t.1.1 t.1.2 t.2

theorem relroSecs_sub {spec : X64ElfSpec} {s : FlatSec Instr ConstExpr} (h : s ∈ relSecs spec.relroSecs lay.relroAddrs) :
    s ∈ lay.rawSectionsExt spec X :=
  List.mem_append_left X (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ h))))

theorem dataSecs_sub {spec : X64ElfSpec} {s : FlatSec Instr ConstExpr} (h : s ∈ relSecs spec.dataSecs lay.dataAddrs) :
    s ∈ lay.rawSectionsExt spec X :=
  List.mem_append_left X (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ h)))))

theorem spec_relroSecs : proverX64ElfSpec.relroSecs = proverRelro ++ proverStaticTargets := by simp only [proverX64ElfSpec]

theorem spec_dataSecs : proverX64ElfSpec.dataSecs = proverData := by simp only [proverX64ElfSpec]

theorem layout_lengths {spec : X64ElfSpec} (h : lay.structuralOkExt spec X = true) :
    lay.relroAddrs.length = spec.relroSecs.length ∧ lay.dataAddrs.length = spec.dataSecs.length := by
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h1⟩, h2⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨h1, h2⟩

/-- Table `t` of `ts` has a section at its address. -/
theorem relSec_of_mem {ts : List (Label × List RelroItem)} {as : List Nat} (hlen : as.length = ts.length)
    {t : Label × List RelroItem} (ht : t ∈ ts) : ∃ v, x64RelroFlatSec t.1 t.2 v ∈ relSecs ts as := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
  exact ⟨as.getD j 0, List.mem_map.mpr ⟨_, mem_zip_getD hj hlen, rfl⟩⟩

/-- **A relocated table's or a static's region** is its section's bytes, and does not wrap around. -/
theorem region_of_sec {spec : X64ElfSpec} (hX : lay.structuralOkExt spec X = true) {t : Label × List RelroItem} {v : Nat}
    (hs : x64RelroFlatSec t.1 t.2 v ∈ lay.rawSectionsExt spec X) :
    letI : Host := mkX64HostExt spec lay X hX
    (Kraken.label! t.1).toBitVec.toNat = v ∧ NoWrap (Kraken.label! t.1).toBitVec (t.2.map RelroItem.size).sum :=
  section_noWrap hX hs rfl

/-- **`ImageSectionsApart` from an accepted layout**, but for the thread-locals' ranges. -/
theorem imageSectionsApart (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
    (tlsCellOffs.Pairwise fun a b => ∀ p, InRange a.1 a.2 p → ¬ InRange b.1 b.2 p) → ImageSectionsApart := by
  letI : Host := mkX64HostExt proverX64ElfSpec lay X hX
  intro htls
  obtain ⟨hlR, hlD⟩ := layout_lengths hX
  have hR : ∀ t ∈ proverRelro, ∃ v, x64RelroFlatSec t.1 t.2 v ∈ relSecs proverX64ElfSpec.relroSecs lay.relroAddrs :=
    fun t ht => relSec_of_mem hlR (by rw [spec_relroSecs]; exact List.mem_append_left _ ht)
  have hD : ∀ t ∈ proverData, ∃ v, x64RelroFlatSec t.1 t.2 v ∈ relSecs proverX64ElfSpec.dataSecs lay.dataAddrs :=
    fun t ht => relSec_of_mem hlD (by rw [spec_dataSecs]; exact ht)
  have hpw := X64ElfLayout.structuralOkExt_pairwise hX
  simp only [X64ElfLayout.rawSectionsExt, X64ElfLayout.rawSections, List.pairwise_append] at hpw
  obtain ⟨⟨-, ⟨-, ⟨-, ⟨-, ⟨hDD, -, -⟩, hRD⟩, -⟩, -⟩, -⟩, -, -⟩ := hpw
  refine ⟨?_, ?_, ⟨?_, ?_⟩, htls⟩
  · -- a read-only table against a relocated table or a static
    intro p hp hq
    obtain ⟨r, hr, hp⟩ := hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have hpl := (table_placed hok hX t ht).2
    have hb := inRange_bounds hpl hp
    have hmem : t ∈ proverX64ElfSpec.rodataSecs := by
      rw [spec_rodataSecs]
      exact List.mem_append_left _ ht
    obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨e, -, -⟩ := rodata_placed_at hok hX hj
    have hap := verifyX64Elf_rodata_apart hok X hX j hj
    rw [ej] at e hap
    rw [e] at hb
    have key : ∀ (u : Label × List RelroItem) v, x64RelroFlatSec u.1 u.2 v ∈ lay.nonRodataSections proverX64ElfSpec →
        x64RelroFlatSec u.1 u.2 v ∈ lay.rawSectionsExt proverX64ElfSpec X →
        ¬ InRange (Kraken.label! u.1).toBitVec (u.2.map RelroItem.size).sum p := by
      intro u v hn hs hin
      obtain ⟨ev, hw⟩ := region_of_sec hX hs
      have hc := inRange_bounds hw hin
      rw [ev] at hc
      exact hap _ (List.mem_append_left _ hn) p.toNat hb.1 hb.2 hc
    obtain ⟨r, hr, hq⟩ := hq
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      obtain ⟨v, hv⟩ := hR u hu
      exact key u v (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv))) (relroSecs_sub hv) hq
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      obtain ⟨v, hv⟩ := hD u hu
      exact key u v (List.mem_append_left _ (List.mem_append_right _ hv)) (dataSecs_sub hv) hq
  · -- a relocated table against a static
    intro p hp hq
    obtain ⟨r, hr, hp⟩ := hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨r, hr, hq⟩ := hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv⟩ := hR t ht
    obtain ⟨w, hw⟩ := hD u hu
    obtain ⟨e1, n1⟩ := region_of_sec hX (relroSecs_sub hv)
    obtain ⟨e2, n2⟩ := region_of_sec hX (dataSecs_sub hw)
    have hab := hRD _ hv _ (List.mem_append_left _ hw)
    refine not_both n1 n2 ?_ hp hq
    unfold Apart
    rw [e1, e2]
    exact hab
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv⟩ := hD t ht
    exact (region_of_sec hX (dataSecs_sub hv)).2
  · -- two statics
    rw [spec_dataSecs] at hDD hlD
    unfold relroRegions
    rw [List.pairwise_iff_getElem] at hDD ⊢
    intro i j hi hj hij
    rw [List.length_map] at hi hj
    have hi' : i < ((proverData.zip lay.dataAddrs).map
        fun t => x64RelroFlatSec t.1.1 t.1.2 t.2).length := by rw [List.length_map, List.length_zip]; omega
    have hj' : j < ((proverData.zip lay.dataAddrs).map
        fun t => x64RelroFlatSec t.1.1 t.1.2 t.2).length := by rw [List.length_map, List.length_zip]; omega
    have h := hDD i j hi' hj' hij
    simp only [List.getElem_map, List.getElem_zip] at h ⊢
    have hs : ∀ k (hk : k < proverData.length), x64RelroFlatSec proverData[k].1 proverData[k].2
        (lay.dataAddrs[k]'(by omega)) ∈ relSecs proverX64ElfSpec.dataSecs lay.dataAddrs := by
      intro k hk
      rw [spec_dataSecs]
      refine List.mem_map.mpr ⟨(proverData[k], lay.dataAddrs[k]'(by omega)), ?_, rfl⟩
      exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_zip]; omega, List.getElem_zip⟩
    unfold Apart
    rw [(region_of_sec hX (dataSecs_sub (hs i hi))).1, (region_of_sec hX (dataSecs_sub (hs j hj))).1]
    exact h

end Wave0.LoadBind
