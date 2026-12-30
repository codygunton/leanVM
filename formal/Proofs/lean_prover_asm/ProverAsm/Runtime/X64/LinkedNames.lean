module

public import ProverAsm.Runtime.X64.LinkedPremises
public import ProverAsm.Contract.Prove.ImageListsAll
import ProverAsm.Heavy

/-!
# The names of the image's lists are apart

`linkOk_of_layout` and `objects_of_layout` take facts on the names of the lists: `ImageNames I` and `ObjectNames I J`.
Here each follows from one check on numbers (`imageNamesOk`, `objectNamesOk`), and `proveImageAll_names` is the first for
Prove's image. Labels are compared by their numbers (`labelKey`), and no check evaluates the bytes of a table.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The numbers of the regions' labels. -/
def rgKeys (rs : List Rg) : List Nat := rs.map fun r ↦ labelKey r.1

/-- No number of `ks` is in `ks'`. -/
def keysApart (ks ks' : List Nat) : Bool := ks.all fun k ↦ !ks'.any (Nat.beq k)

/-- The check for `ImageNames I`. The read-only objects, which are thousands, are in one pass only. -/
def imageNamesOk (I : Image) : Bool :=
  keysApart (rgKeys (roRg I)) (rgKeys (gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I ++ gotRg runtimeSyms)) &&
    keysApart (rgKeys (gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I)) (rgKeys (gotRg runtimeSyms)) &&
    keysApart (rgKeys (gotRg (I.got ++ I.weak) ++ tlsRg I)) (rgKeys (stRg I)) &&
    keysApart (rgKeys (tlsRg I)) (rgKeys (gotRg (I.got ++ I.weak))) && allDistinct (rgKeys (stRg I)) &&
    I.groups.all fun g ↦ allDistinct (rgKeys (groupRg g))

/-- The check for `ObjectNames I J`. -/
def objectNamesOk (I J : Image) : Bool :=
  keysApart (rgKeys (roRg J)) (rgKeys (gotRg runtimeSyms) ++ rgKeys (stRg I) ++ rgKeys (gotRg (I.got ++ I.weak)) ++
    rgKeys (tlsRg I))

end

public section

theorem ne_of_keysApart {rs rs' : List Rg} (h : keysApart (rgKeys rs) (rgKeys rs') = true) :
    ∀ r ∈ rs, ∀ r' ∈ rs', r.1 ≠ r'.1 := fun r hr r' hr' he ↦ by
  have h := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  rw [Bool.not_eq_true', List.any_eq_false] at h
  exact h _ (List.mem_map.mpr ⟨r', hr', rfl⟩) (by rw [he]; exact Nat.beq_refl _)

private theorem rgKeys_append (rs rs' : List Rg) : rgKeys (rs ++ rs') = rgKeys rs ++ rgKeys rs' := List.map_append

private theorem distinct_labels {rs : List Rg} (h : allDistinct (rgKeys rs) = true) : (rs.map (·.1)).Nodup :=
  nodup_of_labelKeys (by
    rw [List.map_map]
    exact allDistinct_sound h)

/-- **`ImageNames` from the check.** -/
theorem imageNames_of_check {I : Image} (h : imageNamesOk I = true) : ImageNames I := by
  simp only [imageNamesOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h1 := ne_of_keysApart h1
  have h2 := ne_of_keysApart h2
  have h3 := ne_of_keysApart h3
  have h4 := ne_of_keysApart h4
  simp only [List.mem_append] at h1 h2 h3
  refine ⟨fun r hr g hg ↦ ?_, fun r hr g hg ↦ ?_, fun a ha b hb hne he ↦ ?_, fun r hr g hg ↦ ?_,
    fun r hr g hg he ↦ h1 g hg r (.inl (.inl (.inr hr))) he.symm,
    fun g hg ↦ (List.pairwise_map.mp (distinct_labels (List.all_eq_true.mp h6 g hg))).imp .inl⟩
  · simp only [List.mem_append] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · exact h1 r hr g (.inr hg)
    · exact h2 r (.inl (.inl hr)) g hg
    · exact h2 r (.inl (.inr hr)) g hg
    · exact h2 r (.inr hr) g hg
  · simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact h1 r hr g (.inl (.inr hg))
    · exact h3 r (.inl hr) g hg
    · exact h3 r (.inr hr) g hg
  · have hn := distinct_labels h5
    rw [stRg, List.map_map] at hn
    exact hne (List.inj_on_of_nodup_map hn ha hb he)
  · rcases List.mem_append.mp hr with hr | hr
    · exact h1 r hr g (.inl (.inl (.inl hg)))
    · exact h4 r hr g hg

/-- **`ObjectNames` from the check.** -/
theorem objectNames_of_check {I J : Image} (h : objectNamesOk I J = true) : ObjectNames I J := by
  simp only [objectNamesOk, ← rgKeys_append] at h
  have h := ne_of_keysApart h
  refine ⟨fun r hr g hg ↦ h r hr g ?_, fun r hr g hg ↦ h r hr g ?_, fun r hr g hg ↦ h r hr g ?_,
    fun r hr g hg he ↦ h g hg r ?_ he.symm⟩ <;> simp only [List.mem_append, hg, hr, true_or, or_true]

/-- **The names of Prove's image are apart.** -/
theorem proveImageAll_names : ImageNames proveImageAll := imageNames_of_check (by decide +kernel)

end

#guard_axioms imageNames_of_check
#guard_axioms objectNames_of_check
#guard_axioms proveImageAll_names

end ProverAsm.Runtime.X64
