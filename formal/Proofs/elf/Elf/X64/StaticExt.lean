module

public import Bridge.Elf.X64.BinaryBridge
import all Bridge.Elf.X64.BinaryBridge

/-!
# The statics' words that name a symbol outside the checked sections

`verifyX64Elf_staticExt`: what acceptance gives of each word of `spec.staticExtWords`. `x64StaticExtCheck_nil` and
`x64StaticExtAddr_nil`: a spec that lists none, as those of the signature and the VM verifiers, is checked as before.
-/

namespace NativeRustcX64.BinaryBridge

open NativeRustc.Binary.Elf64
open NativeRustcX64

public section

/-- With no word listed the check accepts, and `verifyX64ElfBytes` allows no word. -/
theorem x64StaticExtCheck_nil {spec : X64ElfSpec} (h : spec.staticExtWords = []) (elfBytes : ByteArray)
    (lay : X64ElfLayout) : x64StaticExtCheck spec elfBytes lay = .ok () := by
  simp [x64StaticExtCheck, h]

theorem x64StaticExtAddr_nil {spec : X64ElfSpec} (h : spec.staticExtWords = []) (elf : File) (static : Label)
    (offset : Nat) (target : Label) : x64StaticExtAddr spec elf static offset target = none := by
  simp [x64StaticExtAddr, h]

/-- The derived test of a table's items is equality. -/
private theorem relroItem_beq : ∀ {a b : RelroItem}, (a == b) = true → a = b
  | .bytes _, .bytes _, h => congrArg _ (eq_of_beq h)
  | .sym _, .sym _, h => congrArg _ (eq_of_beq h)
  | .rel32 _, .rel32 _, h => congrArg _ (eq_of_beq h)
  | .bytes _, .sym _, h => absurd h Bool.false_ne_true
  | .bytes _, .rel32 _, h => absurd h Bool.false_ne_true
  | .sym _, .bytes _, h => absurd h Bool.false_ne_true
  | .sym _, .rel32 _, h => absurd h Bool.false_ne_true
  | .rel32 _, .bytes _, h => absurd h Bool.false_ne_true
  | .rel32 _, .sym _, h => absurd h Bool.false_ne_true

/-- The target's address: the value of the one entry of its name in `.symtab`, which is defined in a section, has the
stated type and lies in a segment with the stated flags. -/
theorem x64StaticExtTarget_ok {elf : File} {w : X64StaticExtWord} {t : Nat} (h : x64StaticExtTarget elf w = .ok t) :
    ∃ s, elf.symtab.filter (·.nameBytes == w.target.toUTF8.data.toList) = [s] ∧ s.value = t ∧
      s.shndx ≠ SHN_UNDEF ∧ s.shndx < SHN_LORESERVE ∧ s.info &&& 0xF = w.symType ∧ w.symType ≠ STT_TLS ∧
      elf.vaddrFlags t (max s.size 1) = some w.segFlags := by
  unfold x64StaticExtTarget at h
  split at h
  · rename_i s hs
    split at h
    · exact absurd h (by simp)
    rename_i h1
    split at h
    · exact absurd h (by simp)
    rename_i h2
    split at h
    · exact absurd h (by simp)
    rename_i h3
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Decidable.not_not] at h1
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, ne_eq, Decidable.not_not] at h2
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h3
    injection h with h
    subst h
    exact ⟨s, hs, rfl, h1.1, h1.2, h2.1, h2.2, h3⟩
  · exact absurd h (by simp)

/-- So it is the one address that `.symtab` gives the name (`File.definedSymAddr?`). -/
theorem definedSymAddr?_of_target {elf : File} {w : X64StaticExtWord} {t : Nat} (h : x64StaticExtTarget elf w = .ok t) :
    elf.definedSymAddr? w.target = some t := by
  obtain ⟨s, hs, rfl, h1, h2, h3, h4, -⟩ := x64StaticExtTarget_ok h
  have hf : (elf.symtab.filter fun s => s.nameBytes == w.target.toUTF8.data.toList && s.shndx != SHN_UNDEF &&
      s.shndx < SHN_LORESERVE && (s.info &&& 0xF) != STT_TLS) = [s] := by
    have e : (elf.symtab.filter fun s => s.nameBytes == w.target.toUTF8.data.toList && s.shndx != SHN_UNDEF &&
        s.shndx < SHN_LORESERVE && (s.info &&& 0xF) != STT_TLS) =
        (elf.symtab.filter (·.nameBytes == w.target.toUTF8.data.toList)).filter fun s => s.shndx != SHN_UNDEF &&
          s.shndx < SHN_LORESERVE && (s.info &&& 0xF) != STT_TLS := by
      rw [List.filter_filter]
      congr 1
      funext x
      simp only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
    rw [e, hs]
    simp [h1, h2, h3, h4]
  simp only [File.definedSymAddr?, hf, List.map_cons, List.map_nil, List.all_nil, ↓reduceIte]

/-- **What acceptance gives of a word of `spec.staticExtWords`**: the static is checked, at `a` in the layout, and its
item at `w.offset` names `w.target`, which no checked section defines; `.symtab` gives `w.target` one address `t`,
of the stated type and in a segment with the stated flags; and the word holds `t` when the program starts. So a host
that binds `w.target` where `.symtab` does has the word the static's items state. That the bytes at `t` are what the
source calls `w.target` does not follow. -/
theorem verifyX64Elf_staticExt {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) {w : X64StaticExtWord} (hw : w ∈ spec.staticExtWords) :
    ∃ elf items a t, NativeRustc.Binary.Elf64.parse elfBytes = .ok elf ∧
      ((w.static, items), a) ∈ spec.dataSecs.zip lay.dataAddrs ∧ x64ItemAt items w.offset = some (.sym w.target) ∧
      (∀ p ∈ lay.labelTable spec, p.1 ≠ w.target) ∧ x64StaticExtTarget elf w = .ok t ∧
      x64ExtTargets elfBytes w.target = some t ∧ x64StaticWord elf (a + w.offset) = .ok t := by
  have h := verifyX64Elf_staticExtCheck hok
  unfold x64StaticExtCheck at h
  split at h
  · rename_i he
    rw [List.isEmpty_iff] at he
    rw [he] at hw
    exact absurd hw (by simp)
  split at h
  · exact absurd h (by simp)
  rename_i elf hp
  split at h
  rotate_left
  · exact absurd h (by simp)
  rename_i hn
  have h := List.findSome?_eq_none_iff.mp hn w hw
  split at h
  rotate_left
  · exact absurd h (by simp)
  rename_i hc
  unfold x64StaticExtWordCheck at hc
  split at hc
  · exact absurd hc (by simp)
  rename_i l items a hf
  have hl : l = w.static := by simpa using List.find?_some hf
  have hm := List.mem_of_find?_eq_some hf
  subst hl
  split at hc
  · exact absurd hc (by simp)
  rename_i hi
  split at hc
  · exact absurd hc (by simp)
  rename_i hx
  split at hc
  · rename_i t v ht hv
    split at hc
    · rename_i hvt
      rw [beq_iff_eq] at hvt
      subst hvt
      have hi' : x64ItemAt items w.offset = some (.sym w.target) := by
        cases hx' : x64ItemAt items w.offset with
        | none =>
          rw [hx'] at hi
          exact absurd rfl hi
        | some i =>
          rw [hx'] at hi
          refine congrArg some (relroItem_beq ?_)
          cases hb : i == RelroItem.sym w.target with
          | true => rfl
          | false => exact absurd (congrArg not hb) hi
      refine ⟨elf, items, a, v, hp, hm, hi', fun p hp' he ↦ hx ?_, ht, ?_, hv⟩
      · exact List.any_eq_true.mpr ⟨p, hp', by simpa using he⟩
      · unfold x64ExtTargets
        rw [hp]
        exact definedSymAddr?_of_target ht
    · exact absurd hc (by simp)
  · exact absurd hc (by simp)
  · exact absurd hc (by simp)

end

end NativeRustcX64.BinaryBridge
