import ProverAsm.Wave0.P02
import ProverAsm.Wave0.Cert.Lookup

/-!
# The names in the checked sections of a layout (any spec and file)

- `checked_name`: a label of the checked sections is a GOT slot's, or a name in the label table of each other layout of the
  same spec with the same `@DTPOFF` windows. So one table decides the question for every layout.
- `windows_unique`: the windows are a function of the file.
- `extTargets_of`, `loaderSlot_of`, `pltStub_of`: the statement's lookups in a file, from what `parse` returns.
- `lastK`: the last byte of a name, read from its key. A slot's label ends in `L` (`last_got`).
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

/-! ## The labels of the checked sections do not depend on the addresses -/

theorem programLabels_fst : ∀ (ds : Program) (szs : List Nat) (a : Nat),
    (x64ProgramLabels a ds szs).map Prod.fst = progLabels ds
  | [], _, _ => rfl
  | d :: ds, szs, a => by
    have ih := programLabels_fst ds
    cases d <;> cases szs <;> first | exact ih _ _ | exact congrArg (List.cons _) (ih _ _)

theorem mem_flattenProg {z : ConstExpr} {l : Label} : ∀ {secs : List (FlatSec Instr ConstExpr)},
    (.label l : Directive) ∈ flattenProg z secs → ∃ s ∈ secs, (.label l : Directive) ∈ s.prog
  | [], h => absurd h List.not_mem_nil
  | [s], h => ⟨s, List.mem_cons_self, h⟩
  | s :: t :: r, h => by
    simp only [flattenProg, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
    rcases h with h | h
    · exact ⟨s, List.mem_cons_self, h⟩
    · obtain ⟨u, hu, h⟩ := mem_flattenProg h
      exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

theorem exists_zip {α β : Type} {xs : List α} {ys : List β} {x : α} (h : ys.length = xs.length) (hx : x ∈ xs) :
    ∃ y, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  refine ⟨ys[i]'(by omega), List.mem_iff_getElem.mpr ⟨i, ?_, List.getElem_zip⟩⟩
  rw [List.length_zip]
  omega

theorem label_rodata {l n : Label} {bs : List UInt8} {a : Nat}
    (h : (.label l : Directive) ∈ (x64RodataFlatSec n bs a).prog) : l = n := by
  simpa [x64RodataFlatSec] using h

theorem label_relro {l n : Label} {is : List RelroItem} {a : Nat}
    (h : (.label l : Directive) ∈ (x64RelroFlatSec n is a).prog) : l = n := by
  rcases List.mem_cons.mp h with h | h
  · exact Kraken.Directive.label.inj h
  · obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    cases i <;> cases hi

variable {spec : X64ElfSpec} {lay lay' : X64ElfLayout}

/-- **A label of the checked sections of `lay` is a GOT slot's or a name in the label table of any other layout `lay'`**
of the spec with the same `@DTPOFF` windows. -/
theorem checked_name (hc : lay'.codeAddrs.length = spec.codeFns.length) (hz : lay'.instrSizes.length = spec.codeFns.length)
    (hr : lay'.rodataAddrs.length = spec.rodataSecs.length) (hl : lay'.relroAddrs.length = spec.relroSecs.length)
    (hd : lay'.dataAddrs.length = spec.dataSecs.length) (hw : lay.dtpoffAddrs = lay'.dtpoffAddrs) {l : Label}
    (h : l ∈ progLabels (lay.flatProg spec)) : (∃ s, l = gotLabel s) ∨ ∃ a, (l, a) ∈ lay'.labelTable spec := by
  obtain ⟨d, hm, he⟩ := List.mem_filterMap.mp h
  obtain rfl : d = .label l := by cases d <;> cases he; rfl
  obtain ⟨s, hs, hm⟩ := mem_flattenProg hm
  replace hs := (mem_sortByVaddr _ _).mp hs
  unfold X64ElfLayout.rawSections at hs
  simp only [X64ElfLayout.labelTable, List.mem_append]
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨⟨⟨fn, va⟩, szs⟩, hx, rfl⟩ := List.mem_map.mp hs
    obtain ⟨a, ha⟩ := exists_zip hc (List.of_mem_zip (List.of_mem_zip hx).1).1
    obtain ⟨z, hz'⟩ := exists_zip (ys := lay'.instrSizes) (by rw [List.length_zip]; omega) ha
    have hn : l ∈ (x64ProgramLabels a fn.2 z).map Prod.fst := by
      rw [programLabels_fst]
      exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩
    obtain ⟨⟨_, b⟩, hb, rfl⟩ := List.mem_map.mp hn
    exact .inr ⟨b, .inl (.inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨_, hz', hb⟩)))))⟩
  rcases List.mem_append.mp hs with hs | hs
  · have hro : ∃ x ∈ spec.rodataSecs, l = x.1 := by
      unfold X64ElfLayout.rodataSections x64RodataFoldSecs at hs
      split at hs
      · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hs
        exact ⟨_, (List.of_mem_zip (List.getElem_mem hi)).1, label_rodata hm⟩
      · obtain ⟨⟨x, va⟩, hx, rfl⟩ := List.mem_map.mp hs
        exact ⟨x, (List.of_mem_zip hx).1, label_rodata hm⟩
    obtain ⟨x, hx, rfl⟩ := hro
    obtain ⟨a, ha⟩ := exists_zip hr hx
    exact .inr ⟨a, .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_, ha, rfl⟩)))))⟩
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨⟨x, va⟩, -, rfl⟩ := List.mem_map.mp hs
    exact .inl ⟨x, by simpa [x64GotFlatSec] using hm⟩
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨⟨x, va⟩, hx, rfl⟩ := List.mem_map.mp hs
    obtain rfl := label_relro hm
    obtain ⟨a, ha⟩ := exists_zip hl (List.of_mem_zip hx).1
    exact .inr ⟨a, .inl (.inl (.inr (List.mem_map.mpr ⟨_, ha, rfl⟩)))⟩
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨⟨x, va⟩, hx, rfl⟩ := List.mem_map.mp hs
    obtain rfl := label_relro hm
    obtain ⟨a, ha⟩ := exists_zip hd (List.of_mem_zip hx).1
    exact .inr ⟨a, .inl (.inr (List.mem_map.mpr ⟨_, ha, rfl⟩))⟩
  · obtain ⟨⟨x, va⟩, hx, rfl⟩ := List.mem_map.mp hs
    obtain rfl : l = x := by simpa [x64DtpoffFlatSec] using hm
    exact .inr ⟨va, .inr (by rw [← hw]; exact hx)⟩

/-- The windows are a function of the file. -/
theorem windows_unique {bs : ByteArray} (hne : spec.tlsSyms.isEmpty = false) (h : x64TlsLayoutCheck spec bs lay = .ok ())
    (h' : x64TlsLayoutCheck spec bs lay' = .ok ()) : lay.dtpoffAddrs = lay'.dtpoffAddrs := by
  unfold x64TlsLayoutCheck at h h'
  rw [hne] at h h'
  simp only [Bool.false_eq_true, ite_false] at h h'
  cases e : x64DtpoffWindows bs spec.tlsSyms with
  | error x => rw [e] at h; cases h
  | ok ws =>
    rw [e] at h h'
    dsimp only at h h'
    split at h
    · split at h'
      · rename_i a b
        exact (eq_of_beq a).trans (eq_of_beq b).symm
      · cases h'
    · cases h

/-! ## The lookups in a parsed file -/

section
variable {bs : ByteArray} {elf : File} (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf)
include hp

theorem extTargets_of (l : Label) : x64ExtTargets bs l = elf.definedSymAddr? l := by
  unfold x64ExtTargets
  rw [hp]

theorem loaderSlot_of {l : Label} {s : Nat} (h : elf.loaderSlotCheck l = .ok s) : x64LoaderSlot bs l = some s := by
  unfold x64LoaderSlot
  simp only [hp, bind, Except.bind, h]

theorem pltStub_of {sym : Label} {st : Nat} (hs : spec.pltSyms = [sym])
    (h : x64PltTable spec elf = .ok [(x64PltLabel sym, st)]) : x64PltStub bs sym = some st := by
  unfold x64PltTable at h
  rw [hs] at h
  simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at h
  unfold x64PltStub
  simp only [hp, bind, Except.bind]
  cases e : elf.pltStubCheck sym with
  | error x =>
    rw [e] at h
    cases h
  | ok a =>
    rw [e] at h
    exact congrArg some (Prod.mk.inj (List.cons.inj (Except.ok.inj h)).1).2

end

/-! ## A name read from its key -/

/-- The key of a name that begins with `.L`. -/
def dotK (k : Nat) : Bool := Nat.beq (k % 66049) 19836

/-- The last digit of a key: the last byte of its name, plus 1. -/
def lastK : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => bif Nat.ble k 256 then k else lastK f (k / 257)

theorem lastK_eq (b : UInt8) : ∀ (xs : List UInt8) (f : Nat), encBytes (xs ++ [b]) ≤ f →
    lastK f (encBytes (xs ++ [b])) = b.toNat + 1
  | [], 0, h => by simp [encBytes] at h
  | [], f + 1, _ => by
    have hb := b.toNat_lt
    have e : encBytes ([] ++ [b]) = b.toNat + 1 := by simp [encBytes]
    rw [e, lastK, Nat.ble_eq.mpr (by omega), Bool.cond_true]
  | x :: xs, 0, h => by simp [encBytes] at h
  | x :: xs, f + 1, h => by
    have hx := x.toNat_lt
    have hp : 0 < encBytes (xs ++ [b]) := by cases xs <;> simp [encBytes]
    have e : encBytes (x :: xs ++ [b]) = x.toNat + 1 + 257 * encBytes (xs ++ [b]) := rfl
    rw [e] at h ⊢
    have hn : Nat.ble (x.toNat + 1 + 257 * encBytes (xs ++ [b])) 256 = false :=
      Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
    have hq : (x.toNat + 1 + 257 * encBytes (xs ++ [b])) / 257 = encBytes (xs ++ [b]) := by omega
    rw [lastK, hn, Bool.cond_false, hq]
    exact lastK_eq b xs f (by omega)

/-- A slot's label ends in `L`. -/
theorem last_got (s : Label) : lastK (labelKey (gotLabel s)) (labelKey (gotLabel s)) = 77 := by
  have e : "@GOTPCREL".toByteArray.data.toList = [64, 71, 79, 84, 80, 67, 82, 69] ++ [76] := by decide +kernel
  have h : labelKey (gotLabel s) = encBytes ((s.toByteArray.data.toList ++ [64, 71, 79, 84, 80, 67, 82, 69]) ++ [76]) := by
    unfold labelKey gotLabel
    rw [String.toByteArray_append, ByteArray.data_append, Array.toList_append, e, List.append_assoc]
  rw [h]
  exact lastK_eq 76 _ _ (Nat.le_refl _)

end Wave0.Cert
