module

public import Elf.X64.HostExt
public import ProverAsm.Contract.Prove.LoadedImage
import ProverAsm.Heavy

/-!
# The linked addresses of the entry's image, from a checked layout

On the host of a layout, `mkX64HostExt spec lay X hX`:

- `Span spec lay X l n`: a section, checked or of `X`, begins with the label `l` and has at least `n` bytes;
- `section_addr`, `span_noWrap`, `span_off`: the label is at the section's address, its `n` bytes end below `2 ^ 64`, and
  the bytes of two labels are apart;
- `regions_pairwise`, `regions_apart`: the same for lists of regions;
- `linkOk_of_layout`: `LinkOk I`, from `Span` for each object of `I` and four facts on its lists (`ImageNames`).

`Span` holds of a read-only table only where the table's section has all its bytes. So `linkOk_of_layout` does not apply
where the linker merged two tables of `I`, although `LinkOk I` can hold there (`GroupApart`).

The premise `hX` reads no byte of the file. The alignments, and that an address is not `0`, are facts of the layout's
numbers that `hX` does not have: they stay premises on `headAddr`.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Statement (tableRegions)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- A region by name: the label, the offset, the size. -/
abbrev Rg := Label × Nat × Nat

section
variable [Kraken.Labels]

/-- The region's first address. -/
def Rg.lo (r : Rg) : Nat := (addrOf r.1).toNat + r.2.1

/-- The region at its address. -/
def Rg.at (r : Rg) : BitVec 64 × Nat := (addrOf r.1 + BitVec.ofNat 64 r.2.1, r.2.2)

/-- The region ends below `2 ^ 64`. -/
def Rg.Fits (r : Rg) : Prop := r.lo + r.2.2 < 2 ^ 64

/-- The two regions are apart. -/
def Rg.Off (r r' : Rg) : Prop := r.lo + r.2.2 ≤ r'.lo ∨ r'.lo + r'.2.2 ≤ r.lo

end

/-- The read-only objects of the image. -/
def roRg (I : Image) : List Rg :=
  I.tables.map (fun t ↦ (t.1, 0, t.2.length)) ++ I.parts.map (fun p ↦ (p.1, p.2.1, p.2.2.length)) ++
    (I.slots.map (fun s ↦ (s.1, s.2.1, 8)) ++
      (I.jumps.map (fun j ↦ (j.1, 0, 4 * j.2.length)) ++ I.reads.map fun l ↦ (l.1, 0, l.2)))

/-- The GOT slots of the symbols `ls`. -/
def gotRg (ls : List Label) : List Rg := ls.map fun l ↦ (gotLabel l, 0, 8)

/-- The `tls_index`es of the image. -/
def tlsRg (I : Image) : List Rg := I.tls.map fun l ↦ (l, 0, 16)

/-- The writable statics of the image. -/
def stRg (I : Image) : List Rg := I.statics.map fun l ↦ (l.1, 0, l.2)

/-- The objects of a group. -/
def groupRg (g : List (Label × List UInt8) × List (Label × Nat)) : List Rg :=
  g.1.map (fun t ↦ (t.1, 0, t.2.length)) ++ g.2.map fun s ↦ (s.1, s.2, 8)

/-- **A section, checked or of `X`, begins with the label `l` and has at least `n` bytes.** -/
def Span (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) (l : Label) (n : Nat) : Prop :=
  ∃ s ∈ lay.rawSectionsExt spec X, (∃ rest, s.prog = .label l :: rest) ∧ n ≤ s.byteLen

/-- The address of the first section that begins with the label `l`. -/
def headAddr (secs : List (FlatSec Instr ConstExpr)) (l : Label) : Option Nat :=
  secs.findSome? fun s ↦ match s.prog with
    | .label l' :: _ => if l' = l then some s.vaddr else none
    | _ => none

/-- **The facts on the names of the image's lists** that `linkOk_of_layout` needs: two objects of different kinds, two
statics and two objects of a group have different labels, or are apart in one object. -/
structure ImageNames (I : Image) : Prop where
  got : ∀ r ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I, ∀ g ∈ gotRg runtimeSyms, r.1 ≠ g.1
  statics : ∀ r ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I, ∀ w ∈ stRg I, r.1 ≠ w.1
  apart : ∀ a ∈ I.statics, ∀ b ∈ I.statics, a ≠ b → a.1 ≠ b.1
  gotOff : ∀ r ∈ roRg I ++ tlsRg I, ∀ g ∈ gotRg (I.got ++ I.weak), r.1 ≠ g.1
  tls : ∀ r ∈ tlsRg I, ∀ g ∈ roRg I, r.1 ≠ g.1
  groups : ∀ g ∈ I.groups, (groupRg g).Pairwise fun r r' ↦
    r.1 ≠ r'.1 ∨ r.2.1 + r.2.2 ≤ r'.2.1 ∨ r'.2.1 + r'.2.2 ≤ r.2.1

end

public section

/-! ## Regions as numbers -/

section
variable [Host]

theorem Rg.at_lo {r : Rg} (h : r.Fits) : r.at.1.toNat = r.lo := by
  unfold Rg.Fits Rg.lo at h
  unfold Rg.at Rg.lo
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Rg.at_noWrap {r : Rg} (h : r.Fits) : NoWrap r.at.1 r.at.2 := by
  unfold NoWrap
  rw [Rg.at_lo h]
  exact Nat.le_of_lt h

theorem Rg.at_apart {r r' : Rg} (h : r.Fits) (h' : r'.Fits) (ha : r.Off r') : Apart r.at.1 r.at.2 r'.at.1 r'.at.2 := by
  unfold Apart
  rw [Rg.at_lo h, Rg.at_lo h']
  exact ha

theorem Rg.at_zero (l : Label) (n : Nat) : Rg.at (l, 0, n) = (addrOf l, n) := by
  unfold Rg.at
  exact congrArg (·, n) (BitVec.add_zero _)

/-- An address in a region that does not wrap around, as numbers. -/
theorem inRange_lo {r : Rg} (h : r.Fits) {q : BitVec 64} (hq : InRange r.at.1 r.at.2 q) :
    r.lo ≤ q.toNat ∧ q.toNat < r.lo + r.2.2 := by
  have e := Rg.at_lo h
  unfold InRange at hq
  unfold Rg.Fits at h
  rw [BitVec.toNat_sub, e] at hq
  have hq : (2 ^ 64 - r.lo + q.toNat) % 2 ^ 64 < r.2.2 := hq
  have := q.isLt
  omega

/-- No address is in two regions that are apart. -/
theorem Rg.not_both {r r' : Rg} (h : r.Fits) (h' : r'.Fits) (ha : r.Off r') {q : BitVec 64}
    (hq : InRange r.at.1 r.at.2 q) : ¬ InRange r'.at.1 r'.at.2 q := fun hq' ↦ by
  have h1 := inRange_lo h hq
  have h2 := inRange_lo h' hq'
  unfold Rg.Off at ha
  omega

/-- A region apart from each of the runtime's GOT slots. -/
theorem Rg.gotApart {r : Rg} (h : r.Fits) (hg : ∀ g ∈ gotRg runtimeSyms, g.Fits ∧ r.Off g) : GotApart r.at.1 r.at.2 := by
  intro l hl i hi hin
  obtain ⟨h1, h2⟩ := hg (gotLabel l, 0, 8) (List.mem_map.mpr ⟨l, hl, rfl⟩)
  refine Rg.not_both h h1 h2 hin ?_
  rw [Rg.at_zero]
  change InRange (gotAddr l) 8 _
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-! ## The image's regions -/

theorem readOnly_at {I : Image} {r : BitVec 64 × Nat} (h : r ∈ I.readOnly) : ∃ g ∈ roRg I, g.at = r := by
  simp only [Image.readOnly, tableRegions, List.mem_append, List.mem_map] at h
  simp only [roRg, List.mem_append, List.mem_map]
  rcases h with (⟨t, ht, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨s, hs, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩
  · exact ⟨_, .inl (.inl ⟨t, ht, rfl⟩), Rg.at_zero _ _⟩
  · exact ⟨_, .inl (.inr ⟨p, hp, rfl⟩), rfl⟩
  · exact ⟨_, .inr (.inl ⟨s, hs, rfl⟩), rfl⟩
  · exact ⟨_, .inr (.inr (.inl ⟨j, hj, rfl⟩)), Rg.at_zero _ _⟩
  · exact ⟨_, .inr (.inr (.inr ⟨l, hl, rfl⟩)), Rg.at_zero _ _⟩

theorem got_at {ls : List Label} {r : BitVec 64 × Nat} (h : r ∈ ls.map fun l ↦ (gotAddr l, 8)) :
    ∃ g ∈ gotRg ls, g.at = r := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
  exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, Rg.at_zero _ _⟩

theorem tls_at {I : Image} {r : BitVec 64 × Nat} (h : r ∈ I.tls.map fun l ↦ (addrOf l, 16)) :
    ∃ g ∈ tlsRg I, g.at = r := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
  exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, Rg.at_zero _ _⟩

theorem fixed_at {I : Image} {r : BitVec 64 × Nat} (h : r ∈ I.fixed) :
    ∃ g ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I, g.at = r := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨g, hg, e⟩ := readOnly_at h
    exact ⟨g, List.mem_append_left _ (List.mem_append_left _ hg), e⟩
  rcases List.mem_append.mp h with h | h
  · obtain ⟨g, hg, e⟩ := got_at h
    exact ⟨g, List.mem_append_left _ (List.mem_append_right _ hg), e⟩
  · obtain ⟨g, hg, e⟩ := tls_at h
    exact ⟨g, List.mem_append_right _ hg, e⟩

theorem writable_at {I : Image} {r : BitVec 64 × Nat} (h : r ∈ I.writable) : ∃ g ∈ stRg I, g.at = r := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
  exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, Rg.at_zero _ _⟩

theorem group_at (g : List (Label × List UInt8) × List (Label × Nat)) :
    tableRegions g.1 ++ (g.2.map fun s : Label × Nat ↦ (addrOf s.1 + BitVec.ofNat 64 s.2, 8)) =
      (groupRg g).map Rg.at := by
  simp only [groupRg, tableRegions, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ ↦ (Rg.at_zero _ _).symm

end

/-! ## The sections of a checked layout -/

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

private theorem flatSecsOk_lt {l : Sizes} : ∀ {secs : List (FlatSec Instr ConstExpr)} {k : Nat},
    flatSecsOk l secs k = true → ∀ s ∈ secs, s.vaddr + s.byteLen < 2 ^ 64
  | [], _, _, _, hs => absurd hs List.not_mem_nil
  | [s], _, h, s', hs => by
    obtain rfl := List.mem_singleton.mp hs
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  | s1 :: s2 :: rest, _, h, s', hs => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · have := flatSecsOk_lt h.2 s2 List.mem_cons_self
      omega
    · exact flatSecsOk_lt h.2 s' hs

/-- The check of the sections in order, a part of `structuralOkExt`. -/
theorem sections_ok (hX : lay.structuralOkExt spec X = true) :
    flatSecsOk (lay.flatLayoutExt spec X) (lay.sortedSectionsExt spec X) 0 = true := by
  simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true] at hX
  exact hX.1.2

theorem section_lt (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) : s.vaddr + s.byteLen < 2 ^ 64 :=
  flatSecsOk_lt (sections_ok hX) s ((mem_sortByVaddr _ _).mpr hs)

/-- **A section's label is at the section's address.** -/
theorem section_addr {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {s : FlatSec Instr ConstExpr}
    (hs : s ∈ lay.rawSectionsExt spec X) {l : Label} {rest : Program} (hp : s.prog = .label l :: rest) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    (addrOf l).toNat = s.vaddr := by
  have h := X64ElfLayout.structuralOkExt_label (L := Lb) (R := Rf) (tp := tp) hX hs hp
  have hlt := section_lt hX hs
  unfold addrOf
  rw [h, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- `headAddr` is the label's address. -/
theorem headAddr_addr {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {l : Label} {a : Nat}
    (h : headAddr (lay.rawSectionsExt spec X) l = some a) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    (addrOf l).toNat = a := by
  obtain ⟨s, hs, hm⟩ := List.exists_of_findSome?_eq_some h
  split at hm
  · next l' rest hp =>
    split at hm
    · next e =>
      subst e
      cases hm
      exact section_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hs hp
    · cases hm
  · cases hm

/-- A read-only table of the specification is a section of all its bytes. -/
theorem span_rodata (hX : lay.structuralOkExt spec X = true) {t : Label × List UInt8} (ht : t ∈ spec.rodataSecs) :
    Span spec lay X t.1 t.2.length := by
  have hlen : lay.rodataAddrs.length = spec.rodataSecs.length := by
    simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at hX
    exact hX.1.1.1.1.2
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
  have hj' : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by simp [List.length_zip, hlen, hj]
  refine ⟨x64RodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 (lay.rodataAddrs[j]'(by omega)),
    List.mem_append_left X (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.getElem_mem hj', ?_⟩))), ⟨_, rfl⟩, Nat.le_refl _⟩
  simp [List.getElem_zip]

/-- A GOT slot of the layout is a section of 8 bytes. -/
theorem span_got {l : Label} {a : Nat} (h : (l, a) ∈ lay.gotAddrs) : Span spec lay X (gotLabel l) 8 :=
  ⟨x64GotFlatSec l a, List.mem_append_left X (List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.mpr ⟨_, h, rfl⟩))), ⟨_, rfl⟩, Nat.le_refl _⟩

/-- A section of `X`. -/
theorem span_extra {s : FlatSec Instr ConstExpr} (h : s ∈ X) {l : Label} {rest : Program}
    (hp : s.prog = .label l :: rest) {n : Nat} (hn : n ≤ s.byteLen) : Span spec lay X l n :=
  ⟨s, List.mem_append_right _ h, ⟨_, hp⟩, hn⟩

theorem Span.mono {l : Label} {n k : Nat} (h : Span spec lay X l n) (hk : k ≤ n) : Span spec lay X l k :=
  let ⟨s, h1, h2, h3⟩ := h
  ⟨s, h1, h2, Nat.le_trans hk h3⟩

/-- **The bytes of a label's section end below `2 ^ 64`.** -/
theorem span_fits {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {r : Rg} (h : Span spec lay X r.1 (r.2.1 + r.2.2)) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    r.Fits := by
  obtain ⟨s, hs, ⟨_, hp⟩, hn⟩ := h
  have e := section_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hs hp
  have := section_lt hX hs
  unfold Rg.Fits Rg.lo
  rw [e]
  omega

theorem span_noWrap {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {l : Label} {n : Nat} (h : Span spec lay X l n) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    NoWrap (addrOf l) n := by
  letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
  have := Rg.at_noWrap (span_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX (r := (l, 0, n)) (by simpa using h))
  rwa [Rg.at_zero] at this

private theorem pairwise_mem {α : Type _} {R : α → α → Prop} (hsym : ∀ {a b}, R a b → R b a) {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have h := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact h i j hi hj hij
  · exact absurd rfl hne
  · exact hsym (h j i hj hi hij)

/-- **The bytes of two labels are apart.** -/
theorem span_off {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {r r' : Rg} (h : Span spec lay X r.1 (r.2.1 + r.2.2))
    (h' : Span spec lay X r'.1 (r'.2.1 + r'.2.2))
    (hn : r.1 ≠ r'.1 ∨ r.2.1 + r.2.2 ≤ r'.2.1 ∨ r'.2.1 + r'.2.2 ≤ r.2.1) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    r.Off r' := by
  by_cases he : r.1 = r'.1
  · have hn := hn.resolve_left fun h ↦ h he
    unfold Rg.Off Rg.lo
    rw [he]
    omega
  obtain ⟨s, hs, ⟨_, hp⟩, hlen⟩ := h
  obtain ⟨s', hs', ⟨_, hp'⟩, hlen'⟩ := h'
  have hne : s ≠ s' := by
    rintro rfl
    rw [hp] at hp'
    exact he (Kraken.Directive.label.inj (List.cons.inj hp').1)
  have hap := pairwise_mem (fun h ↦ h.symm) (X64ElfLayout.structuralOkExt_pairwise hX) hs hs' hne
  have e := section_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hs hp
  have e' := section_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hs' hp'
  unfold Rg.Off Rg.lo
  rw [e, e']
  omega

/-- **Regions of different labels are pairwise apart.** -/
theorem regions_pairwise {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {L : List (Label × Nat)}
    (hs : ∀ p ∈ L, Span spec lay X p.1 p.2) (hn : (L.map Prod.fst).Nodup) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    (L.map fun p ↦ (addrOf p.1, p.2)).Pairwise fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2 := by
  letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
  refine List.pairwise_map.mpr ((List.pairwise_map.mp hn).imp_of_mem fun {p p'} hp hp' hne ↦ ?_)
  have h : Span spec lay X p.1 (0 + p.2) := by simpa using hs p hp
  have h' : Span spec lay X p'.1 (0 + p'.2) := by simpa using hs p' hp'
  have := Rg.at_apart (r := (p.1, 0, p.2)) (r' := (p'.1, 0, p'.2)) (span_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX h) (span_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX h')
    (span_off hX h h' (.inl hne))
  rwa [Rg.at_zero, Rg.at_zero] at this

/-- **Each region of one list is apart from each of the other.** The conclusion is the shape of `BuildLink`. -/
theorem regions_apart {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {L L' : List (Label × Nat)}
    (hs : ∀ p ∈ L, Span spec lay X p.1 p.2) (hs' : ∀ p ∈ L', Span spec lay X p.1 p.2)
    (hn : ∀ p ∈ L, ∀ p' ∈ L', p.1 ≠ p'.1) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ r ∈ L.map (fun p ↦ (addrOf p.1, p.2)), ∀ v ∈ L'.map (fun p ↦ (addrOf p.1, p.2)), Apart r.1 r.2 v.1 v.2 := by
  letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
  intro r hr v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hv
  have h : Span spec lay X p.1 (0 + p.2) := by simpa using hs p hp
  have h' : Span spec lay X p'.1 (0 + p'.2) := by simpa using hs' p' hp'
  have := Rg.at_apart (r := (p.1, 0, p.2)) (r' := (p'.1, 0, p'.2)) (span_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX h) (span_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX h')
    (span_off hX h h' (.inl (hn p hp p' hp')))
  rwa [Rg.at_zero, Rg.at_zero] at this

/-! ## `LinkOk` -/

/-- **`LinkOk I` on the host of a checked layout**: each object of `I` and each of the runtime's GOT slots is in a
section (`hs`, `hg`), the names are as `ImageNames` says, and the listed alignments hold (`ha`). -/
theorem linkOk_of_layout {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {I : Image} (N : ImageNames I)
    (hs : ∀ r ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I, Span spec lay X r.1 (r.2.1 + r.2.2))
    (hg : ∀ g ∈ I.groups, ∀ r ∈ groupRg g, Span spec lay X r.1 (r.2.1 + r.2.2))
    (hr : ∀ l ∈ runtimeSyms, Span spec lay X (gotLabel l) 8)
    (ha : ∀ a ∈ I.aligns, ∃ v, headAddr (lay.rawSectionsExt spec X) a.1 = some v ∧ v % a.2 = 0) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    LinkOk I := by
  letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
  have hrt : ∀ g ∈ gotRg runtimeSyms, Span spec lay X g.1 (g.2.1 + g.2.2) := fun g hg ↦ by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
    exact hr l hl
  have all : ∀ {r : BitVec 64 × Nat}, r ∈ I.fixed ++ I.writable →
      ∃ g ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I, g.at = r := fun h ↦
    (List.mem_append.mp h).elim (fun h ↦ let ⟨g, hg, e⟩ := fixed_at h; ⟨g, List.mem_append_left _ hg, e⟩)
      fun h ↦ let ⟨g, hg, e⟩ := writable_at h; ⟨g, List.mem_append_right _ hg, e⟩
  have fits := fun {g} hg ↦ span_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX (r := g) (hs g hg)
  refine ⟨fun r h ↦ ?_, fun r h ↦ ?_, fun r h w hw q hq ↦ ?_, fun a h ↦ ?_, fun a h b hb hne ↦ ?_, fun r h l hl ↦ ?_,
    fun l hl r h ↦ ?_, fun g h ↦ ?_⟩
  · obtain ⟨g, hg, rfl⟩ := all h
    exact Rg.at_noWrap (fits hg)
  · obtain ⟨g, hg, rfl⟩ := all h
    exact Rg.gotApart (fits hg) fun s hs' ↦
      ⟨span_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX (hrt s hs'), span_off hX (hs g hg) (hrt s hs') (.inl (N.got g hg s hs'))⟩
  · obtain ⟨g, hg, rfl⟩ := fixed_at h
    obtain ⟨g', hg', rfl⟩ := writable_at hw
    have m := List.mem_append_left (stRg I) hg
    have m' := List.mem_append_right (roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I) hg'
    exact Rg.not_both (fits m) (fits m') (span_off hX (hs g m) (hs g' m') (.inl (N.statics g hg g' hg'))) hq
  · obtain ⟨v, hv, hm⟩ := ha a h
    rw [headAddr_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hv]
    exact hm
  · have key : ∀ c ∈ I.statics, (c.1, 0, c.2) ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I := fun c hc ↦
      List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have := Rg.at_apart (fits (key a h)) (fits (key b hb))
      (span_off hX (hs _ (key a h)) (hs _ (key b hb)) (.inl (N.apart a h b hb hne)))
    rwa [Rg.at_zero, Rg.at_zero] at this
  · obtain ⟨g, hg, rfl⟩ : ∃ g ∈ roRg I ++ tlsRg I, g.at = r := (List.mem_append.mp h).elim
      (fun h ↦ let ⟨g, hg, e⟩ := readOnly_at h; ⟨g, List.mem_append_left _ hg, e⟩)
      fun h ↦ let ⟨g, hg, e⟩ := tls_at h; ⟨g, List.mem_append_right _ hg, e⟩
    have hl' : (gotLabel l, 0, 8) ∈ gotRg (I.got ++ I.weak) := List.mem_map.mpr ⟨l, hl, rfl⟩
    have m : g ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I := by
      simp only [List.mem_append] at hg ⊢
      exact hg.elim (fun h ↦ .inl (.inl (.inl h))) fun h ↦ .inl (.inr h)
    have m' : (gotLabel l, 0, 8) ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I := by
      simp only [List.mem_append]
      exact .inl (.inl (.inr hl'))
    have := Rg.at_apart (fits m) (fits m') (span_off hX (hs g m) (hs _ m') (.inl (N.gotOff g hg _ hl')))
    rwa [Rg.at_zero (gotLabel l)] at this
  · obtain ⟨g, hg, rfl⟩ := readOnly_at h
    have hl' : (l, 0, 16) ∈ tlsRg I := List.mem_map.mpr ⟨l, hl, rfl⟩
    have m : g ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg))
    have m' : (l, 0, 16) ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I :=
      List.mem_append_left _ (List.mem_append_right _ hl')
    have := Rg.at_apart (fits m') (fits m) (span_off hX (hs _ m') (hs g m) (.inl (N.tls _ hl' g hg)))
    rwa [Rg.at_zero l] at this
  · refine .of_pairwise ?_
    rw [group_at]
    exact List.pairwise_map.mpr ((N.groups g h).imp_of_mem fun hr hr' hne ↦
      Rg.at_apart (span_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX (hg g h _ hr)) (span_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX (hg g h _ hr'))
        (span_off hX (hg g h _ hr) (hg g h _ hr') hne))

end

#guard_axioms headAddr_addr
#guard_axioms regions_pairwise
#guard_axioms regions_apart
#guard_axioms linkOk_of_layout

end ProverAsm.Runtime.X64
