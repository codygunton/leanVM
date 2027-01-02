module

public import ProverAsm.Runtime.X64.LinkedAddrs
import ProverAsm.Heavy

/-!
# `LinkOk` for a layout whose read-only tables may share bytes

`linkOk_of_layout` asks that each table has a section of all its bytes. A linker that merges equal constants gives no such
layout. Here a read-only object is only covered: `T` says which sections hold read-only data, and each byte of the object
is in one of them (`Cover`). `linkOk_of_cover` gives `LinkOk I` from this.

Two ways to a merged table:

- one section of `X` with a label for each of the tables, before the one copy of the bytes (`cover_of_section`). This
  passes `structuralOkExt`;
- sections that the layout cuts where another table starts. Then `T` is "one of the table sections", and `Cover` asks
  for the section of each byte.

The sections do not say that two tables of different bytes are apart, since one can lie in the other. `LinkOk` asks this
only of the objects of a group. So it is a premise on the numbers of the layout, `GroupNum`, which can be evaluated.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **The layout puts the label `l` at `a`**: at any place of a section, not only at its start. -/
def LabelAt (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) (l : Label) (a : Nat) : Prop :=
  ∃ s ∈ lay.rawSectionsExt spec X, ∃ j, s.prog[j]? = some (.label l) ∧ a = s.vaddr + secOffset s j

/-- **The region `r` is in the sections `T`**: its label is in the layout, its end is in one of these sections or at its
end, and so is each of its bytes. The sections can be different ones. -/
def Cover (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr))
    (T : FlatSec Instr ConstExpr → Prop) (r : Rg) : Prop :=
  ∃ a, LabelAt spec lay X r.1 a ∧
    (∃ s ∈ lay.rawSectionsExt spec X, T s ∧ s.vaddr ≤ a + r.2.1 + r.2.2 ∧ a + r.2.1 + r.2.2 ≤ s.vaddr + s.byteLen) ∧
    ∀ x, a + r.2.1 ≤ x → x < a + r.2.1 + r.2.2 →
      ∃ s ∈ lay.rawSectionsExt spec X, T s ∧ s.vaddr ≤ x ∧ x < s.vaddr + s.byteLen

/-- The regions `r` and `r'` are apart, for labels at the addresses `A`. -/
def NumOff (A : Label → Nat) (r r' : Rg) : Prop :=
  A r.1 + r.2.1 + r.2.2 ≤ A r'.1 + r'.2.1 ∨ A r'.1 + r'.2.1 + r'.2.2 ≤ A r.1 + r.2.1

instance (A : Label → Nat) (r r' : Rg) : Decidable (NumOff A r r') := inferInstanceAs (Decidable (_ ∨ _))

/-- **`GroupApart` on the numbers of the layout**, for labels at the addresses `A`: each object ends below `2 ^ 64`, two
tables of different bytes are apart, and so are two words, and a table and a word. -/
def GroupNum (A : Label → Nat) (g : List (Label × List UInt8) × List (Label × Nat)) : Prop :=
  (∀ r ∈ groupRg g, A r.1 + r.2.1 + r.2.2 < 2 ^ 64) ∧
    (g.1.Pairwise fun t t' ↦ t.2 ≠ t'.2 → NumOff A (t.1, 0, t.2.length) (t'.1, 0, t'.2.length)) ∧
    (g.2.Pairwise fun s s' ↦ NumOff A (s.1, s.2, 8) (s'.1, s'.2, 8)) ∧
    ∀ t ∈ g.1, ∀ s ∈ g.2, NumOff A (t.1, 0, t.2.length) (s.1, s.2, 8)

/-- The regions of `I` that have a section of their own, and the runtime's GOT slots. -/
def ownRg (I : Image) : List Rg := gotRg (I.got ++ I.weak) ++ stRg I ++ gotRg runtimeSyms

end

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}
  {T : FlatSec Instr ConstExpr → Prop}

/-- **A label is at its address in the layout**, at any place of a section. -/
theorem labelAt_addr {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {l : Label} {a : Nat} (h : LabelAt spec lay X l a)
    (ha : a < 2 ^ 64) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    (addrOf l).toNat = a := by
  letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨s, hs, j, hj, rfl⟩ := h
  obtain ⟨k, hP, hk⟩ := X64ElfLayout.structuralOkExt_addrOf hX hs
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  have e := (hP.label hj).trans (hk j (Nat.le_of_lt hlt))
  unfold addrOf
  rw [e, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ha

/-- **An object inside one section**, its label at any place `j` of the section. For tables that the linker merged, the
section has the label of each before the one copy of their bytes. -/
theorem cover_of_section {s : FlatSec Instr ConstExpr} (hs : s ∈ lay.rawSectionsExt spec X) (hT : T s) {r : Rg} {j : Nat}
    (hj : s.prog[j]? = some (.label r.1)) (hn : secOffset s j + r.2.1 + r.2.2 ≤ s.byteLen) : Cover spec lay X T r :=
  ⟨_, ⟨s, hs, j, hj, rfl⟩, ⟨s, hs, hT, by omega, by omega⟩, fun x _ _ ↦ ⟨s, hs, hT, by omega, by omega⟩⟩

/-- `Span` gives `Cover`, where the object's own section is in `T`. -/
theorem cover_of_span {r : Rg} (h : Span spec lay X r.1 (r.2.1 + r.2.2))
    (hT : ∀ s rest, s.prog = .label r.1 :: rest → T s) : Cover spec lay X T r := by
  obtain ⟨s, hs, ⟨rest, hp⟩, hn⟩ := h
  have h0 : secOffset s 0 = 0 := rfl
  exact cover_of_section hs (hT s rest hp) (j := 0) (by rw [hp]; rfl) (by omega)

theorem cover_fits {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {r : Rg} (h : Cover spec lay X T r) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    r.Fits := by
  obtain ⟨a, ha, ⟨s, hs, -, -, h2⟩, -⟩ := h
  have := section_lt hX hs
  unfold Rg.Fits Rg.lo
  rw [labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX ha (by omega)]
  omega

/-- **An object in the sections `T` is apart from one with a section of its own that is not in `T`.** -/
theorem cover_off {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {r r' : Rg} (h : Cover spec lay X T r)
    (h' : Span spec lay X r'.1 (r'.2.1 + r'.2.2)) (hT : ∀ s, T s → ∀ rest, s.prog ≠ .label r'.1 :: rest)
    (h0 : 0 < r'.2.2) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    r.Off r' := by
  obtain ⟨a, ha, ⟨s, hs, hTs, h1, h2⟩, hx⟩ := h
  obtain ⟨u, hu, ⟨rest, hp⟩, hn⟩ := h'
  have key : ∀ {t}, t ∈ lay.rawSectionsExt spec X → T t →
      t.vaddr + t.byteLen ≤ u.vaddr ∨ u.vaddr + u.byteLen ≤ t.vaddr := fun {t} ht hTt ↦ by
    have hne : t ≠ u := fun e ↦ hT t hTt rest (e ▸ hp)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
    have hpw := List.pairwise_iff_getElem.mp (X64ElfLayout.structuralOkExt_pairwise hX)
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · exact hpw i j hi hj hij
    · exact absurd rfl hne
    · exact (hpw j i hj hi hij).symm
  have := section_lt hX hs
  have e := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX ha (by omega)
  have e' := section_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hu hp
  unfold Rg.Off Rg.lo
  rw [e, e']
  have hend := key hs hTs
  refine Classical.byContradiction fun hc ↦ ?_
  obtain ⟨t, ht, hTt, t1, t2⟩ := hx (max (a + r.2.1) (u.vaddr + r'.2.1)) (by omega) (by omega)
  have := key ht hTt
  omega

private theorem Rg.at_word [Kraken.Labels] (s : Label × Nat) :
    Rg.at (s.1, s.2, 8) = (addrOf s.1 + BitVec.ofNat 64 s.2, 8) := rfl

private theorem mem_group_table {g : List (Label × List UInt8) × List (Label × Nat)} {t : Label × List UInt8}
    (h : t ∈ g.1) : (t.1, 0, t.2.length) ∈ groupRg g := List.mem_append_left _ (List.mem_map.mpr ⟨t, h, rfl⟩)

private theorem mem_group_word {g : List (Label × List UInt8) × List (Label × Nat)} {s : Label × Nat} (h : s ∈ g.2) :
    (s.1, s.2, 8) ∈ groupRg g := List.mem_append_right _ (List.mem_map.mpr ⟨s, h, rfl⟩)

/-- Two regions that are apart on the numbers of the layout are apart. -/
private theorem at_apart_of_num {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {A : Label → Nat} {r r' : Rg}
    (hr : LabelAt spec lay X r.1 (A r.1)) (hr' : LabelAt spec lay X r'.1 (A r'.1)) (h : A r.1 + r.2.1 + r.2.2 < 2 ^ 64)
    (h' : A r'.1 + r'.2.1 + r'.2.2 < 2 ^ 64) (hn : NumOff A r r') :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    Apart r.at.1 r.at.2 r'.at.1 r'.at.2 := by
  letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
  have e := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hr (by omega)
  have e' := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hr' (by omega)
  refine Rg.at_apart (r := r) (r' := r') ?_ ?_ ?_
  · unfold Rg.Fits Rg.lo
    rw [e]
    exact h
  · unfold Rg.Fits Rg.lo
    rw [e']
    exact h'
  · unfold Rg.Off Rg.lo
    rw [e, e']
    exact hn

/-- **Two objects in sections of two kinds `T` and `U` are apart**, if no section is of both kinds. -/
theorem cover_cover_off {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {U : FlatSec Instr ConstExpr → Prop} {r r' : Rg}
    (h : Cover spec lay X T r) (h' : Cover spec lay X U r') (hTU : ∀ s, T s → ¬ U s) (h0 : 0 < r.2.2)
    (h0' : 0 < r'.2.2) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    r.Off r' := by
  obtain ⟨a, ha, ⟨s, hs, -, -, h2⟩, hx⟩ := h
  obtain ⟨b, hb, ⟨u, hu, -, -, g2⟩, hy⟩ := h'
  have l1 := section_lt hX hs
  have l2 := section_lt hX hu
  have e := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX ha (by omega)
  have e' := labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hb (by omega)
  unfold Rg.Off Rg.lo
  rw [e, e']
  refine Classical.byContradiction fun hc ↦ ?_
  obtain ⟨t, ht, hTt, t1, t2⟩ := hx (max (a + r.2.1) (b + r'.2.1)) (by omega) (by omega)
  obtain ⟨v, hv, hUv, v1, v2⟩ := hy (max (a + r.2.1) (b + r'.2.1)) (by omega) (by omega)
  have hne : t ≠ v := fun e ↦ hTU t hTt (e ▸ hUv)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hpw := List.pairwise_iff_getElem.mp (X64ElfLayout.structuralOkExt_pairwise hX)
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · have := hpw i j hi hj hij
    omega
  · exact absurd rfl hne
  · have := hpw j i hj hi hij
    omega

/-- **`GroupApart` from the numbers of the layout.** -/
theorem groupApart_of_num {Lb Rf tp} (hX : lay.structuralOkExt spec X = true)
    {g : List (Label × List UInt8) × List (Label × Nat)} {A : Label → Nat}
    (hA : ∀ r ∈ groupRg g, LabelAt spec lay X r.1 (A r.1)) (h : GroupNum A g) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    GroupApart g := by
  letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨h0, h1, h2, h3⟩ := h
  have ap : ∀ r ∈ groupRg g, ∀ r' ∈ groupRg g, NumOff A r r' → Apart r.at.1 r.at.2 r'.at.1 r'.at.2 :=
    fun r hr r' hr' h ↦ at_apart_of_num (Lb := Lb) (Rf := Rf) (tp := tp) hX (hA r hr) (hA r' hr') (h0 r hr) (h0 r' hr') h
  refine ⟨h1.imp_of_mem ?_, h2.imp_of_mem ?_, ?_⟩
  · intro t t' ht ht' h hne
    have := ap _ (mem_group_table ht) _ (mem_group_table ht') (h hne)
    rwa [Rg.at_zero, Rg.at_zero] at this
  · intro s s' hs hs' h
    have := ap _ (mem_group_word hs) _ (mem_group_word hs') h
    rwa [Rg.at_word, Rg.at_word] at this
  · intro t ht s hs
    have := ap _ (mem_group_table ht) _ (mem_group_word hs) (h3 t ht s hs)
    rwa [Rg.at_zero, Rg.at_word] at this

/-- **`LinkOk I` where read-only tables may share bytes.** The read-only objects are in the sections `T` (`hro`) and not
empty (`hr0`). The `tls_index`es are in the sections `U` (`ht`), where several can have one address. Each listed GOT
slot and static, and each of the runtime's GOT slots, has a section of its own (`hs`), which is not in `T` or `U`
(`hT`). No section is in both (`hTU`), and no static is empty (`h0`). The alignments hold (`ha`), and the groups are
apart on the layout's numbers (`hg`). -/
theorem linkOk_of_cover {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {U : FlatSec Instr ConstExpr → Prop} {I : Image}
    (N : ImageNames I) (hro : ∀ r ∈ roRg I, Cover spec lay X T r) (hr0 : ∀ r ∈ roRg I, 0 < r.2.2)
    (ht : ∀ r ∈ tlsRg I, Cover spec lay X U r) (hs : ∀ r ∈ ownRg I, Span spec lay X r.1 (r.2.1 + r.2.2))
    (hT : ∀ s, T s ∨ U s → ∀ r ∈ ownRg I, ∀ rest, s.prog ≠ .label r.1 :: rest) (hTU : ∀ s, T s → ¬ U s)
    (h0 : ∀ s ∈ I.statics, 0 < s.2)
    (ha : ∀ a ∈ I.aligns, ∃ v, LabelAt spec lay X a.1 v ∧ v < 2 ^ 64 ∧ v % a.2 = 0)
    (hg : ∀ g ∈ I.groups, ∃ A : Label → Nat, (∀ r ∈ groupRg g, LabelAt spec lay X r.1 (A r.1)) ∧ GroupNum A g) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    LinkOk I := by
  letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
  have mg : ∀ {r}, r ∈ gotRg (I.got ++ I.weak) → r ∈ ownRg I := fun h ↦
    List.mem_append_left _ (List.mem_append_left _ h)
  have ms : ∀ {r}, r ∈ stRg I → r ∈ ownRg I := fun h ↦ List.mem_append_left _ (List.mem_append_right _ h)
  have mr : ∀ {r}, r ∈ gotRg runtimeSyms → r ∈ ownRg I := fun h ↦ List.mem_append_right _ h
  have pos : ∀ r ∈ ownRg I, 0 < r.2.2 := fun r h ↦ by
    simp only [ownRg, gotRg, stRg, List.mem_append, List.mem_map] at h
    rcases h with (⟨_, -, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨_, -, rfl⟩
    · exact Nat.succ_pos _
    · exact h0 s hs
    · exact Nat.succ_pos _
  have tpos : ∀ r ∈ tlsRg I, 0 < r.2.2 := fun r h ↦ by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
    exact Nat.succ_pos _
  -- A read-only object or a `tls_index` against an object with a section, the two against each other, and two of the last.
  have co : ∀ {r r'}, r ∈ roRg I ∨ r ∈ tlsRg I → r' ∈ ownRg I → r.Off r' := fun {r r'} h h' ↦
    h.elim (fun h ↦ cover_off hX (hro r h) (hs r' h') (fun s hTs ↦ hT s (.inl hTs) r' h') (pos r' h'))
      fun h ↦ cover_off hX (ht r h) (hs r' h') (fun s hUs ↦ hT s (.inr hUs) r' h') (pos r' h')
  have rt : ∀ {r r'}, r ∈ roRg I → r' ∈ tlsRg I → r.Off r' := fun {r r'} h h' ↦
    cover_cover_off hX (hro r h) (ht r' h') hTU (hr0 r h) (tpos r' h')
  have ot : ∀ {r r'}, r ∈ ownRg I → r' ∈ ownRg I → r.1 ≠ r'.1 → r.Off r' := fun {r r'} h h' hne ↦
    span_off hX (hs r h) (hs r' h') (.inl hne)
  have fo : ∀ {r}, r ∈ ownRg I → r.Fits := fun {r} h ↦ span_fits (Lb := Lb) (Rf := Rf) (tp := tp) hX (hs r h)
  have fr : ∀ {r}, r ∈ roRg I → r.Fits := fun {r} h ↦ cover_fits hX (hro r h)
  have ft : ∀ {r}, r ∈ tlsRg I → r.Fits := fun {r} h ↦ cover_fits hX (ht r h)
  -- Each region of the image is covered or has a section.
  have cls : ∀ {r}, r ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I →
      (r ∈ roRg I ∨ r ∈ tlsRg I) ∨ r ∈ ownRg I := fun h ↦
    (List.mem_append.mp h).elim (fun h ↦ (List.mem_append.mp h).imp .inl mg) fun h ↦ .inl (.inr h)
  have fit : ∀ {r}, r ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I → r.Fits := fun h ↦
    (cls h).elim (fun h ↦ h.elim fr ft) fo
  have all : ∀ {r : BitVec 64 × Nat}, r ∈ I.fixed ++ I.writable →
      ∃ g ∈ roRg I ++ gotRg (I.got ++ I.weak) ++ tlsRg I ++ stRg I, g.Fits ∧ g.at = r := fun h ↦
    (List.mem_append.mp h).elim
      (fun h ↦ let ⟨g, hg, e⟩ := fixed_at h; ⟨g, List.mem_append_left _ hg, fit hg, e⟩)
      fun h ↦ let ⟨g, hg, e⟩ := writable_at h; ⟨g, List.mem_append_right _ hg, fo (ms hg), e⟩
  refine ⟨fun r h ↦ ?_, fun r h ↦ ?_, fun r h w hw q hq ↦ ?_, fun a h ↦ ?_, fun a h b hb hne ↦ ?_, fun r h l hl ↦ ?_,
    fun l hl r h ↦ ?_, fun g h ↦ ?_⟩
  · obtain ⟨g, -, hf, rfl⟩ := all h
    exact Rg.at_noWrap hf
  · obtain ⟨g, hg, hf, rfl⟩ := all h
    refine Rg.gotApart hf fun s hs' ↦ ⟨fo (mr hs'), ?_⟩
    have hne := N.got g hg s hs'
    rcases List.mem_append.mp hg with hg | hg
    · exact (cls hg).elim (fun h ↦ co h (mr hs')) fun h ↦ ot h (mr hs') hne
    · exact ot (ms hg) (mr hs') hne
  · obtain ⟨g, hg, rfl⟩ := fixed_at h
    obtain ⟨g', hg', rfl⟩ := writable_at hw
    exact Rg.not_both (fit hg) (fo (ms hg'))
      ((cls hg).elim (fun h ↦ co h (ms hg')) fun h ↦ ot h (ms hg') (N.statics g hg g' hg')) hq
  · obtain ⟨v, hv, hlt, hm⟩ := ha a h
    rw [labelAt_addr (Lb := Lb) (Rf := Rf) (tp := tp) hX hv hlt]
    exact hm
  · have key : ∀ c ∈ I.statics, (c.1, 0, c.2) ∈ ownRg I := fun c hc ↦ ms (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have := Rg.at_apart (fo (key a h)) (fo (key b hb)) (ot (key a h) (key b hb) (N.apart a h b hb hne))
    rwa [Rg.at_zero, Rg.at_zero] at this
  · have hl' : (gotLabel l, 0, 8) ∈ gotRg (I.got ++ I.weak) := List.mem_map.mpr ⟨l, hl, rfl⟩
    have key : ∃ g : Rg, g.at = r ∧ g.Fits ∧ g.Off (gotLabel l, 0, 8) := by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨g, hg, e⟩ := readOnly_at h
        exact ⟨g, e, fr hg, co (.inl hg) (mg hl')⟩
      · obtain ⟨g, hg, e⟩ := tls_at h
        exact ⟨g, e, ft hg, co (.inr hg) (mg hl')⟩
    obtain ⟨g, rfl, hf, ho⟩ := key
    have := Rg.at_apart hf (fo (mg hl')) ho
    rwa [Rg.at_zero (gotLabel l)] at this
  · obtain ⟨g, hg, rfl⟩ := readOnly_at h
    have hl' : (l, 0, 16) ∈ tlsRg I := List.mem_map.mpr ⟨l, hl, rfl⟩
    have := Rg.at_apart (ft hl') (fr hg) (rt hg hl').symm
    rwa [Rg.at_zero l] at this
  · obtain ⟨A, hA, hn⟩ := hg g h
    exact groupApart_of_num hX hA hn

end

#guard_axioms labelAt_addr
#guard_axioms cover_of_section
#guard_axioms cover_off
#guard_axioms cover_cover_off
#guard_axioms linkOk_of_cover

end ProverAsm.Runtime.X64
