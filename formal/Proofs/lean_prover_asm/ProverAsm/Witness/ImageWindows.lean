module

public import ProverAsm.Contract.Prove.LoadedImage
public import ProverAsm.Runtime.LibcWitness.Heap
import ProverAsm.Heavy

/-!
# The combined witness, part 1: the linked addresses from windows

A host for the whole image must meet `LinkOk`: some thousand objects, pairwise conditions among them. This module proves
`LinkOk I` from a layout that is easy to check:

- `Windows`: each label `l` of the image has the window `[A l, A l + W l)`; windows of different labels are apart, and
  they are off the GOT slots, which are in `[lo, hi)`;
- `Fits`: conditions on the lists only. Each object is inside its label's window, no writable static has the label of a
  read-only object, the alignments divide, and the labels of a group are different.

`linkOk` joins them. `idxWindow` is a layout for each image: the windows are `0x4000` bytes, in the order of the labels.
So two different labels are apart with no pairwise check.
-/

namespace ProverAsm.Witness.ImageWindows

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (rgN)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-! ## The labels -/

/-- The labels of the read-only objects. -/
def readOnlyLabels (I : Image) : List Label :=
  (I.tables.map (·.1) ++ I.parts.map (·.1)) ++ (I.slots.map (·.1) ++ (I.jumps.map (·.1) ++ I.reads.map (·.1)))

/-- The labels of the objects that the program only reads, GOT slots aside. -/
def fixedLabels (I : Image) : List Label := readOnlyLabels I ++ I.tls

/-- All labels of the image's objects and of its alignments, GOT slots and thread-locals aside. -/
def labels (I : Image) : List Label := (fixedLabels I ++ I.statics.map (·.1)) ++ I.aligns.map (·.1)

theorem fixed_labels {I : Image} {l : Label} (h : l ∈ fixedLabels I) : l ∈ labels I :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem static_labels {I : Image} {s : Label × Nat} (h : s ∈ I.statics) : s.1 ∈ labels I :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, h, rfl⟩))

theorem align_labels {I : Image} {a : Label × Nat} (h : a ∈ I.aligns) : a.1 ∈ labels I :=
  List.mem_append_right _ (List.mem_map.mpr ⟨a, h, rfl⟩)

/-! ## The conditions -/

/-- **The layout**: the labels `L` at `A`, each with `W` bytes of its own, and the GOT slots of `gs` at `G`. -/
structure Windows [Kraken.Labels] (L gs : List Label) (A W G : Label → Nat) (lo hi : Nat) : Prop where
  addr : ∀ l ∈ L, addrOf l = BitVec.ofNat 64 (A l)
  top : ∀ l ∈ L, A l + W l ≤ 2 ^ 32
  got : ∀ l ∈ L, A l + W l ≤ lo ∨ hi ≤ A l
  apart : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → A a + W a ≤ A b ∨ A b + W b ≤ A a
  slot : ∀ l ∈ gs ++ runtimeSyms, gotAddr l = BitVec.ofNat 64 (G l) ∧ lo ≤ G l ∧ G l + 8 ≤ hi
  slots : ∀ a ∈ gs, ∀ b ∈ runtimeSyms, G a + 8 ≤ G b ∨ G b + 8 ≤ G a
  slotTop : hi ≤ 2 ^ 32

/-- **The lists fit the windows**: conditions on the lists, for an image `I` and the windows' addresses and sizes. -/
structure Fits (I : Image) (A W : Label → Nat) : Prop where
  tables : ∀ t ∈ I.tables, t.2.length ≤ W t.1
  parts : ∀ p ∈ I.parts, p.2.1 + p.2.2.length ≤ W p.1
  slots : ∀ s ∈ I.slots, s.2.1 + 8 ≤ W s.1
  jumps : ∀ j ∈ I.jumps, 4 * j.2.length ≤ W j.1
  reads : ∀ r ∈ I.reads, r.2 ≤ W r.1
  tls : ∀ l ∈ I.tls, 16 ≤ W l
  tlsOff : ∀ l ∈ I.tls, l ∉ readOnlyLabels I
  statics : ∀ s ∈ I.statics, s.2 ≤ W s.1
  off : ∀ s ∈ I.statics, s.1 ∉ fixedLabels I
  once : ∀ a ∈ I.statics, ∀ b ∈ I.statics, a.1 = b.1 → a = b
  align : ∀ a ∈ I.aligns, A a.1 % a.2 = 0
  groupTables : ∀ g ∈ I.groups, (∀ t ∈ g.1, t ∈ I.tables) ∧ (g.1.map (·.1)).Nodup
  groupSlots : ∀ g ∈ I.groups, (∀ s ∈ g.2, s.1 ∈ fixedLabels I ∧ s.2 + 8 ≤ W s.1) ∧ (g.2.map (·.1)).Nodup
  groupApart : ∀ g ∈ I.groups, ∀ t ∈ g.1, ∀ s ∈ g.2, t.1 ≠ s.1

/-! ## The linked addresses -/

section
variable [Kraken.Labels] {I : Image} {A W G : Label → Nat} {lo hi : Nat}

omit [Kraken.Labels] in
theorem toNat_ofNat {B : Nat} (h : B < 2 ^ 64) : (BitVec.ofNat 64 B).toNat = B := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The region `r` is inside the window of `l`. -/
def Inside (A W : Label → Nat) (l : Label) (r : BitVec 64 × Nat) : Prop :=
  ∃ B, r.1 = BitVec.ofNat 64 B ∧ A l ≤ B ∧ B + r.2 ≤ A l + W l

theorem inside_at {l : Label} {o n : Nat} (h : addrOf l = BitVec.ofNat 64 (A l)) (hn : o + n ≤ W l) :
    Inside A W l (addrOf l + BitVec.ofNat 64 o, n) :=
  ⟨A l + o, by rw [h, ← BitVec.ofNat_add], Nat.le_add_right _ _, by show A l + o + n ≤ A l + W l; omega⟩

theorem inside_zero {l : Label} {n : Nat} (h : addrOf l = BitVec.ofNat 64 (A l)) (hn : n ≤ W l) :
    Inside A W l (addrOf l, n) := ⟨A l, h, Nat.le_refl _, Nat.add_le_add_left hn _⟩

/-- **A read-only object** is inside the window of its label. -/
theorem readOnly_inside (hP : Windows (labels I) (I.got ++ I.weak) A W G lo hi) (hF : Fits I A W)
    {r : BitVec 64 × Nat} (hr : r ∈ I.readOnly) : ∃ l ∈ readOnlyLabels I, Inside A W l r := by
  have ha : ∀ {l}, l ∈ readOnlyLabels I → addrOf l = BitVec.ofNat 64 (A l) := fun hl =>
    hP.addr _ (fixed_labels (List.mem_append_left _ hl))
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      have hl : t.1 ∈ readOnlyLabels I := List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
      exact ⟨t.1, hl, inside_zero (ha hl) (hF.tables t ht)⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have hl : p.1 ∈ readOnlyLabels I := List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      exact ⟨p.1, hl, inside_at (ha hl) (hF.parts p hp)⟩
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      have hl : s.1 ∈ readOnlyLabels I := List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
      exact ⟨s.1, hl, inside_at (ha hl) (hF.slots s hs)⟩
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        have hl : j.1 ∈ readOnlyLabels I := List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, hj, rfl⟩)))
        exact ⟨j.1, hl, inside_zero (ha hl) (hF.jumps j hj)⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        have hl : s.1 ∈ readOnlyLabels I := List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)))
        exact ⟨s.1, hl, inside_zero (ha hl) (hF.reads s hs)⟩

/-- **A `tls_index`** is inside the window of its label. -/
theorem tls_inside (hP : Windows (labels I) (I.got ++ I.weak) A W G lo hi) (hF : Fits I A W) {l : Label}
    (hl : l ∈ I.tls) : l ∈ fixedLabels I ∧ Inside A W l (addrOf l, 16) :=
  have hl' : l ∈ fixedLabels I := List.mem_append_right _ hl
  ⟨hl', inside_zero (hP.addr _ (fixed_labels hl')) (hF.tls l hl)⟩

/-- **A region that the program only reads** is inside the window of a read-only object, or a listed GOT slot. -/
theorem fixed_inside (hP : Windows (labels I) (I.got ++ I.weak) A W G lo hi) (hF : Fits I A W)
    {r : BitVec 64 × Nat} (hr : r ∈ I.fixed) :
    (∃ l ∈ fixedLabels I, Inside A W l r) ∨ ∃ l ∈ I.got ++ I.weak, r = (gotAddr l, 8) := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨l, hl, h⟩ := readOnly_inside hP hF hr
    exact .inl ⟨l, List.mem_append_left _ hl, h⟩
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact .inr ⟨l, hl, rfl⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact .inl ⟨l, tls_inside hP hF hl⟩

/-- A writable static is inside its label's window. -/
theorem static_inside (hP : Windows (labels I) (I.got ++ I.weak) A W G lo hi) (hF : Fits I A W)
    {s : Label × Nat} (hs : s ∈ I.statics) : Inside A W s.1 (addrOf s.1, s.2) :=
  inside_zero (hP.addr _ (static_labels hs)) (hF.statics s hs)

/-- A region inside a window does not wrap around and is off the runtime's GOT slots. -/
theorem inside_ok (hP : Windows (labels I) (I.got ++ I.weak) A W G lo hi) {l : Label} (hl : l ∈ labels I)
    {r : BitVec 64 × Nat} (h : Inside A W l r) : NoWrap r.1 r.2 ∧ GotApart r.1 r.2 := by
  obtain ⟨B, e, h1, h2⟩ := h
  have ht := hP.top l hl
  refine ⟨?_, fun s hs i hi hin => ?_⟩
  · unfold NoWrap
    rw [e, toNat_ofNat (by omega)]
    omega
  · obtain ⟨eg, g1, g2⟩ := hP.slot s (List.mem_append_right _ hs)
    have h3 := hP.slotTop
    rw [e, eg, ← BitVec.ofNat_add] at hin
    have hb := rgN hin (by omega)
    rw [toNat_ofNat (by omega)] at hb
    rcases hP.got l hl with h | h <;> omega

/-- A region inside a window ends below `2 ^ 64`. -/
theorem inside_below (hP : Windows (labels I) (I.got ++ I.weak) A W G lo hi) {l : Label} (hl : l ∈ labels I)
    {r : BitVec 64 × Nat} (h : Inside A W l r) : r.1.toNat + r.2 < 2 ^ 64 := by
  obtain ⟨B, e, h1, h2⟩ := h
  have ht := hP.top l hl
  rw [e, toNat_ofNat (by omega)]
  omega

/-- Regions inside the windows of two different labels are apart. -/
theorem inside_apart (hP : Windows (labels I) (I.got ++ I.weak) A W G lo hi) {a b : Label} (ha : a ∈ labels I)
    (hb : b ∈ labels I) (hab : a ≠ b) {r r' : BitVec 64 × Nat} (h : Inside A W a r) (h' : Inside A W b r') :
    Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨B, e, h1, h2⟩ := h
  obtain ⟨B', e', h1', h2'⟩ := h'
  have t1 := hP.top a ha
  have t2 := hP.top b hb
  unfold Apart
  rw [e, e', toNat_ofNat (by omega), toNat_ofNat (by omega)]
  rcases hP.apart a ha b hb hab with h | h <;> omega

/-- **The linked addresses of the whole image**, from a layout in windows. -/
theorem linkOk (hP : Windows (labels I) (I.got ++ I.weak) A W G lo hi) (hF : Fits I A W) : LinkOk I := by
  have hst : ∀ {r}, r ∈ I.writable → ∃ s ∈ I.statics, r = (addrOf s.1, s.2) := fun hr => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact ⟨s, hs, rfl⟩
  have hok : ∀ r ∈ I.fixed ++ I.writable, NoWrap r.1 r.2 ∧ GotApart r.1 r.2 := fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · rcases fixed_inside hP hF hr with ⟨l, hl, hin⟩ | ⟨l, hl, rfl⟩
      · exact inside_ok hP (fixed_labels hl) hin
      · obtain ⟨e, g1, g2⟩ := hP.slot l (List.mem_append_left _ hl)
        have ht := hP.slotTop
        refine ⟨?_, fun s hs i hi hin => ?_⟩
        · show NoWrap (gotAddr l) 8
          unfold NoWrap
          rw [e, toNat_ofNat (by omega)]
          omega
        · have hin : InRange (gotAddr l) 8 (gotAddr s + BitVec.ofNat 64 i) := hin
          obtain ⟨e', g1', g2'⟩ := hP.slot s (List.mem_append_right _ hs)
          rw [e, e', ← BitVec.ofNat_add] at hin
          have hb := rgN hin (by omega)
          rw [toNat_ofNat (by omega)] at hb
          rcases hP.slots l hl s hs with h | h <;> omega
    · obtain ⟨s, hs, rfl⟩ := hst hr
      exact inside_ok hP (static_labels hs) (static_inside hP hF hs)
  have hbl : ∀ r ∈ I.fixed ++ I.writable, r.1.toNat + r.2 < 2 ^ 64 := fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · rcases fixed_inside hP hF hr with ⟨l, hl, hin⟩ | ⟨l, hl, rfl⟩
      · exact inside_below hP (fixed_labels hl) hin
      · obtain ⟨e, g1, g2⟩ := hP.slot l (List.mem_append_left _ hl)
        have ht := hP.slotTop
        show (gotAddr l).toNat + 8 < 2 ^ 64
        rw [e, toNat_ofNat (by omega)]
        omega
    · obtain ⟨s, hs, rfl⟩ := hst hr
      exact inside_below hP (static_labels hs) (static_inside hP hF hs)
  exact {
    noWrap := fun r hr => (hok r hr).1
    below := hbl
    got := fun r hr => (hok r hr).2
    off := fun r hr w hw q hq hq' => by
      obtain ⟨s, hs, rfl⟩ := hst hw
      obtain ⟨B', e', h1', h2'⟩ := static_inside hP hF hs
      have t2 := hP.top _ (static_labels hs)
      have e' : addrOf s.1 = BitVec.ofNat 64 B' := e'
      have h2' : B' + s.2 ≤ A s.1 + W s.1 := h2'
      have hq' : InRange (addrOf s.1) s.2 q := hq'
      rw [e'] at hq'
      have hb' := rgN hq' (by omega)
      rcases fixed_inside hP hF hr with ⟨l, hl, B, e, h1, h2⟩ | ⟨l, hl, rfl⟩
      · have t1 := hP.top _ (fixed_labels hl)
        rw [e] at hq
        have hb := rgN hq (by omega)
        have hne : l ≠ s.1 := fun he => hF.off s hs (he ▸ hl)
        rcases hP.apart l (fixed_labels hl) s.1 (static_labels hs) hne with h | h <;> omega
      · obtain ⟨e, g1, g2⟩ := hP.slot l (List.mem_append_left _ hl)
        have ht := hP.slotTop
        have hq : InRange (gotAddr l) 8 q := hq
        rw [e] at hq
        have hb := rgN hq (by omega)
        rcases hP.got _ (static_labels hs) with h | h <;> omega
    align := fun a ha => by
      have t := hP.top _ (align_labels ha)
      rw [hP.addr _ (align_labels ha), toNat_ofNat (by omega)]
      exact hF.align a ha
    apart := fun a ha b hb hab =>
      inside_apart hP (static_labels ha) (static_labels hb) (fun he => hab (hF.once a ha b hb he))
        (static_inside hP hF ha) (static_inside hP hF hb)
    gotOff := fun r hr l hl => by
      obtain ⟨a, ha, B, e, h1, h2⟩ : ∃ a ∈ fixedLabels I, Inside A W a r := by
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨a, ha, h⟩ := readOnly_inside hP hF hr
          exact ⟨a, List.mem_append_left _ ha, h⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
          exact ⟨a, tls_inside hP hF ha⟩
      have hw := fixed_labels ha
      obtain ⟨eg, g1, g2⟩ := hP.slot l (List.mem_append_left _ hl)
      have t1 := hP.top _ hw
      have t2 := hP.slotTop
      unfold Apart
      rw [e, eg, toNat_ofNat (by omega), toNat_ofNat (by omega)]
      rcases hP.got _ hw with h | h <;> omega
    tlsOff := fun l hl r hr => by
      obtain ⟨a, ha, h⟩ := readOnly_inside hP hF hr
      obtain ⟨hl', h'⟩ := tls_inside hP hF hl
      exact inside_apart hP (fixed_labels hl') (fixed_labels (List.mem_append_left _ ha))
        (fun he => hF.tlsOff l hl (he ▸ ha)) h' h
    groups := fun g hg => by
      obtain ⟨ht, hn⟩ := hF.groupTables g hg
      obtain ⟨hs, hn'⟩ := hF.groupSlots g hg
      have hT : ∀ t ∈ g.1, t.1 ∈ labels I ∧ Inside A W t.1 (addrOf t.1, t.2.length) := fun t h => by
        have hl : t.1 ∈ labels I := fixed_labels (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht t h, rfl⟩))))
        exact ⟨hl, inside_zero (hP.addr _ hl) (hF.tables t (ht t h))⟩
      have hS : ∀ s ∈ g.2, s.1 ∈ labels I ∧ Inside A W s.1 (addrOf s.1 + BitVec.ofNat 64 s.2, 8) := fun s h =>
        ⟨fixed_labels (hs s h).1, inside_at (hP.addr _ (fixed_labels (hs s h).1)) (hs s h).2⟩
      refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_, List.pairwise_map.mpr ?_, ?_⟩
      · exact (List.pairwise_map.mp hn).imp_of_mem fun ha hb hab =>
          inside_apart hP (hT _ ha).1 (hT _ hb).1 hab (hT _ ha).2 (hT _ hb).2
      · exact (List.pairwise_map.mp hn').imp_of_mem fun ha hb hab =>
          inside_apart hP (hS _ ha).1 (hS _ hb).1 hab (hS _ ha).2 (hS _ hb).2
      · intro r hr r' hr'
        obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
        obtain ⟨s, h', rfl⟩ := List.mem_map.mp hr'
        exact inside_apart hP (hT t h).1 (hS s h').1 (hF.groupApart g hg t h s h') (hT t h).2 (hS s h').2 }

end

/-! ## A layout for each list of labels -/

/-- The address of `l`: the windows start at 16 MiB, one after the other in the order of `L`. -/
def idxAddr (L : List Label) (l : Label) : Nat := 0x1000000 + 0x4000 * L.idxOf l

/-- **Two different labels are apart**, with no check of the list. -/
theorem idxAddr_apart {L : List Label} {a b : Label} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    idxAddr L a + 0x4000 ≤ idxAddr L b ∨ idxAddr L b + 0x4000 ≤ idxAddr L a := by
  have hne : L.idxOf a ≠ L.idxOf b := fun he => hab (by
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
    have h1' : L[L.idxOf a]? = some a := by rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ha), h1]
    have h2' : L[L.idxOf b]? = some b := by rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hb), h2]
    exact Option.some.inj (h1'.symm.trans ((congrArg (fun i ↦ L[i]?) he).trans h2')))
  unfold idxAddr
  omega

/-- **The windows of a host** that puts the labels at `idxAddr` and the GOT slots at `G` below 16 MiB. -/
theorem idxWindows [Kraken.Labels] {L gs : List Label} {G : Label → Nat} {lo hi : Nat} (hlen : L.length ≤ 0x20000)
    (hhi : hi ≤ 0x1000000) (haddr : ∀ l ∈ L, addrOf l = BitVec.ofNat 64 (idxAddr L l))
    (hslot : ∀ l ∈ gs ++ runtimeSyms, gotAddr l = BitVec.ofNat 64 (G l) ∧ lo ≤ G l ∧ G l + 8 ≤ hi)
    (hslots : ∀ a ∈ gs, ∀ b ∈ runtimeSyms, G a + 8 ≤ G b ∨ G b + 8 ≤ G a) :
    Windows L gs (idxAddr L) (fun _ ↦ 0x4000) G lo hi where
  addr := haddr
  top l hl := by
    have := List.idxOf_lt_length_of_mem hl
    show idxAddr L l + 0x4000 ≤ 2 ^ 32
    unfold idxAddr
    omega
  got _ _ := .inr (by unfold idxAddr; omega)
  apart _ ha _ hb hab := idxAddr_apart ha hb hab
  slot := hslot
  slots := hslots
  slotTop := by omega

/-- An alignment that divides `0x4000` holds at each window. -/
theorem idxAddr_align (L : List Label) (l : Label) {n : Nat} (h : n ∣ 0x4000) : idxAddr L l % n = 0 := by
  unfold idxAddr
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans h ⟨0x400, rfl⟩) (Nat.dvd_mul_right_of_dvd h _))

end

#guard_axioms linkOk
#guard_axioms idxWindows
#guard_axioms idxAddr_align

end ProverAsm.Witness.ImageWindows
