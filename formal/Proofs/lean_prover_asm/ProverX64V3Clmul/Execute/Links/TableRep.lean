module

public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Runtime.HashTableSeg
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# The links' table while `link` changes it: the model

`link` inserts an empty `Vec` for a key and then pushes onto it, so between the two the table holds
an empty entry, which the segment's and the `Mem`'s own representations exclude. The table is
therefore held here as hashbrown's generic one with the lists as its values,
`HashTable.RawTable UInt32 (List Nat)`, holding a map `mp : UInt32 → Option (List Nat)`.

- `rep_some`, `rep_eq`: a table's map is what its full buckets hold.
- `valMap`, `rep_valMap`: other values in the same buckets, the map they make.
- `natMap`, `segT`, `rep_segT`: the same table as the segments' (`Nat` keys); `linksOf mp` its
  links, an absent entry read as empty.
- `setVal`, `rep_setVal`: a full bucket's value replaced; `setSlot_full`: the buckets after an
  insert.
- `gBlocks`: the blocks of the buckets' `Vec`s; `gBlocks_empty` (an empty `Vec` inserted owns
  none), `gBlocks_split` (one bucket's changed), `gBlocks_perm` (the entries moved to other
  buckets).
-/

namespace ProverX64V3Clmul.Execute.Links

open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (foldHash32)

@[expose] public section

variable {K V W : Type}

/-! ## A table's map -/

/-- **A table's map holds what its full buckets do.** -/
theorem rep_some {hash : K → Nat} {g : HashTable.RawTable K V} {mp : K → Option V}
    (hr : g.Rep hash mp) {k : K} {v : V} :
    mp k = some v ↔ ∃ i ≤ g.mask, g.Full i ∧ g.key i = k ∧ g.val i = v := by
  constructor
  · intro h
    obtain ⟨n, -, j, -, hf, hk, -⟩ := hr.reach k v h
    refine ⟨_, Nat.and_le_right, hf, hk, ?_⟩
    have := hr.full _ Nat.and_le_right hf
    rw [hk, h] at this
    exact (Option.some.inj this).symm
  · rintro ⟨i, hi, hf, rfl, rfl⟩
    exact hr.full i hi hf

/-- Two tables whose full buckets each hold what the other's map says hold one map. -/
theorem rep_eq {hash hash' : K → Nat} {g g' : HashTable.RawTable K V} {mp mp' : K → Option V}
    (hr : g.Rep hash mp) (hr' : g'.Rep hash' mp')
    (h : ∀ i ≤ g.mask, g.Full i → mp' (g.key i) = some (g.val i))
    (h' : ∀ i ≤ g'.mask, g'.Full i → mp (g'.key i) = some (g'.val i)) : mp = mp' := by
  funext k
  refine Option.ext fun v ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨i, hi, hf, rfl, rfl⟩ := (rep_some hr).1 hk
    exact h i hi hf
  · obtain ⟨i, hi, hf, rfl, rfl⟩ := (rep_some hr').1 hk
    exact h' i hi hf

/-- Tables of one mask have one probe sequence. -/
theorem probeAt_mask {K' : Type} {g : HashTable.RawTable K V} {g' : HashTable.RawTable K' W}
    (hm : g.mask = g'.mask) (h : Nat) : ∀ n, g.probeAt h n = g'.probeAt h n
  | 0 => by simp only [HashTable.RawTable.probeAt, hm]
  | n + 1 => by simp only [HashTable.RawTable.probeAt, hm, probeAt_mask hm h n]

/-- `g` with the values `w`. -/
def withVal (g : HashTable.RawTable K V) (w : Nat → W) : HashTable.RawTable K W :=
  ⟨g.mask, g.items, g.growth, g.ctrl, g.key, w⟩

open Classical in
/-- The map of `g`'s keys to the values `w` of their buckets. -/
noncomputable def valMap (g : HashTable.RawTable K V) (w : Nat → W) (k : K) : Option W :=
  if h : ∃ i, i ≤ g.mask ∧ g.Full i ∧ g.key i = k then some (w h.choose) else none

theorem valMap_full {hash : K → Nat} {g : HashTable.RawTable K V} {mp : K → Option V}
    (hr : g.Rep hash mp) (w : Nat → W) {i : Nat} (hi : i ≤ g.mask) (hf : g.Full i) :
    valMap g w (g.key i) = some (w i) := by
  have h : ∃ i', i' ≤ g.mask ∧ g.Full i' ∧ g.key i' = g.key i := ⟨i, hi, hf, rfl⟩
  have e : h.choose = i :=
    hr.uniq _ h.choose_spec.1 i hi h.choose_spec.2.1 hf h.choose_spec.2.2
  rw [valMap, dite_eq_left h, e]

theorem valMap_some {g : HashTable.RawTable K V} {w : Nat → W} {k : K} {v : W}
    (h : valMap g w k = some v) : ∃ i ≤ g.mask, g.Full i ∧ g.key i = k ∧ w i = v := by
  unfold valMap at h
  split at h
  · rename_i hx
    exact ⟨_, hx.choose_spec.1, hx.choose_spec.2.1, hx.choose_spec.2.2, Option.some.inj h⟩
  · cases h

/-- **Other values in the same buckets**: the table holds their map. -/
theorem rep_valMap {hash : K → Nat} {g : HashTable.RawTable K V} {mp : K → Option V}
    (hr : g.Rep hash mp) (w : Nat → W) : (withVal g w).Rep hash (valMap g w) := by
  refine ⟨hr.pow2, hr.small, hr.empty, hr.ctrlOk, hr.mirror, fun i hi hf ↦ valMap_full hr w hi hf,
    hr.h2Ok, hr.uniq, fun k v hk ↦ ?_, hr.items, hr.growth⟩
  obtain ⟨i, hi, hf, rfl, -⟩ := valMap_some hk
  obtain ⟨n, hn, j, hj, h1, h2, h3⟩ := hr.reach _ _ (hr.full i hi hf)
  have e : ∀ n, (withVal g w).probeAt (hash (g.key i)) n = g.probeAt (hash (g.key i)) n :=
    probeAt_mask (g := withVal g w) (g' := g) rfl _
  refine ⟨n, hn, j, hj, ?_, ?_, fun n' hn' j' hj' ↦ ?_⟩
  · rw [e]; exact h1
  · rw [e]; exact h2
  · rw [e]; exact h3 n' hn' j' hj'

/-! ## As the segments' table -/

/-- The map with `Nat` keys. -/
def natMap (mp : UInt32 → Option W) (k : Nat) : Option W :=
  if k < 2 ^ 32 then mp (UInt32.ofNat k) else none

theorem natMap_toNat (mp : UInt32 → Option W) (k : UInt32) : natMap mp k.toNat = mp k := by
  rw [natMap, ite_eq_left k.toNat_lt, UInt32.ofNat_toNat]

theorem natMap_some {mp : UInt32 → Option W} {k : Nat} {v : W} (h : natMap mp k = some v) :
    ∃ k' : UInt32, k'.toNat = k ∧ mp k' = some v := by
  unfold natMap at h
  split at h
  · rename_i hk
    exact ⟨UInt32.ofNat k, by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hk, h⟩
  · cases h

/-- The table as the segments' (`Nat` keys, no `growth_left`). -/
def segT (g : HashTable.RawTable UInt32 W) : ProverAsm.Model.Segments.RawTable W :=
  ⟨g.mask, g.items, g.ctrl, fun i ↦ (g.key i).toNat, g.val⟩

/-- **The table as the segments' holds the map with `Nat` keys.** -/
theorem rep_segT {g : HashTable.RawTable UInt32 W} {mp : UInt32 → Option W}
    (hr : g.Rep foldHash32 mp) : (segT g).Rep (natMap mp) := by
  set gN : HashTable.RawTable Nat W :=
    ⟨g.mask, g.items, g.growth, g.ctrl, fun i ↦ (g.key i).toNat, g.val⟩ with hgN
  have h : gN.Rep ProverAsm.Model.Segments.foldHash (natMap mp) := by
    refine ⟨hr.pow2, hr.small, hr.empty, hr.ctrlOk, hr.mirror, fun i hi hf ↦ ?_, hr.h2Ok,
      fun i hi i' hi' hf hf' he ↦ hr.uniq i hi i' hi' hf hf' (UInt32.toNat_inj.mp he),
      fun k v hk ↦ ?_, hr.items, hr.growth⟩
    · exact (natMap_toNat mp (g.key i)).trans (hr.full i hi hf)
    · obtain ⟨k', rfl, hk'⟩ := natMap_some hk
      obtain ⟨n, hn, j, hj, h1, h2, h3⟩ := hr.reach _ _ hk'
      have e : ∀ n, gN.probeAt (ProverAsm.Model.Segments.foldHash k'.toNat) n =
          g.probeAt (foldHash32 k') n := probeAt_mask (g := gN) (g' := g) rfl _
      refine ⟨n, hn, j, hj, ?_, ?_, fun n' hn' j' hj' ↦ ?_⟩
      · rw [e]; exact h1
      · rw [e]; exact congrArg UInt32.toNat h2
      · rw [e]; exact h3 n' hn' j' hj'
  exact h.toSeg

/-- A segments' table holds one map. -/
theorem segRep_unique {t : ProverAsm.Model.Segments.RawTable W} {m1 m2 : Nat → Option W}
    (h1 : t.Rep m1) (h2 : t.Rep m2) : m1 = m2 := by
  have key : ∀ {a b : Nat → Option W}, t.Rep a → t.Rep b → ∀ k v, a k = some v → b k = some v := by
    intro a b ha hb k v hk
    obtain ⟨n, -, j, hj, hc, hkey, -⟩ := ha.reach k v hk
    have hp := t.probeAt_le (ProverAsm.Model.Segments.foldHash k) n
    have hf : (t.ctrl (t.probeAt (ProverAsm.Model.Segments.foldHash k) n + j)).toNat < 0x80 := by
      rw [hc]; exact ProverAsm.Model.Segments.RawTable.h2_lt k
    have e1 := ha.full _ (by omega) hf
    have e2 := hb.full _ (by omega) hf
    rw [hkey] at e1 e2
    rw [e2, ← e1, hk]
  funext k
  exact Option.ext fun v ↦ ⟨key h1 h2 k v, key h2 h1 k v⟩

/-- The links a map holds, an absent entry read as empty. -/
def linksOf (mp : UInt32 → Option (List Nat)) (k : Nat) : List Nat := (natMap mp k).getD []

/-- A key's entry replaced or added, the links with it. -/
theorem linksOf_set (mp : UInt32 → Option (List Nat)) (k : UInt32) (l : List Nat) :
    linksOf (fun k' ↦ if k' = k then some l else mp k') =
      fun c ↦ if c = k.toNat then l else linksOf mp c := by
  funext c
  by_cases hc : c < 2 ^ 32
  · by_cases hk : c = k.toNat
    · subst hk
      simp only [linksOf, natMap_toNat, ↓reduceIte, Option.getD_some]
    · have hne : UInt32.ofNat c ≠ k := fun h ↦ hk (by
        rw [← h, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hc])
      simp only [linksOf, natMap, ite_eq_left hc, ite_eq_right hne, ite_eq_right hk]
  · have hk : c ≠ k.toNat := fun h ↦ hc (h ▸ k.toNat_lt)
    simp only [linksOf, natMap, ite_eq_right hc, ite_eq_right hk]

/-- An absent entry's links. -/
theorem linksOf_none {mp : UInt32 → Option (List Nat)} {k : UInt32} (h : mp k = none) :
    linksOf mp k.toNat = [] := by
  rw [linksOf, natMap_toNat, h]; rfl

theorem linksOf_some {mp : UInt32 → Option (List Nat)} {k : UInt32} {l : List Nat}
    (h : mp k = some l) : linksOf mp k.toNat = l := by
  rw [linksOf, natMap_toNat, h]; rfl

/-! ## A value replaced, an entry inserted -/

/-- Bucket `i`'s value replaced by `v`. -/
def setVal (g : HashTable.RawTable K V) (i : Nat) (v : V) : HashTable.RawTable K V :=
  { g with val := fun j ↦ if j = i then v else g.val j }

/-- **A full bucket's value replaced**: the table holds the map with its key's value replaced. -/
theorem rep_setVal [DecidableEq K] {hash : K → Nat} {g : HashTable.RawTable K V}
    {mp : K → Option V} (hr : g.Rep hash mp) {i : Nat} (hi : i ≤ g.mask) (hf : g.Full i) (v : V) :
    (setVal g i v).Rep hash (fun k ↦ if k = g.key i then some v else mp k) := by
  refine ⟨hr.pow2, hr.small, hr.empty, hr.ctrlOk, hr.mirror, fun j hj hfj ↦ ?_, hr.h2Ok,
    hr.uniq, fun k v' hk ↦ ?_, hr.items, hr.growth⟩
  · show (if g.key j = g.key i then some v else mp (g.key j)) =
      some (if j = i then v else g.val j)
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]
    · have hne : g.key j ≠ g.key i := fun he ↦ hji (hr.uniq j hj i hi hfj hf he)
      rw [ite_eq_right hne, ite_eq_right hji]
      exact hr.full j hj hfj
  · have hk' : ∃ v'', mp k = some v'' := by
      by_cases hki : k = g.key i
      · exact ⟨g.val i, hki ▸ hr.full i hi hf⟩
      · rw [ite_eq_right hki] at hk; exact ⟨v', hk⟩
    obtain ⟨v'', hv''⟩ := hk'
    obtain ⟨n, hn, j, hj, h1, h2, h3⟩ := hr.reach k v'' hv''
    have e : ∀ n, (setVal g i v).probeAt (hash k) n = g.probeAt (hash k) n :=
      probeAt_mask (g := setVal g i v) (g' := g) rfl _
    refine ⟨n, hn, j, hj, ?_, ?_, fun n' hn' j' hj' ↦ ?_⟩
    · rw [e]; exact h1
    · rw [e]; exact h2
    · rw [e]; exact h3 n' hn' j' hj'

/-- Another bucket's byte after an insert. -/
theorem setSlot_ctrl_other {g : HashTable.RawTable K V} (hs : g.Shape) {i j : Nat}
    (hi : i ≤ g.mask) (hj : j ≤ g.mask) (hne : j ≠ i) (k : K) (v : V) (c : UInt8) :
    (g.setSlot i k v c).ctrl j = g.ctrl j := by
  have hn : ¬ (j = i ∨ j = HashTable.RawTable.mirrorPos g.mask i) := by
    rintro (h | h)
    · exact hne h
    · exact (hs.mirrorPos_ne hi hj (Ne.symm hne)).1 h.symm
  simp only [HashTable.RawTable.setSlot, hn, ↓reduceIte]

theorem setSlot_ctrl_self (g : HashTable.RawTable K V) (i : Nat) (k : K) (v : V) (c : UInt8) :
    (g.setSlot i k v c).ctrl i = c := by
  simp only [HashTable.RawTable.setSlot, true_or, ↓reduceIte]

/-- **The full buckets after an insert**: the slot and the ones before. -/
theorem setSlot_full {g : HashTable.RawTable K V} (hs : g.Shape) {i j : Nat} (hi : i ≤ g.mask)
    (hj : j ≤ g.mask) (k : K) (v : V) {c : UInt8} (hc : c.toNat < 0x80) :
    (g.setSlot i k v c).Full j ↔ j = i ∨ g.Full j := by
  by_cases hne : j = i
  · subst hne
    simp only [HashTable.RawTable.Full, setSlot_ctrl_self, hc, true_or]
  · simp only [HashTable.RawTable.Full, setSlot_ctrl_other hs hi hj hne, hne, false_or]

/-! ## The `Vec`s' blocks -/

/-- The full buckets, in increasing order. -/
def fullL (g : HashTable.RawTable K V) : List Nat :=
  (List.range (g.mask + 1)).filter fun i ↦ decide ((g.ctrl i).toNat < 0x80)

/-- **The blocks of the full buckets' `Vec<u32>`s**, `lvh i` bucket `i`'s header. -/
def gBlocks (g : HashTable.RawTable K V) (lvh : Nat → VecHdr) : List Region :=
  (fullL g).flatMap fun i ↦ (lvh i).block 4

theorem mem_fullL {g : HashTable.RawTable K V} {i : Nat} : i ∈ fullL g ↔ i ≤ g.mask ∧ g.Full i := by
  simp only [fullL, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]

theorem fullL_nodup (g : HashTable.RawTable K V) : (fullL g).Nodup := List.nodup_range.filter _

theorem mem_gBlocks {g : HashTable.RawTable K V} {lvh : Nat → VecHdr} {b : Region} :
    b ∈ gBlocks g lvh ↔ ∃ i ≤ g.mask, g.Full i ∧ b ∈ (lvh i).block 4 := by
  simp only [gBlocks, List.mem_flatMap, mem_fullL, and_assoc]

/-- A filtered list's `flatMap`, over the whole list. -/
theorem flatMap_filter' {α β : Type} (p : α → Bool) (f : α → List β) :
    ∀ l : List α, (l.filter p).flatMap f = l.flatMap fun a ↦ if p a then f a else []
  | [] => rfl
  | a :: l => by
    by_cases h : p a <;> simp [h, flatMap_filter' p f l]

/-- **An empty `Vec` inserted owns no block.** -/
theorem gBlocks_empty {g g' : HashTable.RawTable K V} {lvh lvh' : Nat → VecHdr} {i : Nat}
    (hm : g'.mask = g.mask) (hnf : ¬ g.Full i) (he : (lvh' i).cap = 0)
    (h : ∀ j ≤ g.mask, j ≠ i → g'.ctrl j = g.ctrl j ∧ lvh' j = lvh j) :
    gBlocks g' lvh' = gBlocks g lvh := by
  unfold gBlocks fullL
  rw [flatMap_filter', flatMap_filter', hm]
  refine List.flatMap_congr fun j hj ↦ ?_
  have hj' : j ≤ g.mask := Nat.lt_succ_iff.1 (List.mem_range.1 hj)
  by_cases hji : j = i
  · subst hji
    have h0 : (lvh' j).block 4 = [] := by simp only [VecHdr.block, he, ↓reduceIte]
    have hnf' : decide ((g.ctrl j).toNat < 0x80) = false := decide_eq_false hnf
    simp only [h0, hnf', Bool.false_eq_true, ↓reduceIte, ite_self]
  · obtain ⟨h1, h2⟩ := h j hj' hji
    rw [h1, h2]

/-- **One bucket's `Vec` among the blocks**: the others' before and after it. -/
theorem gBlocks_split {g : HashTable.RawTable K V} {i : Nat} (hi : i ≤ g.mask) (hf : g.Full i)
    (lvh : Nat → VecHdr) : ∃ A C : List Region, gBlocks g lvh = A ++ (lvh i).block 4 ++ C ∧
      ∀ (g' : HashTable.RawTable K V) (h' : VecHdr), g'.mask = g.mask → g'.ctrl = g.ctrl →
        gBlocks g' (fun j ↦ if j = i then h' else lvh j) = A ++ h'.block 4 ++ C := by
  obtain ⟨s, t, he⟩ := List.append_of_mem (mem_fullL.2 ⟨hi, hf⟩)
  have hn := fullL_nodup g
  rw [he] at hn
  have hs : ∀ j ∈ s, j ≠ i := by
    rintro j hj rfl
    exact (List.nodup_append.1 hn).2.2 j hj j List.mem_cons_self rfl
  have ht : ∀ j ∈ t, j ≠ i := by
    rintro j hj rfl
    exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 hj
  refine ⟨s.flatMap fun j ↦ (lvh j).block 4, t.flatMap fun j ↦ (lvh j).block 4, ?_,
    fun g' h' hm hc ↦ ?_⟩
  · simp only [gBlocks, he, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  · have he' : fullL g' = s ++ i :: t := by rw [← he]; simp only [fullL, hm, hc]
    simp only [gBlocks, he', List.flatMap_append, List.flatMap_cons, List.append_assoc,
      ↓reduceIte]
    congr 1
    · exact List.flatMap_congr fun j hj ↦ by rw [ite_eq_right (hs j hj)]
    · congr 1
      exact List.flatMap_congr fun j hj ↦ by rw [ite_eq_right (ht j hj)]

/-- **The entries moved to other buckets**: two tables of the same keys, each key's `Vec` header
`H`'s, own the same blocks, in some order. -/
theorem gBlocks_perm {V' : Type} {hash : K → Nat} {g : HashTable.RawTable K V}
    {g' : HashTable.RawTable K V'} {mp : K → Option V} {mp' : K → Option V'} (hr : g.Rep hash mp)
    (hr' : g'.Rep hash mp') (hk : ∀ k, (mp k).isSome ↔ (mp' k).isSome) {lvh lvh' : Nat → VecHdr}
    {H : K → VecHdr} (h : ∀ i ≤ g.mask, g.Full i → lvh i = H (g.key i))
    (h' : ∀ i ≤ g'.mask, g'.Full i → lvh' i = H (g'.key i)) :
    (gBlocks g' lvh').Perm (gBlocks g lvh) := by
  have mk : ∀ {U : Type} {t : HashTable.RawTable K U} {q : K → Option U} {l : Nat → VecHdr},
      (∀ i ≤ t.mask, t.Full i → l i = H (t.key i)) →
      gBlocks t l = ((fullL t).map t.key).flatMap fun k ↦ (H k).block 4 := by
    intro U t q l hl
    rw [List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    obtain ⟨hi, hf⟩ := mem_fullL.1 hi
    rw [hl i hi hf]
  have nd : ∀ {U : Type} {t : HashTable.RawTable K U} {q : K → Option U}, t.Rep hash q →
      ((fullL t).map t.key).Nodup := by
    intro U t q ht
    refine List.Nodup.map_on (fun i hi j hj he ↦ ?_) (fullL_nodup t)
    obtain ⟨hi, hf⟩ := mem_fullL.1 hi
    obtain ⟨hj, hf'⟩ := mem_fullL.1 hj
    exact ht.uniq i hi j hj hf hf' he
  have mem : ∀ {U : Type} {t : HashTable.RawTable K U} {q : K → Option U}, t.Rep hash q →
      ∀ k, k ∈ (fullL t).map t.key ↔ (q k).isSome := by
    intro U t q ht k
    simp only [List.mem_map, mem_fullL, Option.isSome_iff_exists, rep_some ht]
    constructor
    · rintro ⟨i, ⟨hi, hf⟩, hk⟩
      exact ⟨_, i, hi, hf, hk, rfl⟩
    · rintro ⟨-, i, hi, hf, hk, -⟩
      exact ⟨i, ⟨hi, hf⟩, hk⟩
  rw [mk (q := mp') h', mk (q := mp) h]
  refine List.Perm.flatMap_right _ ((List.perm_ext_iff_of_nodup (nd hr') (nd hr)).2 fun k ↦ ?_)
  rw [mem hr', mem hr, hk k]

end

end ProverX64V3Clmul.Execute.Links
