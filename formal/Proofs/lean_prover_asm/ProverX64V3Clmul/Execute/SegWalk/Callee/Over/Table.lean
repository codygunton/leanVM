module

public import ProverX64V3Clmul.Execute.Links.TableRep
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Moved

/-!
# The overlay's table while `over` changes it

- `OTab d a ctrl g mp`: memory `d` holds at `a` hashbrown's table `g` of the overlay's entries
  (`Over` as values), holding the map `mp`.
- `OTab.of_seg`, `OTab.overlay`, `OTab.gen`: from the representation of a segment's overlay
  (`OverTableAt`, `GenTableAt`), and back.
- `OTab.bytes`, `OTab.rehash`: the table as `reserve_rehash`'s contract has it, its values bytes,
  and back after the call.
- `OTab.agree`: the table where memory agrees; `OTab.insert`: an entry inserted.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (bytesE)
open ProverAsm.Model.Segments (foldHash)
open ProverX64V3Clmul.Execute.SegRun (OverTableAt TableHdrAt CellAt)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt GenTableAt wAgree0 wAgreeLit encOver CellAt.agree
  Mapped.agree)
open ProverX64V3Clmul.Execute.SegWalk.Kit (MovedAt wordMv wordMv0)
open ProverX64V3Clmul.Execute.Links (withVal valMap valMap_full valMap_some rep_valMap rep_some rep_eq
  segRep_unique setSlot_full)

@[expose] public section

/-- An overlay entry. -/
abbrev OverV := ProverAsm.Model.Segments.Over

/-- The overlay's table, its entries as values. -/
abbrev OverG := HashTable.RawTable Nat OverV

/-- **An entry's 48 bytes at `b`**: the key, the cell at `8`, `init` at `40`, `delta` at `44`. -/
def overE (d : DataMem) (b : BitVec 64) (k : Nat) (v : OverV) : Prop :=
  WordAt d b 4 k ∧ Mapped d b 48 ∧ CellAt d (b + 8#64) v.cell ∧ WordAt d (b + 40#64) 4 v.init ∧
    WordAt d (b + 44#64) 4 v.delta

/-- The table as the segments' (no `growth_left`). -/
def segO (g : OverG) : ProverAsm.Model.Segments.RawTable OverV := g.toSeg

/-- **Memory `d` holds the overlay's table `g` at `a`**, its control bytes at `ctrl`, holding `mp`. -/
structure OTab (d : DataMem) (a ctrl : BitVec 64) (g : OverG) (mp : Nat → Option OverV) : Prop where
  tab : HashTable.RawTableAtBy 48 overE d a ctrl g
  rep : g.Rep foldHash mp

end

public section

variable {d d' : DataMem} {a ctrl ctrl' : BitVec 64} {g : OverG} {mp : Nat → Option OverV}

theorem encOver_length (k : Nat) (v : Vector UInt8 44) : (encOver k v).length = 48 := by
  simp [encOver, HashTable.u32Bytes]

/-- An entry's key is a `u32`. -/
theorem overE.key_lt {b : BitVec 64} {k : Nat} {v : OverV} (h : overE d b k v) : k < 2 ^ 32 := by
  have := ProverX64V3Clmul.Pool.Fixups.wordAt_lt h.1
  exact lt_of_lt_of_le this (by decide)

theorem overE.move {b b' : BitVec 64} {k : Nat} {v : OverV} (h : overE d b k v)
    (hm : MovedAt d d' b b' 48) : overE d' b' k v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc := hm.sub (o := 8) (k := 32) (by decide)
  exact ⟨wordMv0 h1 hm (by decide), fun j hj ↦ (hm j hj).symm ▸ h2 j hj,
    ⟨wordMv0 h3.c0 hc (by decide), wordMv 8 h3.c1 hc (by decide), wordMv 16 h3.c2 hc (by decide),
      wordMv 24 h3.count hc (by decide), wordMv 28 h3.state hc (by decide)⟩,
    wordMv 40 h4 hm (by decide), wordMv 44 h5 hm (by decide)⟩

/-- **A segment's overlay, held as `OTab`.** -/
theorem OTab.of_seg {t : ProverAsm.Model.Segments.RawTable OverV} {ov : Nat → Option OverV}
    (h : OverTableAt d a ctrl t ov) (hg : GenTableAt 48 encOver foldHash id d a ctrl t) :
    ∃ g, OTab d a ctrl g ov ∧ segO g = t := by
  obtain ⟨gb, hat, hm, hi, hc, hk, -, mpb, hr, -⟩ := hg
  have hT : segO (withVal gb t.val) = t := by
    obtain ⟨tm, ti, tc, tk, tv⟩ := t
    simp only [id] at hm hi hc hk
    subst hm hi
    obtain rfl : gb.ctrl = tc := funext hc
    obtain rfl : gb.key = tk := funext hk
    rfl
  have hrep := rep_valMap hr t.val
  have hmp : valMap gb t.val = ov := by
    have hs : (segO (withVal gb t.val)).Rep (valMap gb t.val) := hrep.toSeg
    rw [hT] at hs
    exact segRep_unique hs h.rep
  rw [hmp] at hrep
  refine ⟨withVal gb t.val, ⟨⟨hat.ptr, hat.mask, hat.growth, hat.items, hat.align, hat.ctrlBytes,
    fun i hi' hf ↦ ?_⟩, hrep⟩, hT⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.full i (hm ▸ hi') (by rw [← hc]; exact hf)
  have hmap : Mapped d (HashTable.bucketAt ctrl 48 i) 48 := fun j hj ↦ by
    have := hat.elems i hi' hf j (by rw [encOver_length]; exact hj)
    rw [this]; rfl
  have hk' : t.key i = gb.key i := (hk i).symm
  rw [hk'] at h1
  exact ⟨h1, hmap, h2, h3, h4⟩

/-- **The table as the segment's overlay.** -/
theorem OTab.overlay (h : OTab d a ctrl g mp) : OverTableAt d a ctrl (segO g) mp :=
  ⟨⟨h.tab.ptr, h.tab.mask, h.tab.items, h.tab.ctrlBytes⟩, fun i hi hf ↦
    let ⟨h1, _, h3, h4, h5⟩ := h.tab.elems i hi hf
    ⟨h1, h3, h4, h5⟩, h.rep.toSeg⟩

/-- **At most `2^32` entries**: the keys are distinct `u32`s. -/
theorem OTab.items_le (h : OTab d a ctrl g mp) : g.items ≤ 2 ^ 32 := by
  rw [h.rep.items, HashTable.RawTable.count_none_eq]
  generalize hL : (List.range (g.mask + 1)).filter (fun j ↦ decide ((g.ctrl j).toNat < 0x80)) = L
  have hm : ∀ j ∈ L, j ≤ g.mask ∧ g.Full j := fun j hj ↦ by
    rw [← hL] at hj
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
    exact ⟨Nat.le_of_lt_succ (List.mem_range.1 h1), of_decide_eq_true h2⟩
  have hnd : (L.map g.key).Nodup := (hL ▸ List.nodup_range.filter _ : L.Nodup).map_on fun i hi j hj he ↦
    h.rep.uniq i (hm i hi).1 j (hm j hj).1 (hm i hi).2 (hm j hj).2 he
  have key : ∀ N, (∀ j ∈ L, g.key j < N) → L.length ≤ N := fun N hN ↦ by
    have := (hnd.subperm (l₂ := List.range N) fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact List.mem_range.2 (hN j hj)).length_le
    rwa [List.length_map, List.length_range] at this
  exact key _ fun j hj ↦ (h.tab.elems j (hm j hj).1 (hm j hj).2).key_lt

/-! ## As bytes -/

end

@[expose] public section

/-- Bucket `i`'s 44 bytes past the key. -/
def bytesO (d : DataMem) (ctrl : BitVec 64) (i : Nat) : Vector UInt8 44 :=
  Vector.ofFn fun j ↦ (d.get? (HashTable.bucketAt ctrl 48 i + BitVec.ofNat 64 (4 + j.val))).getD 0

end

public section

variable {d d' : DataMem} {a ctrl ctrl' : BitVec 64} {g : OverG} {mp : Nat → Option OverV}

/-- **The table as hashbrown's contracts have it**: each entry its 48 bytes. -/
theorem OTab.bytes (h : OTab d a ctrl g mp) :
    HashTable.RawTableAtBy 48 (bytesE encOver) d a ctrl (withVal g (bytesO d ctrl)) ∧
      (withVal g (bytesO d ctrl)).Rep foldHash (valMap g (bytesO d ctrl)) := by
  refine ⟨⟨h.tab.ptr, h.tab.mask, h.tab.growth, h.tab.items, h.tab.align, h.tab.ctrlBytes,
    fun i hi hf ↦ ?_⟩, rep_valMap h.rep _⟩
  have he := h.tab.elems i hi hf
  have hlt := he.key_lt
  obtain ⟨hk, hmap, -⟩ := he
  show BytesAt d (HashTable.bucketAt ctrl 48 i) (encOver (g.key i) (bytesO d ctrl i))
  intro j hj
  rw [encOver_length] at hj
  have h4 : (HashTable.u32Bytes (UInt32.ofNat (g.key i))).length = 4 := by simp [HashTable.u32Bytes]
  by_cases hj4 : j < 4
  · have := WordAt.byte hk hj4
    simp only [encOver]
    rw [List.getElem_append_left (by omega)]
    simp only [HashTable.u32Bytes, List.getElem_map, List.getElem_range, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt hlt]
    exact this
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hmap j hj)
    have hb' : d.get? (HashTable.bucketAt ctrl 48 i + BitVec.ofNat 64 j) = some b := hb
    simp only [encOver]
    rw [List.getElem_append_right (by omega)]
    simp only [h4, bytesO, Vector.getElem_toList, Vector.getElem_ofFn,
      show 4 + (j - 4) = j by omega, hb', Option.getD_some]

/-- **The table as the segment's generic one.** -/
theorem OTab.gen (h : OTab d a ctrl g mp) : GenTableAt 48 encOver foldHash id d a ctrl (segO g) := by
  obtain ⟨h1, h2⟩ := h.bytes
  refine ⟨_, h1.toAt, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ trivial, _, h2, fun k ↦ ?_⟩
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨i, hi, hf, hk, -⟩ := valMap_some hv
    exact ⟨i, hi, hf, hk⟩
  · rintro ⟨i, hi, hf, rfl⟩
    exact ⟨_, valMap_full h.rep _ hi hf⟩

/-- **The table after `reserve_rehash`**: its entries' bytes moved to other buckets (`gb`, of the
same map of bytes). It holds the map `mp`. -/
theorem OTab.rehash (h : OTab d a ctrl g mp) {gb : HashTable.RawTable Nat (Vector UInt8 44)}
    (hat : HashTable.RawTableAtBy 48 (bytesE encOver) d' a ctrl' gb)
    (hr : gb.Rep foldHash (valMap g (bytesO d ctrl))) :
    ∃ g' : OverG, OTab d' a ctrl' g' mp ∧ g'.mask = gb.mask ∧ g'.growth = gb.growth := by
  -- A full bucket's entry: an old one's bytes.
  have hold : ∀ i ≤ gb.mask, gb.Full i → ∃ i0 ≤ g.mask, g.Full i0 ∧ g.key i0 = gb.key i ∧
      bytesO d ctrl i0 = gb.val i := fun i hi hf ↦ valMap_some (hr.full i hi hf)
  have hold' : ∀ i ≤ g.mask, g.Full i → ∃ i' ≤ gb.mask, gb.Full i' ∧ gb.key i' = g.key i :=
    fun i hi hf ↦ by
      obtain ⟨i', hi', hf', hk', -⟩ := (rep_some hr).1 (valMap_full h.rep (bytesO d ctrl) hi hf)
      exact ⟨i', hi', hf', hk'⟩
  set w : Nat → OverV := fun i ↦ (mp (gb.key i)).getD ⟨.unwritten, 0, 0⟩ with hw
  have hwk : ∀ i ≤ gb.mask, ∀ i0 ≤ g.mask, g.Full i0 → g.key i0 = gb.key i → w i = g.val i0 :=
    fun i _ i0 hi0 hf0 hk0 ↦ by
      rw [hw]; simp only [← hk0, h.rep.full i0 hi0 hf0, Option.getD_some]
  have hrep' := rep_valMap hr w
  have hmp : valMap gb w = mp := by
    refine rep_eq hrep' h.rep (fun i hi hf ↦ ?_) fun i hi hf ↦ ?_
    · obtain ⟨i0, hi0, hf0, hk0, -⟩ := hold i hi hf
      show mp (gb.key i) = some (w i)
      rw [hwk i hi i0 hi0 hf0 hk0, ← hk0]
      exact h.rep.full i0 hi0 hf0
    · obtain ⟨i', hi', hf', hk'⟩ := hold' i hi hf
      rw [← hk', valMap_full hr w hi' hf', hwk i' hi' i hi hf hk'.symm]
  rw [hmp] at hrep'
  refine ⟨withVal gb w, ⟨⟨hat.ptr, hat.mask, hat.growth, hat.items, hat.align, hat.ctrlBytes,
    fun i hi hf ↦ ?_⟩, hrep'⟩, rfl, rfl⟩
  obtain ⟨i0, hi0, hf0, hk0, hb0⟩ := hold i hi hf
  have hmv : MovedAt d d' (HashTable.bucketAt ctrl 48 i0) (HashTable.bucketAt ctrl' 48 i) 48 := by
    intro j hj
    have h0 := h.bytes.1.elems i0 hi0 hf0 j (by rw [encOver_length]; exact hj)
    have h1 := hat.elems i hi hf j (by rw [encOver_length]; exact hj)
    refine h1.trans (Eq.trans ?_ h0.symm)
    show some ((encOver (gb.key i) (gb.val i))[j]'_) =
      some ((encOver (g.key i0) (bytesO d ctrl i0))[j]'_)
    simp only [hk0, hb0]
  have := (h.tab.elems i0 hi0 hf0).move hmv
  show overE d' _ (gb.key i) (w i)
  rw [hwk i hi i0 hi0 hf0 hk0, ← hk0]
  exact this

/-! ## An insert -/

/-- **The table where memory agrees** on its header, its control bytes and its full buckets. -/
theorem OTab.agree (h : OTab d a ctrl g mp) (hhdr : AgreeAt d d' a 32)
    (hctrl : AgreeAt d d' ctrl (HashTable.ctrlLen g.mask))
    (hoth : ∀ j ≤ g.mask, g.Full j → AgreeAt d d' (HashTable.bucketAt ctrl 48 j) 48) :
    OTab d' a ctrl g mp :=
  ⟨⟨wAgree0 h.tab.ptr hhdr (by decide), wAgreeLit 8 h.tab.mask hhdr (by decide),
    wAgreeLit 16 h.tab.growth hhdr (by decide), wAgreeLit 24 h.tab.items hhdr (by decide),
    h.tab.align, fun j hj ↦ (hctrl j hj).trans (h.tab.ctrlBytes j hj),
    fun j hj hf ↦ (h.tab.elems j hj hf).move (hoth j hj hf)⟩, h.rep⟩

/-- **An entry inserted** at the slot `i` that `find_insert_slot` gives for `k`: the header's growth
and items, the slot's control byte and its mirror, the slot's bucket written; the other full buckets
as before. -/
theorem OTab.insert (h : OTab d a ctrl g mp) {k : Nat} (hk : mp k = none) {v : OverV} {i : Nat}
    (hs : g.findInsertSlot (foldHash k) = some i)
    (hgr : g.ctrl i = HashTable.ctrlEmpty → 0 < g.growth) (hhdr : AgreeAt d d' a 16)
    (hgrowth : WordAt d' (a + 16#64) 8 (if g.ctrl i = HashTable.ctrlEmpty then g.growth - 1 else g.growth))
    (hitems : WordAt d' (a + 24#64) 8 (g.items + 1))
    (hctrl : ∀ j < HashTable.ctrlLen g.mask, d'.get? (ctrl + BitVec.ofNat 64 j) =
      some ((g.setSlot i k v (HashTable.h2 (foldHash k))).ctrl j))
    (hent : overE d' (HashTable.bucketAt ctrl 48 i) k v)
    (hoth : ∀ j ≤ g.mask, g.Full j → AgreeAt d d' (HashTable.bucketAt ctrl 48 j) 48) :
    OTab d' a ctrl (g.setSlot i k v (HashTable.h2 (foldHash k)))
      (fun k' ↦ if k' = k then some v else mp k') := by
  have hlt : foldHash k < 2 ^ 64 := ProverAsm.Model.Segments.RawTable.foldHash_lt _
  have hsh := h.rep.shape
  have hi : i ≤ g.mask := (h.rep.findInsertSlot_spec hs).1
  have hc2 := HashTable.RawTable.h2_lt hlt
  refine ⟨⟨wAgree0 h.tab.ptr hhdr (by decide), wAgreeLit 8 h.tab.mask hhdr (by decide), hgrowth,
    hitems, h.tab.align, hctrl, fun j hj hf ↦ ?_⟩, h.rep.insert hk hlt hs hgr⟩
  show overE d' _ (if j = i then k else g.key j) (if j = i then v else g.val j)
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl, ite_eq_left rfl]; exact hent
  · have hf0 : g.Full j := ((setSlot_full hsh hi hj k v hc2).1 hf).resolve_left hji
    rw [ite_eq_right hji, ite_eq_right hji]
    exact (h.tab.elems j hj hf0).move (hoth j hj hf0)

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
