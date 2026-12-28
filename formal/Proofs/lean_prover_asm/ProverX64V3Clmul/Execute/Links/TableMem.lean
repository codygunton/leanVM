module

public import ProverX64V3Clmul.Execute.Links.TableRep
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Moved

/-!
# The links' table while `link` changes it: memory

- `LTab d a ctrl g mp lvh`: memory `d` holds at `a` the table `g` of lists (`TableRep`), holding
  the map `mp`, bucket `i`'s `Vec<u32>` the header `lvh i`.
- `LTab.of_links`, `LTab.links`, `LTab.gen`: from the representation of a segment's and the `Mem`'s
  links (`LinksAt`, `GenTableAt`), and back, no entry empty.
- `LTab.bytes`, `LTab.rehash`: the table as `reserve_rehash`'s contract has it, its values bytes,
  and back after the call.
- `LTab.agree`: the table where memory agrees; `LTab.insert`, `LTab.setVec`: an empty `Vec`
  inserted, a bucket's `Vec` replaced.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Runtime.HashTable (foldHash32 enc32 bytesE)

open ProverX64V3Clmul.Execute.SegRun (LinksAt TableHdrAt linkBucket)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt GenTableAt wAgree0 wAgreeLit wAgreeOff
  VecHdrAt.agree vecHdr_unique Mapped.agree)

open ProverX64V3Clmul.Execute.SegWalk.Kit (MovedAt vecHdr_mv)

@[expose] public section

/-- The links' table, its lists as values. -/
abbrev LinkG := HashTable.RawTable UInt32 (List Nat)

/-- A bucket's key, and its 32 bytes data memory. -/
def keyE (d : DataMem) (b : BitVec 64) (k : UInt32) (_ : List Nat) : Prop :=
  WordAt d b 4 k.toNat ∧ Mapped d b 32

/-- The `u32`s `l` from `p`. -/
def ElemsAt (d : DataMem) (p : BitVec 64) (l : List Nat) : Prop :=
  ∀ j (hj : j < l.length), WordAt d (p + BitVec.ofNat 64 (4 * j)) 4 l[j]

/-- **Memory `d` holds the links' table `g` at `a`**, its control bytes at `ctrl`, holding `mp`:
hashbrown's table, and each full bucket's `Vec<u32>` of header `lvh i` and elements `g.val i`. -/
structure LTab (d : DataMem) (a ctrl : BitVec 64) (g : LinkG) (mp : UInt32 → Option (List Nat))
    (lvh : Nat → VecHdr) : Prop where
  tab : HashTable.RawTableAtBy 32 keyE d a ctrl g
  rep : g.Rep foldHash32 mp
  hdr : ∀ i ≤ g.mask, g.Full i → VecHdrAt d (linkBucket ctrl i + 8#64) (lvh i) (g.val i).length
  elems : ∀ i ≤ g.mask, g.Full i → ElemsAt d (lvh i).ptr (g.val i)

variable {d d' : DataMem} {a ctrl ctrl' : BitVec 64} {g : LinkG}
  {mp : UInt32 → Option (List Nat)} {lvh : Nat → VecHdr}

theorem ElemsAt.agree {p : BitVec 64} {l : List Nat} (h : ElemsAt d p l)
    (ha : AgreeAt d d' p (4 * l.length)) : ElemsAt d' p l :=
  fun j hj ↦ wAgreeOff (h j hj) ha (by omega)

theorem mapped_of_bytesAt {b : BitVec 64} {bs : List UInt8} (h : BytesAt d b bs) :
    Mapped d b bs.length := fun j hj ↦ by rw [h j hj]; rfl

theorem enc32_length (k : UInt32) (v : Vector UInt8 28) : (enc32 k v).length = 32 := by
  simp [enc32, HashTable.u32Bytes]

/-! ## From and to a segment's and the `Mem`'s links -/

/-- **A segment's or the `Mem`'s links' table, held as `LTab`.** -/
theorem LTab.of_links {t : ProverAsm.Model.Segments.RawTable (List Nat)} {links : Nat → List Nat}
    (h : LinksAt d a ctrl t links)
    (hg : GenTableAt 32 enc32 foldHash32 UInt32.toNat d a ctrl t)
    (hv : ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
      VecHdrAt d (linkBucket ctrl i + 8#64) (lvh i) (t.val i).length) :
    ∃ g mp, LTab d a ctrl g mp lvh ∧ segT g = t ∧ linksOf mp = links := by
  obtain ⟨gb, hat, hm, hi, hc, hk, -, mpb, hr, -⟩ := hg
  have hT : segT (withVal gb t.val) = t := by
    obtain ⟨tm, ti, tc, tk, tv⟩ := t
    simp only at hm hi hc hk
    subst hm hi
    obtain rfl : gb.ctrl = tc := funext hc
    obtain rfl : (fun i ↦ (gb.key i).toNat) = tk := funext hk
    rfl
  have hrep := rep_valMap hr t.val
  have hfull : ∀ i ≤ gb.mask, gb.Full i → i ≤ t.mask ∧ (t.ctrl i).toNat < 0x80 := fun i hi hf ↦
    ⟨hm ▸ hi, by rw [← hc]; exact hf⟩
  refine ⟨withVal gb t.val, valMap gb t.val, ⟨⟨hat.ptr, hat.mask, hat.growth, hat.items, hat.align,
    hat.ctrlBytes, fun i hi hf ↦ ⟨?_, ?_⟩⟩, hrep, fun i hi hf ↦ ?_, fun i hi hf j hj ↦ ?_⟩, hT, ?_⟩
  · obtain ⟨hi', hf'⟩ := hfull i hi hf
    have := (h.full i hi' hf').1
    rw [← hk] at this
    exact this
  · have := mapped_of_bytesAt (hat.elems i hi hf)
    rwa [enc32_length] at this
  · obtain ⟨hi', hf'⟩ := hfull i hi hf
    exact hv i hi' hf'
  · obtain ⟨hi', hf'⟩ := hfull i hi hf
    obtain ⟨-, v, hvh, hel⟩ := h.full i hi' hf'
    rw [vecHdr_unique (hv i hi' hf') hvh]
    exact hel j hj
  · obtain ⟨mpL, hrL, hl⟩ := h.rep
    have hs := rep_segT hrep
    rw [hT] at hs
    funext k
    rw [linksOf, segRep_unique hs hrL]
    exact hl k

/-- **The table as the segments' and the `Mem`'s links have it**, no entry empty. -/
theorem LTab.links (h : LTab d a ctrl g mp lvh)
    (hne : ∀ i ≤ g.mask, g.Full i → g.val i ≠ []) : LinksAt d a ctrl (segT g) (linksOf mp) :=
  ⟨⟨h.tab.ptr, h.tab.mask, h.tab.items, h.tab.ctrlBytes⟩, fun i hi hf ↦
    ⟨(h.tab.elems i hi hf).1, lvh i, h.hdr i hi hf, h.elems i hi hf⟩,
    ⟨natMap mp, rep_segT h.rep, fun _ ↦ rfl⟩, hne⟩

/-! ## As bytes -/

/-- Bucket `i`'s 28 bytes past the key. -/
def bytesV (d : DataMem) (ctrl : BitVec 64) (i : Nat) : Vector UInt8 28 :=
  Vector.ofFn fun j ↦ (d.get? (linkBucket ctrl i + BitVec.ofNat 64 (4 + j.val))).getD 0

/-- **The table as hashbrown's contracts have it**: each entry its 32 bytes. -/
theorem LTab.bytes (h : LTab d a ctrl g mp lvh) :
    HashTable.RawTableAtBy 32 (bytesE enc32) d a ctrl (withVal g (bytesV d ctrl)) ∧
      (withVal g (bytesV d ctrl)).Rep foldHash32 (valMap g (bytesV d ctrl)) := by
  refine ⟨⟨h.tab.ptr, h.tab.mask, h.tab.growth, h.tab.items, h.tab.align, h.tab.ctrlBytes,
    fun i hi hf ↦ ?_⟩, rep_valMap h.rep _⟩
  obtain ⟨hk, hmap⟩ := h.tab.elems i hi hf
  show BytesAt d (linkBucket ctrl i) (enc32 (g.key i) (bytesV d ctrl i))
  intro j hj
  rw [enc32_length] at hj
  have h4 : (HashTable.u32Bytes (g.key i)).length = 4 := by simp [HashTable.u32Bytes]
  by_cases hj4 : j < 4
  · have := WordAt.byte hk hj4
    simp only [enc32]
    rw [List.getElem_append_left (by omega)]
    simp only [HashTable.u32Bytes, List.getElem_map, List.getElem_range]
    exact this
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hmap j hj)
    have hb' : d.get? (linkBucket ctrl i + BitVec.ofNat 64 j) = some b := hb
    simp only [enc32]
    rw [List.getElem_append_right (by omega)]
    simp only [h4, bytesV, Vector.getElem_toList, Vector.getElem_ofFn,
      show 4 + (j - 4) = j by omega, hb', Option.getD_some]

/-- **The table as the generic one of the segments' and the `Mem`'s.** -/
theorem LTab.gen (h : LTab d a ctrl g mp lvh) :
    GenTableAt 32 enc32 foldHash32 UInt32.toNat d a ctrl (segT g) := by
  obtain ⟨h1, h2⟩ := h.bytes
  refine ⟨_, h1.toAt, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ trivial, _, h2, fun k ↦ ?_⟩
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨i, hi, hf, hk, -⟩ := valMap_some hv
    exact ⟨i, hi, hf, hk⟩
  · rintro ⟨i, hi, hf, rfl⟩
    exact ⟨_, valMap_full h.rep _ hi hf⟩

/-- **The table after `reserve_rehash`**: its entries' bytes moved to other buckets (`g'`, of the
same map of bytes), the `Vec`s' elements where they were. It holds the map `mp` and owns the same
`Vec`s' blocks, in some order. -/
theorem LTab.rehash (h : LTab d a ctrl g mp lvh)
    {gb : HashTable.RawTable UInt32 (Vector UInt8 28)}
    (hat : HashTable.RawTableAtBy 32 (bytesE enc32) d' a ctrl' gb)
    (hr : gb.Rep foldHash32 (valMap g (bytesV d ctrl)))
    (hag : ∀ i ≤ g.mask, g.Full i → AgreeAt d d' (lvh i).ptr (4 * (g.val i).length)) :
    ∃ (g' : LinkG) (lvh' : Nat → VecHdr), LTab d' a ctrl' g' mp lvh' ∧ g'.mask = gb.mask ∧
      g'.growth = gb.growth ∧ (gBlocks g' lvh').Perm (gBlocks g lvh) := by
  -- A full bucket's entry: an old one's bytes.
  have hold : ∀ i ≤ gb.mask, gb.Full i → ∃ i0 ≤ g.mask, g.Full i0 ∧ g.key i0 = gb.key i ∧
      bytesV d ctrl i0 = gb.val i := fun i hi hf ↦ valMap_some (hr.full i hi hf)
  have hold' : ∀ i ≤ g.mask, g.Full i → ∃ i' ≤ gb.mask, gb.Full i' ∧ gb.key i' = g.key i :=
    fun i hi hf ↦ by
      obtain ⟨i', hi', hf', hk', -⟩ := (rep_some hr).1 (valMap_full h.rep (bytesV d ctrl) hi hf)
      exact ⟨i', hi', hf', hk'⟩
  set H : UInt32 → VecHdr := fun k ↦ (valMap g lvh k).getD ⟨0, 0⟩ with hH
  set w : Nat → List Nat := fun i ↦ (mp (gb.key i)).getD [] with hw
  have hHk : ∀ i ≤ g.mask, g.Full i → lvh i = H (g.key i) := fun i hi hf ↦ by
    rw [hH]; simp only [valMap_full h.rep lvh hi hf, Option.getD_some]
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
  -- A full bucket's 32 bytes, moved.
  have hmv : ∀ i ≤ gb.mask, gb.Full i → ∀ i0 ≤ g.mask, g.Full i0 → g.key i0 = gb.key i →
      bytesV d ctrl i0 = gb.val i → MovedAt d d' (linkBucket ctrl i0) (linkBucket ctrl' i) 32 := by
    intro i hi hf i0 hi0 hf0 hk0 hb0 j hj
    have h0 := h.bytes.1.elems i0 hi0 hf0 j (by rw [enc32_length]; exact hj)
    have h1 := hat.elems i hi hf j (by rw [enc32_length]; exact hj)
    refine h1.trans (Eq.trans ?_ h0.symm)
    show some ((enc32 (gb.key i) (gb.val i))[j]'_) =
      some ((enc32 (g.key i0) (bytesV d ctrl i0))[j]'_)
    simp only [hk0, hb0]
  refine ⟨withVal gb w, fun i ↦ H (gb.key i), ⟨⟨hat.ptr, hat.mask, hat.growth, hat.items, hat.align,
    hat.ctrlBytes, fun i hi hf ↦ ?_⟩, hrep', fun i hi hf ↦ ?_, fun i hi hf ↦ ?_⟩, rfl, rfl,
    gBlocks_perm (H := H) h.rep hrep' (fun _ ↦ Iff.rfl) hHk fun _ _ _ ↦ rfl⟩
  · obtain ⟨i0, hi0, hf0, hk0, hb0⟩ := hold i hi hf
    have hm := hmv i hi hf i0 hi0 hf0 hk0 hb0
    obtain ⟨hkw, hmap⟩ := h.tab.elems i0 hi0 hf0
    rw [hk0] at hkw
    exact ⟨hkw.move (hm.sub0 (by decide)), fun j hj ↦ (hm j hj).symm ▸ hmap j hj⟩
  · obtain ⟨i0, hi0, hf0, hk0, hb0⟩ := hold i hi hf
    have hm := (hmv i hi hf i0 hi0 hf0 hk0 hb0).sub (o := 8) (k := 24) (by decide)
    have hv := vecHdr_mv (h.hdr i0 hi0 hf0) hm
    show VecHdrAt d' (linkBucket ctrl' i + 8#64) (H (gb.key i)) (w i).length
    rw [hwk i hi i0 hi0 hf0 hk0, ← hk0, ← hHk i0 hi0 hf0]
    exact hv
  · obtain ⟨i0, hi0, hf0, hk0, -⟩ := hold i hi hf
    show ElemsAt d' (H (gb.key i)).ptr (w i)
    rw [hwk i hi i0 hi0 hf0 hk0, ← hk0, ← hHk i0 hi0 hf0]
    exact (h.elems i0 hi0 hf0).agree (hag i0 hi0 hf0)

/-! ## An insert, a push -/

/-- The table where memory agrees on another bucket. -/
theorem LTab.bucket_agree (h : LTab d a ctrl g mp lvh) {i : Nat} (hi : i ≤ g.mask) (hf : g.Full i)
    (hb : AgreeAt d d' (linkBucket ctrl i) 32)
    (hv : AgreeAt d d' (lvh i).ptr (4 * (g.val i).length)) :
    keyE d' (linkBucket ctrl i) (g.key i) (g.val i) ∧
      VecHdrAt d' (linkBucket ctrl i + 8#64) (lvh i) (g.val i).length ∧
      ElemsAt d' (lvh i).ptr (g.val i) := by
  obtain ⟨hk, hm⟩ := h.tab.elems i hi hf
  exact ⟨⟨wAgree0 hk hb (by decide), Mapped.agree hm hb⟩,
    VecHdrAt.agree (h.hdr i hi hf) (hb.sub (o := 8) (by decide)), (h.elems i hi hf).agree hv⟩

/-- **The table where memory agrees** on its header, its control bytes, its full buckets and their
`Vec`s' elements. -/
theorem LTab.agree (h : LTab d a ctrl g mp lvh) (hhdr : AgreeAt d d' a 32)
    (hctrl : AgreeAt d d' ctrl (HashTable.ctrlLen g.mask))
    (hoth : ∀ j ≤ g.mask, g.Full j → AgreeAt d d' (linkBucket ctrl j) 32 ∧
      AgreeAt d d' (lvh j).ptr (4 * (g.val j).length)) : LTab d' a ctrl g mp lvh :=
  ⟨⟨wAgree0 h.tab.ptr hhdr (by decide), wAgreeLit 8 h.tab.mask hhdr (by decide),
    wAgreeLit 16 h.tab.growth hhdr (by decide), wAgreeLit 24 h.tab.items hhdr (by decide),
    h.tab.align, fun j hj ↦ (hctrl j hj).trans (h.tab.ctrlBytes j hj),
    fun j hj hf ↦ (h.bucket_agree hj hf (hoth j hj hf).1 (hoth j hj hf).2).1⟩, h.rep,
    fun j hj hf ↦ (h.bucket_agree hj hf (hoth j hj hf).1 (hoth j hj hf).2).2.1,
    fun j hj hf ↦ (h.bucket_agree hj hf (hoth j hj hf).1 (hoth j hj hf).2).2.2⟩

/-- **An empty `Vec` inserted** at the slot `i` that `find_insert_slot` gives for `k`: the header's
growth and items, the slot's control byte and its mirror, the slot's bucket written; the other full
buckets and their `Vec`s as before. -/
theorem LTab.insert (h : LTab d a ctrl g mp lvh) {k : UInt32} (hk : mp k = none) {i : Nat}
    (hs : g.findInsertSlot (foldHash32 k) = some i) (hgr : g.ctrl i = HashTable.ctrlEmpty → 0 < g.growth)
    {v0 : VecHdr} (hhdr : AgreeAt d d' a 16)
    (hgrowth : WordAt d' (a + 16#64) 8
      (if g.ctrl i = HashTable.ctrlEmpty then g.growth - 1 else g.growth))
    (hitems : WordAt d' (a + 24#64) 8 (g.items + 1))
    (hctrl : ∀ j < HashTable.ctrlLen g.mask, d'.get? (ctrl + BitVec.ofNat 64 j) =
      some ((g.setSlot i k [] (HashTable.h2 (foldHash32 k))).ctrl j))
    (hkey : keyE d' (linkBucket ctrl i) k [])
    (hvec : VecHdrAt d' (linkBucket ctrl i + 8#64) v0 0)
    (hoth : ∀ j ≤ g.mask, g.Full j → AgreeAt d d' (linkBucket ctrl j) 32 ∧
      AgreeAt d d' (lvh j).ptr (4 * (g.val j).length)) :
    LTab d' a ctrl (g.setSlot i k [] (HashTable.h2 (foldHash32 k)))
      (fun k' ↦ if k' = k then some [] else mp k') (fun j ↦ if j = i then v0 else lvh j) := by
  have hlt : foldHash32 k < 2 ^ 64 := ProverAsm.Model.Segments.RawTable.foldHash_lt _
  have hsh := h.rep.shape
  have hi : i ≤ g.mask := (h.rep.findInsertSlot_spec hs).1
  have hc2 := HashTable.RawTable.h2_lt hlt
  have hcase : ∀ j ≤ g.mask, (g.setSlot i k [] (HashTable.h2 (foldHash32 k))).Full j → j ≠ i →
      g.Full j := fun j hj hf hne ↦ ((setSlot_full hsh hi hj k [] hc2).1 hf).resolve_left hne
  refine ⟨⟨wAgree0 h.tab.ptr hhdr (by decide), wAgreeLit 8 h.tab.mask hhdr (by decide), hgrowth,
    hitems, h.tab.align, hctrl, fun j hj hf ↦ ?_⟩, h.rep.insert hk hlt hs hgr, fun j hj hf ↦ ?_,
    fun j hj hf ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji
      show keyE d' _ (if j = j then k else g.key j) _
      rw [ite_eq_left rfl]; exact hkey
    · have hf0 := hcase j hj hf hji
      show keyE d' _ (if j = i then k else g.key j) _
      rw [ite_eq_right hji]
      exact (h.bucket_agree hj hf0 (hoth j hj hf0).1 (hoth j hj hf0).2).1
  · show VecHdrAt d' _ (if j = i then v0 else lvh j) (if j = i then [] else g.val j).length
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl, ite_eq_left rfl]; exact hvec
    · have hf0 := hcase j hj hf hji
      rw [ite_eq_right hji, ite_eq_right hji]
      exact (h.bucket_agree hj hf0 (hoth j hj hf0).1 (hoth j hj hf0).2).2.1
  · show ElemsAt d' (if j = i then v0 else lvh j).ptr (if j = i then [] else g.val j)
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji]
      exact fun x hx ↦ absurd hx (Nat.not_lt_zero _)
    · have hf0 := hcase j hj hf hji
      rw [ite_eq_right hji, ite_eq_right hji]
      exact (h.bucket_agree hj hf0 (hoth j hj hf0).1 (hoth j hj hf0).2).2.2

/-- **Bucket `i`'s `Vec` replaced** by one of header `v` and elements `l`: the table's header, its
control bytes, bucket `i`'s key and the other full buckets as before. -/
theorem LTab.setVec (h : LTab d a ctrl g mp lvh) {i : Nat} (hi : i ≤ g.mask) (hf : g.Full i)
    {v : VecHdr} {l : List Nat} (hhdr : AgreeAt d d' a 32)
    (hctrl : AgreeAt d d' ctrl (HashTable.ctrlLen g.mask))
    (hkey : AgreeAt d d' (linkBucket ctrl i) 4) (hmap : Mapped d' (linkBucket ctrl i) 32)
    (hvec : VecHdrAt d' (linkBucket ctrl i + 8#64) v l.length) (hel : ElemsAt d' v.ptr l)
    (hoth : ∀ j ≤ g.mask, g.Full j → j ≠ i → AgreeAt d d' (linkBucket ctrl j) 32 ∧
      AgreeAt d d' (lvh j).ptr (4 * (g.val j).length)) :
    LTab d' a ctrl (setVal g i l) (fun k ↦ if k = g.key i then some l else mp k)
      (fun j ↦ if j = i then v else lvh j) := by
  refine ⟨⟨wAgree0 h.tab.ptr hhdr (by decide), wAgreeLit 8 h.tab.mask hhdr (by decide),
    wAgreeLit 16 h.tab.growth hhdr (by decide), wAgreeLit 24 h.tab.items hhdr (by decide),
    h.tab.align, fun j hj ↦ (hctrl j hj).trans (h.tab.ctrlBytes j hj), fun j hj hfj ↦ ?_⟩,
    rep_setVal h.rep hi hf l, fun j hj hfj ↦ ?_, fun j hj hfj ↦ ?_⟩
  · by_cases hji : j = i
    · subst hji
      exact ⟨wAgree0 (h.tab.elems j hj hfj).1 hkey (by decide), hmap⟩
    · exact (h.bucket_agree hj hfj (hoth j hj hfj hji).1 (hoth j hj hfj hji).2).1
  · show VecHdrAt d' _ (if j = i then v else lvh j) (if j = i then l else g.val j).length
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl, ite_eq_left rfl]; exact hvec
    · rw [ite_eq_right hji, ite_eq_right hji]
      exact (h.bucket_agree hj hfj (hoth j hj hfj hji).1 (hoth j hj hfj hji).2).2.1
  · show ElemsAt d' (if j = i then v else lvh j).ptr (if j = i then l else g.val j)
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji]; exact hel
    · rw [ite_eq_right hji, ite_eq_right hji]
      exact (h.bucket_agree hj hfj (hoth j hj hfj hji).1 (hoth j hj hfj hji).2).2.2

end

end ProverX64V3Clmul.Execute.Links
