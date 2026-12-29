module

public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.SegRun.HashTableErase

/-!
# `Mem::spread`: a cell's links taken out of the table

`self.links.remove(&c)` (`execute.rs:625`) erases the bucket `I` holding `c` from the links'
`RawTable<(u32, Vec<u32>)>`: hashbrown's `erase` (`HashTable.RawTable.erase`) writes `EMPTY` or
`DELETED` (`eraseByte`) at the bucket and its mirror, one item fewer, and the bucket's `Vec` moves
out. On the segments' view of the table (`SegRun`'s `RawTable`, which `MemAt` holds) that is
`eraseT`.

- `erase_congr`: `erase`'s byte and control bytes depend only on the mask and the control bytes, so
  every generic table with the segments' table's mask and bytes erases to `eraseT`'s.
- `rep_eraseT`: the segments' table holding a map, and the generic one (`GenTableAt`), erasing a
  full bucket holds the map without its key.
- `gen_eraseT`: the generic model of the erased table, where memory holds its new header and bytes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt GenTableAt wAgree0 wAgreeLit BytesAt.agree)

@[expose] public section

/-- The segments' table of the links. -/
abbrev LinkT := ProverAsm.Model.Segments.RawTable (List Nat)

/-- The links' table as hashbrown's generic one: what `erase` reads of it, its mask and control
bytes. -/
def genOf (t : LinkT) : HashTable.RawTable Nat (List Nat) := ⟨t.mask, t.items, 0, t.ctrl, t.key, t.val⟩

/-- Whether erasing bucket `I` leaves it `DELETED` (else `EMPTY`, one more to grow into). -/
def eraseDel (t : LinkT) (I : Nat) : Bool := (genOf t).eraseDel I

/-- The byte erasing bucket `I` writes there and at its mirror. -/
def eraseByte (t : LinkT) (I : Nat) : UInt8 := (genOf t).eraseCtrl I

/-- **The links' table with bucket `I` erased**: its byte and its mirror's `eraseByte`, one item
fewer; the keys and values stay. -/
def eraseT (t : LinkT) (I : Nat) : LinkT :=
  { t with items := t.items - 1, ctrl := ((genOf t).erase I).ctrl }

end

public section

open HashTable.RawTable (erase_mask erase_key erase_val erase_items erase_ctrl setCtrl_self
  deleted_not_full empty_not_full)

variable {K V : Type}

/-- **`erase` reads only the mask and the control bytes.** -/
theorem erase_congr {g : HashTable.RawTable K V} {t : LinkT} (hm : g.mask = t.mask)
    (hc : ∀ j, g.ctrl j = t.ctrl j) (I : Nat) :
    g.eraseDel I = eraseDel t I ∧ g.eraseCtrl I = eraseByte t I ∧
      (g.erase I).ctrl = (eraseT t I).ctrl := by
  have hc' : g.ctrl = t.ctrl := funext hc
  have hd : g.eraseDel I = (genOf t).eraseDel I := by
    simp only [genOf, HashTable.RawTable.eraseDel, HashTable.RawTable.runBefore,
      HashTable.RawTable.runAfter, hc', hm]
    rfl
  have he : g.eraseCtrl I = (genOf t).eraseCtrl I := by
    unfold HashTable.RawTable.eraseCtrl
    rw [hd]
  refine ⟨hd, he, ?_⟩
  show (fun j ↦ if j = I ∨ j = HashTable.RawTable.mirrorPos g.mask I then g.eraseCtrl I
      else g.ctrl j) =
    (fun j ↦ if j = I ∨ j = HashTable.RawTable.mirrorPos t.mask I then (genOf t).eraseCtrl I
      else t.ctrl j)
  rw [he, hc', hm]

@[simp] theorem eraseT_mask (t : LinkT) (I : Nat) : (eraseT t I).mask = t.mask := rfl
@[simp] theorem eraseT_key (t : LinkT) (I : Nat) : (eraseT t I).key = t.key := rfl
@[simp] theorem eraseT_val (t : LinkT) (I : Nat) : (eraseT t I).val = t.val := rfl
@[simp] theorem eraseT_items (t : LinkT) (I : Nat) : (eraseT t I).items = t.items - 1 := rfl

/-- The probe sequences of a generic table and a segments' table of one mask agree. -/
theorem probeAt_gen {W : Type} {g : HashTable.RawTable K V}
    {s : ProverAsm.Model.Segments.RawTable W} (hm : g.mask = s.mask) (h : Nat) :
    ∀ n, s.probeAt h n = g.probeAt h n
  | 0 => by
    simp only [ProverAsm.Model.Segments.RawTable.probeAt, HashTable.RawTable.probeAt, hm]
  | n + 1 => by
    simp only [ProverAsm.Model.Segments.RawTable.probeAt, HashTable.RawTable.probeAt, hm,
      probeAt_gen hm h n]

/-- A full byte of the `mask + 16` a group load reads is its bucket's. -/
theorem ctrl_full_of_lt {g : HashTable.RawTable K V} (hs : g.Shape) {i : Nat}
    (hi : i < g.mask + 16) (hf : (g.ctrl i).toNat < 0x80) : g.ctrl i = g.ctrl (i &&& g.mask) := by
  by_cases hle : i ≤ g.mask
  · have := hs.ctrl_full (pos := i) (j := 0) hle (by decide) (by simpa using hf)
    simpa using this
  · have e : g.mask + (i - g.mask) = i := by omega
    have := hs.ctrl_full (pos := g.mask) (j := i - g.mask) le_rfl (by omega) (by rwa [e])
    rwa [e] at this

/-- A full table has at least one item: a full bucket is counted. -/
theorem count_pos_of_full {g : HashTable.RawTable K V} {b : Nat} (hb : b ≤ g.mask)
    (hf : g.Full b) : g.count none ≠ 0 := by
  intro h0
  unfold HashTable.RawTable.count at h0
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
  have := h0 b (List.mem_range.2 (by omega))
  simp only [decide_eq_true_eq] at this
  exact this hf

variable {d d' : DataMem} {a ctrl : BitVec 64} {t : LinkT}

/-- The facts the links' generic model gives of a full bucket `I` and its erasure. -/
structure EraseFacts (t : LinkT) (I : Nat) (g : HashTable.RawTable UInt32 (Vector UInt8 28))
    (mp : UInt32 → Option (Vector UInt8 28)) : Prop where
  mask : g.mask = t.mask
  items : g.items = t.items
  ctrl : ∀ j, g.ctrl j = t.ctrl j
  key : ∀ i, (g.key i).toNat = t.key i
  rep : g.Rep HashTable.foldHash32 mp
  iff : ∀ k, (mp k).isSome ↔ ∃ i ≤ t.mask, (t.ctrl i).toNat < 0x80 ∧ g.key i = k
  hI : I ≤ g.mask
  full : g.Full I

namespace EraseFacts

variable {I : Nat} {g : HashTable.RawTable UInt32 (Vector UInt8 28)}
  {mp : UInt32 → Option (Vector UInt8 28)}

theorem ctrlE (E : EraseFacts t I g mp) (j : Nat) : (g.erase I).ctrl j = (eraseT t I).ctrl j :=
  congrFun (erase_congr E.mask E.ctrl I).2.2 j

/-- A bucket full after the erase: another, full before. -/
theorem full' (E : EraseFacts t I g mp) {b : Nat} (hb : b ≤ t.mask)
    (hfb : ((eraseT t I).ctrl b).toNat < 0x80) : b ≠ I ∧ (t.ctrl b).toNat < 0x80 := by
  have hs := E.rep.shape
  rw [← E.ctrlE] at hfb
  have hbI : b ≠ I := by
    rintro rfl
    rw [erase_ctrl, setCtrl_self] at hfb
    unfold HashTable.RawTable.eraseCtrl at hfb
    split at hfb
    · exact deleted_not_full hfb
    · exact empty_not_full hfb
  refine ⟨hbI, ?_⟩
  rw [erase_ctrl, hs.setCtrl_other E.hI (E.mask ▸ hb) hbI] at hfb
  rwa [← E.ctrl]

/-- Another bucket's byte stays. -/
theorem ctrl_other (E : EraseFacts t I g mp) {b : Nat} (hb : b ≤ t.mask) (hbI : b ≠ I) :
    (eraseT t I).ctrl b = t.ctrl b := by
  rw [← E.ctrlE, erase_ctrl, E.rep.shape.setCtrl_other E.hI (E.mask ▸ hb) hbI, E.ctrl]

/-- Another full bucket holds another key. -/
theorem key_ne (E : EraseFacts t I g mp) {b : Nat} (hb : b ≤ t.mask)
    (hfb : (t.ctrl b).toNat < 0x80) (hbI : b ≠ I) : g.key b ≠ g.key I := fun he ↦
  hbI (E.rep.uniq b (E.mask ▸ hb) I E.hI (by show (g.ctrl b).toNat < _; rw [E.ctrl]; exact hfb)
    E.full he)

theorem key_ne' (E : EraseFacts t I g mp) {b : Nat} (hb : b ≤ t.mask)
    (hfb : (t.ctrl b).toNat < 0x80) (hbI : b ≠ I) : t.key b ≠ t.key I := fun he ↦
  E.key_ne hb hfb hbI (UInt32.toNat_inj.mp (by rw [E.key, E.key, he]))

end EraseFacts

/-- The generic model's facts for a full bucket. -/
theorem eraseFacts (hg : GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d a ctrl t)
    {I : Nat} (hI : I ≤ t.mask) (hf : (t.ctrl I).toNat < 0x80) :
    ∃ g mp, HashTable.RawTableAt 32 HashTable.enc32 d a ctrl g ∧ EraseFacts t I g mp := by
  obtain ⟨g, hat, hm, hit, hc, hk, -, mp, hgr, hiff⟩ := hg
  exact ⟨g, mp, hat, ⟨hm, hit, hc, hk, hgr, hiff, hm ▸ hI,
    by show (g.ctrl I).toNat < 0x80; rw [hc]; exact hf⟩⟩

/-- **The segments' table, its bucket `I` erased, holds the map without `I`'s key.** -/
theorem rep_eraseT {I : Nat} {g : HashTable.RawTable UInt32 (Vector UInt8 28)}
    {mp : UInt32 → Option (Vector UInt8 28)} (E : EraseFacts t I g mp)
    {mpL : Nat → Option (List Nat)} (hr : t.Rep mpL) :
    (eraseT t I).Rep (fun k ↦ if k = t.key I then none else mpL k) := by
  have hs := E.rep.shape
  have hr' := E.rep.erase E.hI E.full
  have hs' := hr'.shape
  have hmE : (g.erase I).mask = t.mask := by rw [erase_mask, E.mask]
  -- A key of the map without `I`'s: a full bucket of the erased generic table, reached.
  have hreach : ∀ k v, (if k = t.key I then none else mpL k) = some v →
      ∃ n < t.mask + 1, ∃ j < 16,
        (g.erase I).Full (((g.erase I).probeAt (ProverAsm.Model.Segments.foldHash k) n + j) &&&
          (g.erase I).mask) ∧
        t.key (((g.erase I).probeAt (ProverAsm.Model.Segments.foldHash k) n + j) &&&
          (g.erase I).mask) = k ∧
        ∀ n' < n, ∀ j' < 16,
          (g.erase I).ctrl ((g.erase I).probeAt (ProverAsm.Model.Segments.foldHash k) n' + j') ≠
            HashTable.ctrlEmpty := by
    intro k v hkv
    have hk' : k ≠ t.key I ∧ mpL k = some v := by
      by_cases h : k = t.key I
      · simp [h] at hkv
      · simp only [h, ↓reduceIte] at hkv; exact ⟨h, hkv⟩
    obtain ⟨n, -, j, hj, hc0, hk0, -⟩ := hr.reach k v hk'.2
    have hpos := ProverAsm.Model.Segments.RawTable.probeAt_le t (ProverAsm.Model.Segments.foldHash k) n
    set B := (t.probeAt (ProverAsm.Model.Segments.foldHash k) n + j) &&& t.mask with hB
    have hfull0 : (t.ctrl (t.probeAt (ProverAsm.Model.Segments.foldHash k) n + j)).toNat < 0x80 := by
      rw [hc0]; exact ProverAsm.Model.Segments.RawTable.h2_lt k
    have hBf : (t.ctrl B).toNat < 0x80 := by
      have := hs.ctrl_full (pos := t.probeAt _ n) (j := j) (E.mask ▸ hpos) hj
        (by rw [E.ctrl]; exact hfull0)
      rw [E.ctrl, E.ctrl, E.mask] at this
      rw [hB, ← this]; exact hfull0
    have hBm : B ≤ t.mask := Nat.and_le_right
    have hgk : (g.key B).toNat = k := by rw [E.key]; exact hk0
    have hne32 : g.key B ≠ g.key I := fun he ↦ hk'.1 (by rw [← hgk, he, E.key])
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((E.iff _).2 ⟨B, hBm, hBf, rfl⟩)
    have hw' : (fun k' ↦ if k' = g.key I then none else mp k') (g.key B) = some w := by
      simp only [hne32, ↓reduceIte, hw]
    obtain ⟨n', hn', j', hj', hfB', hkB', hbef'⟩ := hr'.reach _ _ hw'
    have hh : HashTable.foldHash32 (g.key B) = ProverAsm.Model.Segments.foldHash k := by
      show ProverAsm.Model.Segments.foldHash (g.key B).toNat = _
      rw [hgk]
    rw [hh] at hfB' hkB' hbef'
    refine ⟨n', by rw [hmE] at hn'; exact hn', j', hj', hfB', ?_, hbef'⟩
    rw [← E.key, ← erase_key g I, hkB', hgk]
  refine ⟨fun i hi hfi ↦ ?_, fun k v hkv ↦ ?_, fun h0 k ↦ ?_⟩
  · -- A full byte: its bucket full before, not `I`, its key not `I`'s.
    have hfi' : ((g.erase I).ctrl i).toNat < 0x80 := by rw [E.ctrlE]; exact hfi
    have hb := ctrl_full_of_lt hs' (by rw [hmE]; exact hi) hfi'
    rw [hmE] at hb
    have hbm : i &&& t.mask ≤ t.mask := Nat.and_le_right
    have hfb : ((eraseT t I).ctrl (i &&& t.mask)).toNat < 0x80 := by
      rw [← E.ctrlE, ← hb]; exact hfi'
    obtain ⟨hbI, hfb0⟩ := E.full' hbm hfb
    have hbb : (i &&& t.mask) &&& t.mask = i &&& t.mask := by
      have := hs.and_mask (i &&& t.mask)
      rw [E.mask] at this
      rw [this, Nat.mod_eq_of_lt (by omega)]
    show (if t.key (i &&& t.mask) = t.key I then none else mpL (t.key (i &&& t.mask))) =
      some (t.val (i &&& t.mask))
    simp only [E.key_ne' hbm hfb0 hbI, ↓reduceIte]
    have := hr.full (i &&& t.mask) (by omega) hfb0
    rwa [hbb] at this
  · -- A key's group: the generic one's, at the byte of its bucket.
    obtain ⟨n, hn, j, hj, hfB, hkB, hbef⟩ := hreach k v hkv
    have hP := HashTable.RawTable.probeAt_le (g.erase I) (ProverAsm.Model.Segments.foldHash k) n
    obtain ⟨j'', hj'', hb'', hc''⟩ := hs'.byte_of_bucket hP hj
    have hpa : ∀ n, (eraseT t I).probeAt (ProverAsm.Model.Segments.foldHash k) n =
        (g.erase I).probeAt (ProverAsm.Model.Segments.foldHash k) n :=
      probeAt_gen (hmE.trans (eraseT_mask t I).symm) _
    set X := ((g.erase I).probeAt (ProverAsm.Model.Segments.foldHash k) n + j) &&&
      (g.erase I).mask with hX
    have hkn : (g.key X).toNat = k := by rw [E.key]; exact hkB
    refine ⟨n, hn, j'', hj'', ?_, ?_, fun n2 hn2 j2 hj2 he ↦ ?_⟩
    · rw [hpa, ← E.ctrlE, hc'', hr'.h2Ok _ Nat.and_le_right hfB, erase_key]
      show ProverAsm.Model.Segments.h2 (ProverAsm.Model.Segments.foldHash (g.key X).toNat) = _
      rw [hkn]
    · show t.key ((((eraseT t I).probeAt _ n) + j'') &&& t.mask) = k
      rw [hpa, ← hmE, hb'']
      exact hkB
    · rw [hpa, ← E.ctrlE] at he
      exact hbef n2 hn2 j2 hj2 he
  · -- No item: no key.
    rcases hmk : (if k = t.key I then none else mpL k) with _ | v
    · rfl
    · exfalso
      obtain ⟨n, -, j, -, hfB, -, -⟩ := hreach k v hmk
      have hit : (g.erase I).items = 0 := by
        rw [erase_items, E.items]; exact h0
      rw [hr'.items] at hit
      exact count_pos_of_full Nat.and_le_right hfB hit

/-- **The generic model of the erased table**, where memory holds its new header (`growth_left`
up by one for `EMPTY`, one item fewer), its control bytes, and its other full buckets as before. -/
theorem gen_eraseT {I : Nat} {g : HashTable.RawTable UInt32 (Vector UInt8 28)}
    {mp : UInt32 → Option (Vector UInt8 28)} (hat : HashTable.RawTableAt 32 HashTable.enc32 d a ctrl g)
    (E : EraseFacts t I g mp) (hhdr : AgreeAt d d' a 16)
    (hgrowth : WordAt d' (a + 16#64) 8 (if eraseDel t I then g.growth else g.growth + 1))
    (hitems : WordAt d' (a + 24#64) 8 (t.items - 1))
    (hctrlB : ∀ j < t.mask + 16, d'.get? (ctrl + BitVec.ofNat 64 j) = some ((eraseT t I).ctrl j))
    (hb : ∀ i ≤ t.mask, ((eraseT t I).ctrl i).toNat < 0x80 →
      AgreeAt d d' (HashTable.bucketAt ctrl 32 i) 32) :
    GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d' a ctrl (eraseT t I) := by
  have hr' := E.rep.erase E.hI E.full
  have hmE : (g.erase I).mask = t.mask := by rw [erase_mask, E.mask]
  have hdel := (erase_congr E.mask E.ctrl I).1
  refine ⟨g.erase I, ⟨wAgree0 hat.ptr hhdr (by decide), wAgreeLit 8 hat.mask hhdr (by decide), ?_,
    ?_, hat.align, fun j hj ↦ ?_, fun i hi hfi ↦ ?_⟩, hmE, by rw [erase_items, E.items]; rfl,
    E.ctrlE, fun i ↦ by rw [erase_key]; exact E.key i, fun _ _ _ ↦ trivial, _, hr', fun k ↦ ?_⟩
  · show WordAt d' (a + 16#64) 8 (if g.eraseDel I then g.growth else g.growth + 1)
    rw [hdel]; exact hgrowth
  · show WordAt d' (a + 24#64) 8 (g.items - 1)
    rw [E.items]; exact hitems
  · rw [E.ctrlE]
    exact hctrlB j (by unfold HashTable.ctrlLen at hj; rw [hmE] at hj; exact hj)
  · rw [hmE] at hi
    have hfi' : ((eraseT t I).ctrl i).toNat < 0x80 := by rw [← E.ctrlE]; exact hfi
    obtain ⟨hiI, hfi0⟩ := E.full' hi hfi'
    rw [erase_key, erase_val]
    have hgi : (g.ctrl i).toNat < 0x80 := by rw [E.ctrl]; exact hfi0
    refine BytesAt.agree (hat.elems i (E.mask ▸ hi) hgi) ((hb i hi hfi').sub0 ?_)
    simp [HashTable.enc32, HashTable.u32Bytes]
  · -- The keys of the map without `I`'s: the full buckets but `I`.
    constructor
    · intro hk
      have hkI : k ≠ g.key I := by
        rintro rfl; simp at hk
      have hk0 : (mp k).isSome := by simpa [hkI] using hk
      obtain ⟨i, hi, hfi, rfl⟩ := (E.iff k).1 hk0
      have hiI : i ≠ I := fun h ↦ hkI (by rw [h])
      exact ⟨i, hi, by rw [E.ctrl_other hi hiI]; exact hfi, by rw [erase_key]⟩
    · rintro ⟨i, hi, hfi, rfl⟩
      obtain ⟨hiI, hfi0⟩ := E.full' hi hfi
      rw [erase_key]
      simp only [E.key_ne hi hfi0 hiI, ↓reduceIte]
      exact (E.iff _).2 ⟨i, hi, hfi0, rfl⟩

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
