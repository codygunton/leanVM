module

public import ProverX64V3Clmul.Shim.StartK.FGDh

/-!
# The hint map after `insert` of a new key

`insert`'s contract (`HintsInsertSpec`) gives the table after it only as a `RawTable` holding the
map with one more key (`Rep`), in the same block. The full buckets of a table holding a map are its
keys, each once (`keys_nodup`, `mem_keys`), so:
- `insert_keys`, `insert_flatMap`: the new table's full buckets are the old ones and one more, up to
  order;
- `hintsBlocks_full`: the hint map's blocks are its full buckets' lists' (`listBlocks`), then the
  table's;
- `map_insert`: the hint map after `insert` of the run's list at a new `pc`, its blocks the old ones
  and the list's (`MapHolds`).
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Model.End
open ProverAsm.Model.End.Repr (RHintAt VecBody elemAddr)
open ProverAsm.Model.Execute (RHint)

@[expose] public section

/-! ## A table's full buckets -/

/-- **A table's full buckets**, by index. -/
def fullIdx (t : RawTable UInt32 VecWords) : List Nat :=
  (List.range (t.mask + 1)).filter fun i ↦ decide (t.Full i)

theorem count_none (t : RawTable UInt32 VecWords) : t.count none = (fullIdx t).length := rfl

theorem mem_fullIdx {t : RawTable UInt32 VecWords} {i : Nat} :
    i ∈ fullIdx t ↔ i ≤ t.mask ∧ t.Full i := by
  unfold fullIdx
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

section
variable {hash : UInt32 → Nat} {t : RawTable UInt32 VecWords} {mp : UInt32 → Option VecWords}

/-- A table holding a map holds each key in one full bucket. -/
theorem keys_nodup (h : t.Rep hash mp) : ((fullIdx t).map t.key).Nodup :=
  List.Nodup.map_on (fun i hi j hj he ↦ by
      obtain ⟨hi1, hi2⟩ := mem_fullIdx.mp hi
      obtain ⟨hj1, hj2⟩ := mem_fullIdx.mp hj
      exact h.uniq i hi1 j hj1 hi2 hj2 he)
    (List.nodup_range.filter _)

/-- **A table's full buckets' keys are the map's.** -/
theorem mem_keys (h : t.Rep hash mp) {k : UInt32} :
    k ∈ (fullIdx t).map t.key ↔ (mp k).isSome := by
  constructor
  · intro hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hi1, hi2⟩ := mem_fullIdx.mp hi
    rw [h.full i hi1 hi2]
    rfl
  · intro hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨n, -, j, -, hf, hk, -⟩ := h.reach k v hv
    exact List.mem_map.mpr ⟨_, mem_fullIdx.mpr ⟨Nat.and_le_right, hf⟩, hk⟩

theorem val_of (h : t.Rep hash mp) {i : Nat} (hi : i ∈ fullIdx t) : mp (t.key i) = some (t.val i) :=
  let ⟨h1, h2⟩ := mem_fullIdx.mp hi
  h.full i h1 h2

variable {hash' : UInt32 → Nat} {t' : RawTable UInt32 VecWords} {mp' : UInt32 → Option VecWords}
  {key : UInt32} {v : VecWords}

/-- **The full buckets' keys after an insertion** of a new key: the old ones and the key. -/
theorem insert_keys (h : t.Rep hash mp) (h' : t'.Rep hash' mp')
    (hmp : ∀ k, mp' k = if k = key then some v else mp k) (hn : mp key = none) :
    ((fullIdx t').map t'.key).Perm ((fullIdx t).map t.key ++ [key]) := by
  refine (List.perm_ext_iff_of_nodup (keys_nodup h') (List.Nodup.append (keys_nodup h)
    (List.nodup_singleton _) fun a ha hb ↦ ?_)).mpr fun k ↦ ?_
  · rw [List.mem_singleton] at hb
    subst hb
    have := (mem_keys h).mp ha
    rw [hn] at this
    exact absurd this (by decide)
  · rw [mem_keys h', hmp, List.mem_append, mem_keys h, List.mem_singleton]
    by_cases hk : k = key
    · simp [hk]
    · simp [hk]

/-- **The full buckets' values after an insertion** of a new key, through `f`: the old ones' and the
new value's, up to order. -/
theorem insert_flatMap {β : Type} (f : VecWords → List β) (h : t.Rep hash mp) (h' : t'.Rep hash' mp')
    (hmp : ∀ k, mp' k = if k = key then some v else mp k) (hn : mp key = none) :
    ((fullIdx t').flatMap (fun i ↦ f (t'.val i))).Perm
      ((fullIdx t).flatMap (fun i ↦ f (t.val i)) ++ f v) := by
  let g : UInt32 → List β := fun k ↦ f ((mp' k).getD v)
  have e' : (fullIdx t').flatMap (fun i ↦ f (t'.val i)) = ((fullIdx t').map t'.key).flatMap g := by
    rw [List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    show f (t'.val i) = f ((mp' (t'.key i)).getD v)
    rw [val_of h' hi]
    rfl
  have e : (fullIdx t).flatMap (fun i ↦ f (t.val i)) = ((fullIdx t).map t.key).flatMap g := by
    rw [List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hk : t.key i ≠ key := fun he ↦ by
      have := val_of h hi
      rw [he, hn] at this
      cases this
    show f (t.val i) = f ((mp' (t.key i)).getD v)
    rw [hmp, ite_eq_right hk, val_of h hi]
    rfl
  have hg : g key = f v := by
    show f ((mp' key).getD v) = f v
    rw [hmp, ite_eq_left rfl]
    rfl
  rw [e', e, ← hg]
  have := (insert_keys h h' hmp hn).flatMap_right g
  rwa [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at this

end

/-! ## The hint map's blocks -/

section
variable {d : DataMem} {a ctrl : BitVec 64} {t : RawTable UInt32 VecWords}

theorem bucketFull_eq (hraw : RawTableAtBy 32 hintE d a ctrl t) {i : Nat} (hi : i ≤ t.mask) :
    bucketFull d ctrl i = decide (t.Full i) := by
  unfold bucketFull
  rw [hraw.ctrlBytes i (by unfold ctrlLen; omega)]
  simp [RawTable.Full]

/-- The full buckets, read from the control bytes. -/
theorem filter_full (hraw : RawTableAtBy 32 hintE d a ctrl t) :
    (List.range (t.mask + 1)).filter (bucketFull d ctrl) = fullIdx t :=
  List.filter_congr fun i hi ↦ bucketFull_eq hraw (by have := List.mem_range.mp hi; omega)

/-- A full bucket's blocks: its list's. -/
theorem bucket_blocks (hraw : RawTableAtBy 32 hintE d a ctrl t) {i : Nat} (hi : i ≤ t.mask)
    (hf : t.Full i) :
    bucketBlocks d (ctrl - BitVec.ofNat 64 (32 * (i + 1))) =
      listBlocks d (t.val i).1 (t.val i).2.1 (t.val i).2.2 := by
  obtain ⟨-, h1, h2, h3⟩ := hraw.elems i hi hf
  unfold ProverAsm.Runtime.HashTable.bucketAt at h1 h2 h3
  rw [fieldOf_succ] at h1 h2 h3
  unfold bucketBlocks listBlocks
  rw [h1, h2, h3]

/-- **The hint map's blocks**: its full buckets' lists', then the table's. -/
theorem hintsBlocks_full (hraw : RawTableAtBy 32 hintE d a ctrl t) (hm : t.mask ≠ 0)
    (hitems : t.items = (fullIdx t).length) :
    hintsBlocks d a = (fullIdx t).flatMap (fun i ↦ listBlocks d (t.val i).1 (t.val i).2.1 (t.val i).2.2) ++
      [(ctrl - BitVec.ofNat 64 (32 * (t.mask + 1)), 33 * (t.mask + 1) + 16)] := by
  obtain ⟨hc, -, h1, -, h3⟩ := raw_fields hraw
  unfold hintsBlocks
  simp only [h1, hc, hm, ↓reduceIte]
  unfold fullBuckets
  rw [filter_full hraw, h3, hitems, List.take_length]
  refine congrArg (· ++ _) (List.flatMap_congr fun i hi ↦ ?_)
  obtain ⟨hi1, hi2⟩ := mem_fullIdx.mp hi
  exact bucket_blocks hraw hi1 hi2

end

/-! ## `insert` of the run's list -/

/-- **The hint map after `insert` of a list at a new `pc`**: the old table at `d` holding `m`, the
new one at `d'` holding the map with the key `pc` too, in the same block, its keys' words kept; the
old buckets' lists' blocks the same in `d'`, the new one at `(cap, p, len)` holding `acc`. Then the
map holds `m` and `(pc, acc)`, and its blocks are the old ones and the list's. -/
theorem map_insert [Kraken.Labels] {c : SC} {d d' : DataMem} {a ctrl : BitVec 64} {t t' : RawTable UInt32 VecWords}
    {mp : UInt32 → Option VecWords} {m : List (Nat × List RHint)} {key : UInt32} {cap p : Nat}
    {acc : List RHint}
    (hraw : RawTableAtBy 32 hintE d a ctrl t)
    (hrep : t.Rep (c.H (BitVec.ofNat 64 (fieldOf d a 4)) (BitVec.ofNat 64 (fieldOf d a 5))) mp)
    (hok : HintsTableOk d a) (hitems : t.items = m.length) (hnd : (m.map (·.1)).Nodup)
    (hlt : ∀ e ∈ m, e.1 < 2 ^ 32)
    (hfull : ∀ i ≤ t.mask, t.Full i → ∃ e ∈ m, (t.key i).toNat = e.1 ∧ (t.val i).2.2 = e.2.length ∧
      VecBody d 40 8 (RHintAt d) (t.val i).1 (t.val i).2.1 e.2)
    (hraw' : RawTableAtBy 32 hintE d' a ctrl t')
    (hrep' : t'.Rep (c.H (BitVec.ofNat 64 (fieldOf d a 4)) (BitVec.ofNat 64 (fieldOf d a 5)))
      (fun k ↦ if k = key then some (cap, p, acc.length) else mp k))
    (hmask : t'.mask = t.mask) (hm0 : t.mask ≠ 0)
    (hk4 : fieldOf d' a 4 = fieldOf d a 4) (hk5 : fieldOf d' a 5 = fieldOf d a 5)
    (hn : mp key = none) (hkey : key.toNat < 2 ^ 32) (hnew : ∀ e ∈ m, e.1 ≠ key.toNat)
    (hbody : VecBody d' 40 8 (RHintAt d') cap p acc)
    (hag : ∀ i ∈ fullIdx t, ∀ b ∈ listBlocks d (t.val i).1 (t.val i).2.1 (t.val i).2.2,
      AgreeAt d d' b.1 b.2) :
    MapHolds c d' a (m ++ [(key.toNat, acc)]) ∧
      (hintsBlocks d' a).Perm (hintsBlocks d a ++ listBlocks d' cap p acc.length) := by
  have hmp : ∀ k, (fun k ↦ if k = key then some (cap, p, acc.length) else mp k) k =
      if k = key then some (cap, p, acc.length) else mp k := fun _ ↦ rfl
  -- An old bucket's list, in `d'`.
  have hold : ∀ i ∈ fullIdx t, ∃ e ∈ m, (t.key i).toNat = e.1 ∧ (t.val i).2.2 = e.2.length ∧
      VecBody d' 40 8 (RHintAt d') (t.val i).1 (t.val i).2.1 e.2 ∧
      listBlocks d' (t.val i).1 (t.val i).2.1 (t.val i).2.2 =
        listBlocks d (t.val i).1 (t.val i).2.1 (t.val i).2.2 := fun i hi ↦ by
    obtain ⟨hi1, hi2⟩ := mem_fullIdx.mp hi
    obtain ⟨e, he, hk, hl, hb⟩ := hfull i hi1 hi2
    have hbuf : (t.val i).1 ≠ 0 →
        AgreeAt d d' (BitVec.ofNat 64 (t.val i).2.1) (40 * (t.val i).1) := fun h0 ↦
      hag i hi _ (by
        unfold listBlocks vecBlock
        simp only [h0, ↓reduceIte]
        exact List.mem_append_right _ (List.mem_singleton_self _))
    have hle : (t.val i).2.2 ≤ (t.val i).1 := by rw [hl]; exact hb.1
    refine ⟨e, he, hk, hl, VecBody.frame hb hbuf fun j hj hae hr ↦ RHintAt.frame hae
      (fun b hb' ↦ hag i hi b ?_) hr, ?_⟩
    · unfold listBlocks
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr ?_, hb'⟩)
      rw [hl]; exact hj
    · by_cases h0 : (t.val i).1 = 0
      · have : (t.val i).2.2 = 0 := by omega
        unfold listBlocks vecBlock ProverAsm.Model.End.arrayBlocks
        simp [h0, this]
      · exact listBlocks_congr hle (hbuf h0)
  -- The keys and the full buckets after.
  have hitems' : t'.items = (fullIdx t').length := by rw [hrep'.items, count_none]
  have hlen' : (fullIdx t').length = (fullIdx t).length + 1 := by
    have := (insert_keys hrep hrep' hmp hn).length_eq
    simpa using this
  have hitems0 : t.items = (fullIdx t).length := by rw [hrep.items, count_none]
  obtain ⟨hc', hc0', h1', -, h3'⟩ := raw_fields hraw'
  obtain ⟨hc, hc0, h1, -, h3⟩ := raw_fields hraw
  -- A full bucket after.
  have hfull' : ∀ i ≤ t'.mask, t'.Full i → ∃ e ∈ m ++ [(key.toNat, acc)],
      (t'.key i).toNat = e.1 ∧ (t'.val i).2.2 = e.2.length ∧
      VecBody d' 40 8 (RHintAt d') (t'.val i).1 (t'.val i).2.1 e.2 := fun i hi hfi ↦ by
    have hv := hrep'.full i hi hfi
    by_cases hk : t'.key i = key
    · rw [hk, ite_eq_left rfl, Option.some.injEq] at hv
      rw [← hv, hk]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, hbody⟩
    · rw [ite_eq_right hk] at hv
      obtain ⟨j, hj, hkj⟩ := List.mem_map.mp ((mem_keys hrep).mpr (by rw [hv]; rfl))
      have hvj := val_of hrep hj
      rw [hkj, hv, Option.some.injEq] at hvj
      obtain ⟨e, he, hke, hle, hb, -⟩ := hold j hj
      rw [hkj] at hke
      rw [← hvj] at hle hb
      exact ⟨e, List.mem_append_left _ he, hke, hle, hb⟩
  refine ⟨⟨ctrl, t', _, hraw', by rw [hk4, hk5]; exact hrep', ?_, ?_, ?_, ?_, hfull'⟩, ?_⟩
  · -- The table well formed.
    intro hm'
    have hok' := hok (by rw [h1]; exact hm0)
    obtain ⟨hpow, hal, -, -⟩ := hok'
    refine ⟨by rw [h1', hmask, ← h1]; exact hpow, by rw [hc0', ← hc0]; exact hal, ?_, ?_⟩
    · rw [hc', h1', h3', filter_full hraw', hitems']
    · intro i hi
      dsimp only
      simp only [hc', h1', h3'] at hi ⊢
      unfold fullBuckets at hi
      rw [filter_full hraw', hitems', List.take_length] at hi
      obtain ⟨hi1, hi2⟩ := mem_fullIdx.mp hi
      obtain ⟨-, f1, f2, f3⟩ := hraw'.elems i hi1 hi2
      unfold ProverAsm.Runtime.HashTable.bucketAt at f1 f2 f3
      rw [fieldOf_succ] at f1 f2 f3
      obtain ⟨e, -, -, hle, hb⟩ := hfull' i hi1 hi2
      rw [f1, f2, f3]
      refine ⟨by rw [hle]; exact hb.1, fun j hj ↦ ?_⟩
      rw [hle] at hj
      have := RHintAt.tag_lt (hb.2.2.2.2 j hj).2
      unfold DecodeOp.u32At at this
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · rw [hitems', hlen', ← hitems0, hitems, List.length_append, List.length_singleton]
  · rw [List.map_append, List.map_singleton]
    exact List.Nodup.append hnd (List.nodup_singleton _) fun x hx hy ↦ by
      rw [List.mem_singleton] at hy
      subst hy
      obtain ⟨e, he, hex⟩ := List.mem_map.mp hx
      exact hnew e he hex
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hlt e he
    · rw [List.mem_singleton] at he; subst he; exact hkey
  · -- The blocks.
    rw [hintsBlocks_full hraw' (by rw [hmask]; exact hm0) hitems', hintsBlocks_full hraw hm0 hitems0,
      hmask]
    have hp := insert_flatMap (fun v ↦ listBlocks d' v.1 v.2.1 v.2.2) hrep hrep' hmp hn
    have hcg : (fullIdx t).flatMap (fun i ↦ listBlocks d' (t.val i).1 (t.val i).2.1 (t.val i).2.2) =
        (fullIdx t).flatMap (fun i ↦ listBlocks d (t.val i).1 (t.val i).2.1 (t.val i).2.2) :=
      List.flatMap_congr fun i hi ↦ (hold i hi).choose_spec.2.2.2.2
    rw [hcg] at hp
    refine (hp.append_right _).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

end

end ProverX64V3Clmul.Shim.StartK
