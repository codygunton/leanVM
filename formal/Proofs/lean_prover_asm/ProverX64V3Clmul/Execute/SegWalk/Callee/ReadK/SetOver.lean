module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Writes
public import ProverAsm.Runtime.HashTableInsert

/-!
# A segment's machine after a write to an overlay cell (x86-64)

An overlay cell lives in its bucket of the overlay table, its 32 bytes at the bucket's `8`
(`Segment::over`'s result). `read`, `bump` and `store` rewrite them in place; `SegMem.setSlot` is
that write in the model, and `SegHdrs.setOver` the tables after it: the bucket's value with the new
cell, the blocks and the static groups the old ones.

- `HashTable.RawTable.Rep.setVal`, `Segments.RawTable.Rep.setVal`: a full bucket's value rewritten
  in place, the map with its key's value the new one;
- `SegHeld.setOver`: an overlay cell's 32 bytes rewritten, the machine `s.setSlot c x`.
-/

namespace ProverAsm.Runtime.HashTable.RawTable

@[expose] public section

variable {K V : Type} [DecidableEq K] {hash : K → Nat} {t : RawTable K V} {m : K → Option V}

/-- `t` with bucket `i`'s value `v`. -/
def setVal (t : RawTable K V) (i : Nat) (v : V) : RawTable K V :=
  { t with val := fun j ↦ if j = i then v else t.val j }

omit [DecidableEq K] in
/-- The probe sequence reads only the mask, not the values. -/
theorem probeAt_setVal (i : Nat) (v : V) (hh n : Nat) : (t.setVal i v).probeAt hh n = t.probeAt hh n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [probeAt, ih]; rfl

/-- **A full bucket's value rewritten**: the table holds the map with its key's value `v`. -/
theorem Rep.setVal (hr : t.Rep hash m) {i : Nat} (hi : i ≤ t.mask) (hf : t.Full i) (v : V) :
    (t.setVal i v).Rep hash (fun k ↦ if k = t.key i then some v else m k) where
  pow2 := hr.pow2
  small := hr.small
  empty := hr.empty
  ctrlOk := hr.ctrlOk
  mirror := hr.mirror
  full j hj hfj := by
    show (if t.key j = t.key i then some v else m (t.key j)) = some (if j = i then v else t.val j)
    by_cases hji : j = i
    · subst hji; simp
    · have hk : t.key j ≠ t.key i := fun e ↦ hji (hr.uniq j hj i hi hfj hf e)
      simp only [hk, hji, ↓reduceIte]
      exact hr.full j hj hfj
  h2Ok := hr.h2Ok
  uniq := hr.uniq
  reach k w hk := by
    simp only [probeAt_setVal]
    by_cases hki : k = t.key i
    · subst hki; exact hr.reach _ _ (hr.full i hi hf)
    · simp only [hki, ↓reduceIte] at hk; exact hr.reach k w hk
  items := hr.items
  growth := hr.growth

end

end ProverAsm.Runtime.HashTable.RawTable

namespace ProverAsm.Model.Segments.RawTable

@[expose] public section

variable {V : Type} {t : RawTable V} {m : Nat → Option V}

/-- The probe sequence reads only the mask, not the values. -/
theorem probeAt_val (f : Nat → V) (hh n : Nat) :
    ({ t with val := f } : RawTable V).probeAt hh n = t.probeAt hh n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [probeAt, ih]

/-- **A bucket's value rewritten**, the only full bucket of its key: the table holds the map with
that key's value `v`. -/
theorem Rep.setVal (hr : t.Rep m) {i : Nat} (v : V) (hmi : m (t.key i) = some (t.val i))
    (huniq : ∀ j < t.mask + 16, (t.ctrl j).toNat < 0x80 → t.key (j &&& t.mask) = t.key i →
      j &&& t.mask = i) :
    ({ t with val := setAt t.val i v } : RawTable V).Rep (setAt m (t.key i) (some v)) where
  full j hj hf := by
    show setAt m (t.key i) (some v) (t.key (j &&& t.mask)) = some (setAt t.val i v (j &&& t.mask))
    unfold setAt
    by_cases e : t.key (j &&& t.mask) = t.key i
    · simp only [huniq j hj hf e, ↓reduceIte]
    · have hne : j &&& t.mask ≠ i := fun h' ↦ e (by rw [h'])
      simp only [e, hne, ↓reduceIte]
      exact hr.full j hj hf
  reach k w hk := by
    simp only [probeAt_val]
    unfold setAt at hk
    by_cases e : k = t.key i
    · subst e; exact hr.reach _ _ hmi
    · simp only [e, ↓reduceIte] at hk; exact hr.reach k w hk
  items h0 k := absurd (hmi.symm.trans (hr.items h0 _)) (by simp)

end

end ProverAsm.Model.Segments.RawTable

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (Segment SegMem Over setAt)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The tables after a write to overlay bucket `i`'s cell**: its value with the cell `x`. -/
def SegHdrs.setOver (h : SegHdrs) (i : Nat) (x : Cell) : SegHdrs :=
  { h with x.over := { h.x.over with val := ProverAsm.Model.Segments.setAt h.x.over.val i { h.x.over.val i with cell := x } } }

theorem SegHdrs.setOver_blocks (h : SegHdrs) (i : Nat) (x : Cell) :
    (h.setOver i x).blocks = h.blocks := rfl

theorem emptyCtrls_setOver (h : SegHdrs) (i : Nat) (x : Cell) :
    emptyCtrls (h.setOver i x) = emptyCtrls h := rfl

/-! ## The overlay's block -/

/-- Bucket `i` of `mask + 1`, from the block's base: `48·(mask - i)` bytes in. -/
theorem bucket_base {ctrl : BitVec 64} {mask i : Nat} (hi : i ≤ mask) :
    bucketAt ctrl i =
      (ctrl - BitVec.ofNat 64 (48 * (mask + 1))) + BitVec.ofNat 64 (48 * (mask - i)) := by
  unfold bucketAt
  rw [sub_eq_base_add ctrl (c := 48 * (mask + 1)) (x := 48 * (i + 1)) (by omega),
    show 48 * (mask + 1) - 48 * (i + 1) = 48 * (mask - i) by omega]

/-- Byte `o` of bucket `i`, from the block's base. -/
theorem bucket_off {ctrl : BitVec 64} {mask i : Nat} (hi : i ≤ mask) (o : Nat) :
    bucketAt ctrl i + BitVec.ofNat 64 o =
      (ctrl - BitVec.ofNat 64 (48 * (mask + 1))) + BitVec.ofNat 64 (48 * (mask - i) + o) := by
  rw [bucket_base hi, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (h₁ : BytesAt d a xs)
    (h₂ : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro j hj
  simp only [List.length_append] at hj
  by_cases hx : j < xs.length
  · rw [List.getElem_append_left hx]
    exact h₁ j hx
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (j - xs.length) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show xs.length + (j - xs.length) = j by omega]
      at this

theorem bytesAt_append_left {d : DataMem} {a : BitVec 64} {xs ys : List UInt8}
    (h : BytesAt d a (xs ++ ys)) : BytesAt d a xs := fun j hj ↦ by
  have := h j (by simp only [List.length_append]; omega)
  rwa [List.getElem_append_left hj] at this

theorem bytesAt_bytesOf {d : DataMem} {a : BitVec 64} {k : Nat} (h : Mapped d a k) :
    BytesAt d a (bytesOf d a k) := by
  intro j hj
  simp only [bytesOf, List.length_map, List.length_range] at hj
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  have := h j hj
  revert this
  cases d.get? (a + BitVec.ofNat 64 j) <;> simp

/-! ## The write -/

section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **An overlay cell's 32 bytes rewritten**: cell `c` not the segment's own, in the overlay's full
bucket `i` (whose cell, at the bucket's `8`, `Segment::over` returns); memory kept, changed on the
footprint only in those bytes, which hold `x`: the machine `s.setSlot c x`, in the tables with that
bucket's cell `x`. -/
theorem SegHeld.setOver (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {c i : Nat}
    {x : Cell} (hc : s.own c = false) (hi : i ≤ h.x.over.mask)
    (hf : (h.x.over.ctrl i).toNat < 0x80) (hkey : h.x.over.key i = c)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (bucketAt h.x.overCtrl i + 8#64) 32 p →
      d'.get? p = d.get? p)
    (hx : CellAt d' (bucketAt h.x.overCtrl i + 8#64) x) :
    SegHeld σ d' sa (h.setOver i x) (s.setSlot c x) pg pgt ga n gh tb := by
  subst hkey
  have hF := H.full
  have hO := hF.seg.overlay
  obtain ⟨g, hg, hgm, hgi, hgc, hgk, -, mp, hrep, hiff⟩ := hF.overGen
  have hand : ∀ y, y &&& h.x.over.mask = y % (h.x.over.mask + 1) := fun y ↦ by
    rw [← hgm]; exact hrep.shape.and_mask y
  have hgf : g.Full i := by show (g.ctrl i).toNat < 0x80; rw [hgc]; exact hf
  -- The table is allocated: bucket `i` is full.
  have hm0 : h.x.over.mask ≠ 0 := fun h0 ↦ by
    have e := (hrep.empty (by rw [hgm]; exact h0)).2.2 i (by omega)
    rw [hgc] at e
    rw [e] at hf
    exact absurd hf (by decide)
  -- The overlay's block, apart from the machine's other regions and its static groups.
  obtain ⟨ob, hob⟩ : ∃ ob, ob = h.x.overCtrl - BitVec.ofNat 64 (48 * (h.x.over.mask + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 48 * (h.x.over.mask + 1) + h.x.over.mask + 1 + 16 := ⟨_, rfl⟩
  have hblk : overBlock h = [(ob, L)] := by
    rw [hob, hL]; exact block_of_dvd (show 48 % 16 = 0 by decide) hm0
  have hbO := blocks_over h
  have hqR : (ob, L) ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
    rw [segRegions_split hbO, hblk]; simp
  have hnwq : NoWrap ob L := H.disj.1 _ hqR
  have hqO : (ob, L) ∈ overBlock h := by rw [hblk]; exact List.mem_singleton_self _
  have hcellOff : ∀ p, InRange (bucketAt h.x.overCtrl i + 8#64) 32 p →
      InRange (ob + BitVec.ofNat 64 (48 * (h.x.over.mask - i) + 8)) 32 p := fun p hp ↦ by
    rwa [bucket_off hi, ← hob] at hp
  have hcellq : ∀ p, InRange (bucketAt h.x.overCtrl i + 8#64) 32 p → InRange ob L p :=
    fun p hp ↦ inRange_of_off hnwq (by omega) (hcellOff p hp)
  -- Memory agrees on the footprint but the block.
  have hagQ : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange ob L p → d'.get? p = d.get? p :=
    fun p hp hq ↦ hag p hp fun hc' ↦ hq (hcellq p hc')
  have hrest := H.rest_apart hbO
  have restR : ∀ y ∈ (fixedRegs sa ga pgt n pg ++ overBefore h) ++ (overAfter h ++ gh.blocks s.mem.g),
      y ∈ segRegions sa ga pgt n pg h gh s.mem.g := fun y hy ↦ by
    rw [segRegions_split hbO]; simp only [List.mem_append] at hy ⊢; tauto
  have agR : ∀ y ∈ (fixedRegs sa ga pgt n pg ++ overBefore h) ++ (overAfter h ++ gh.blocks s.mem.g),
      AgreeAt d d' y.1 y.2 := fun y hy ↦ AgreeAt.of_inRange fun p hp ↦
    hagQ p (.inl ⟨y, restR y hy, hp⟩) fun hq ↦
      not_inRange_of_apart' (H.disj.1 y (restR y hy)) hnwq
        (hrest y hy (ob, L) hqO) hp hq
  have agS : AgreeAt d d' sa segBytes := agR (sa, segBytes) (by simp [fixedRegs])
  have agB : ∀ b ∈ overBefore h ++ overAfter h, AgreeAt d d' b.1 b.2 := fun b hb ↦
    agR b (by simp only [List.mem_append] at hb ⊢; tauto)
  have agE : ∀ e ∈ emptyCtrls h, AgreeAt d d' e 16 := fun e he ↦ by
    obtain ⟨hnw, -, -, -, hap, -⟩ := H.empty e he
    exact AgreeAt.of_inRange fun p hp ↦ hagQ p (.inr (.inr ⟨e, he, hp⟩)) fun hq ↦
      not_inRange_of_apart' hnw hnwq (hap _ hqR) hp hq
  -- In the block, memory agrees but in the cell.
  have agQ : ∀ o k, o + k ≤ L →
      (o + k ≤ 48 * (h.x.over.mask - i) + 8 ∨ 48 * (h.x.over.mask - i) + 8 + 32 ≤ o) →
      AgreeAt d d' (ob + BitVec.ofNat 64 o) k := fun o k hok hsep ↦
    AgreeAt.of_inRange fun p hp ↦ hag p (.inl ⟨(ob, L), hqR, inRange_of_off hnwq hok hp⟩)
      fun hq ↦ not_both_off hnwq hok (by omega) hsep hp (hcellOff p hq)
  have agC : AgreeAt d d' h.x.overCtrl (h.x.over.mask + 16) := by
    have := agQ (48 * (h.x.over.mask + 1)) (h.x.over.mask + 16) (by omega) (.inr (by omega))
    rwa [hob, ← eq_base_add] at this
  have agBucket : ∀ j ≤ h.x.over.mask, j ≠ i → AgreeAt d d' (bucketAt h.x.overCtrl j) 48 :=
    fun j hj hji ↦ by
      have := agQ (48 * (h.x.over.mask - j)) 48 (by omega) (by omega)
      rwa [hob, ← bucket_base hj] at this
  have agKey : AgreeAt d d' (bucketAt h.x.overCtrl i) 4 := by
    have := agQ (48 * (h.x.over.mask - i)) 4 (by omega) (.inl (by omega))
    rwa [hob, ← bucket_base hi] at this
  have agInit : AgreeAt d d' (bucketAt h.x.overCtrl i + 40#64) 4 := by
    have := agQ (48 * (h.x.over.mask - i) + 40) 4 (by omega) (.inr (by omega))
    rwa [hob, ← bucket_off hi] at this
  have agDelta : AgreeAt d d' (bucketAt h.x.overCtrl i + 44#64) 4 := by
    have := agQ (48 * (h.x.over.mask - i) + 44) 4 (by omega) (.inr (by omega))
    rwa [hob, ← bucket_off hi] at this
  have agHdr : AgreeAt d d' (sa + 120#64) 32 := agS.sub (o := 120) (by decide)
  -- The overlay's map: its key's only full bucket is `i`.
  have hmi : s.seg.overlay (h.x.over.key i) = some (h.x.over.val i) := by
    have := hO.rep.full i (by omega) hf
    rwa [hand, Nat.mod_eq_of_lt (show i < h.x.over.mask + 1 by omega)] at this
  have huniq : ∀ j < h.x.over.mask + 16, (h.x.over.ctrl j).toNat < 0x80 →
      h.x.over.key (j &&& h.x.over.mask) = h.x.over.key i → j &&& h.x.over.mask = i := by
    intro j hj hfj hkj
    have hle : j &&& h.x.over.mask ≤ h.x.over.mask := Nat.and_le_right
    have e := hrep.shape.ctrl_full (pos := min j g.mask) (j := j - min j g.mask) (by omega)
      (by omega) (by rw [show min j g.mask + (j - min j g.mask) = j by omega, hgc]; exact hfj)
    rw [show min j g.mask + (j - min j g.mask) = j by omega, hgm] at e
    have hfull : g.Full (j &&& h.x.over.mask) := by
      show (g.ctrl _).toNat < 0x80
      rw [← e, hgc]; exact hfj
    have hgkey : g.key (j &&& h.x.over.mask) = g.key i := by
      have e1 : g.key (j &&& h.x.over.mask) = h.x.over.key (j &&& h.x.over.mask) := hgk _
      have e2 : g.key i = h.x.over.key i := hgk i
      rw [e1, e2]; exact hkj
    exact hrep.uniq _ (by rw [hgm]; exact hle) i (by rw [hgm]; exact hi) hfull hgf hgkey
  -- The overlay in the segments' model.
  have hO' : OverTableAt d' (sa + 120#64) h.x.overCtrl (h.setOver i x).x.over
      (ProverAsm.Model.Segments.setAt s.seg.overlay (h.x.over.key i) (some { h.x.over.val i with cell := x })) := {
    hdr := TableHdrAt.agree (t := (h.setOver i x).x.over)
      ⟨hO.hdr.ptr, hO.hdr.mask, hO.hdr.items, hO.hdr.ctrlBytes⟩ agHdr agC
    full := fun j hj hfj ↦ by
      by_cases hji : j = i
      · subst hji
        have hv : (h.setOver j x).x.over.val j = { h.x.over.val j with cell := x } := by
          simp [SegHdrs.setOver, ProverAsm.Model.Segments.setAt]
        rw [hv]
        obtain ⟨hk0, -, hin, hde⟩ := hO.full j hj hfj
        exact ⟨wAgree0 hk0 agKey (by decide), hx, wAgree0 hin agInit (by decide),
          wAgree0 hde agDelta (by decide)⟩
      · have hv : (h.setOver i x).x.over.val j = h.x.over.val j := by
          simp [SegHdrs.setOver, ProverAsm.Model.Segments.setAt, hji]
        rw [hv]
        obtain ⟨hk0, hce, hin, hde⟩ := hO.full j hj hfj
        have ag := agBucket j hj hji
        exact ⟨wAgree0 hk0 ag (by decide), CellAt.agree hce (ag.sub (o := 8) (by decide)),
          wAgreeLit 40 hin ag (by decide), wAgreeLit 44 hde ag (by decide)⟩
    rep := hO.rep.setVal { h.x.over.val i with cell := x } hmi huniq }
  -- The overlay in the generic model: bucket `i`'s 44 bytes after the key as memory holds them.
  let v' : Vector UInt8 44 :=
    ⟨⟨bytesOf d' (bucketAt h.x.overCtrl i + 4#64) 44⟩, by
      show (bytesOf d' (bucketAt h.x.overCtrl i + 4#64) 44).length = 44; simp [bytesOf]⟩
  have hold := hg.elems i (by rw [hgm]; exact hi) hgf
  have hu4 : ∀ k : Nat, (HashTable.u32Bytes (UInt32.ofNat k)).length = 4 := fun _ ↦ by
    simp [HashTable.u32Bytes]
  have hbytes : BytesAt d' (bucketAt h.x.overCtrl i) (encOver (g.key i) v') := by
    unfold encOver
    refine bytesAt_append ?_ ?_
    · exact BytesAt.agree (bytesAt_append_left hold) (by rw [hu4]; exact agKey)
    · rw [hu4]
      show BytesAt d' _ (bytesOf d' (bucketAt h.x.overCtrl i + 4#64) 44)
      refine bytesAt_bytesOf fun j hj ↦ ?_
      have hm := hk _ ((show Mapped d (HashTable.bucketAt h.x.overCtrl 48 i) 48 from fun b hb ↦ by
        have := hold b (by simp only [encOver, List.length_append, hu4, Vector.length_toList]; omega)
        rw [this]; rfl) (4 + j) (by omega))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm
  have hOG' : GenTableAt 48 encOver ProverAsm.Model.Segments.foldHash id d' (sa + 120#64)
      h.x.overCtrl (h.setOver i x).x.over := by
    refine ⟨g.setVal i v', ⟨wAgree0 hg.ptr agHdr (by decide), wAgreeLit 8 hg.mask agHdr (by decide),
      wAgreeLit 16 hg.growth agHdr (by decide), wAgreeLit 24 hg.items agHdr (by decide), hg.align,
      fun j hj ↦ by
        rw [agC j (by simpa [HashTable.ctrlLen, HashTable.RawTable.setVal, hgm] using hj)]
        exact hg.ctrlBytes j hj,
      fun j hj hfj ↦ ?_⟩, hgm, hgi, hgc, hgk, fun _ _ _ ↦ trivial, _,
      hrep.setVal (by rw [hgm]; exact hi) hgf v', fun k ↦ ?_⟩
    · by_cases hji : j = i
      · rw [hji]
        show BytesAt d' (bucketAt h.x.overCtrl i) (encOver (g.key i) (if i = i then v' else g.val i))
        simp only [↓reduceIte]
        exact hbytes
      · have hj' : j ≤ h.x.over.mask := by rw [← hgm]; exact hj
        show BytesAt d' _ (encOver (g.key j) (if j = i then v' else g.val j))
        simp only [hji, ↓reduceIte]
        exact BytesAt.agree (hg.elems j hj hfj)
          ((agBucket j hj' hji).sub0 (by simp [encOver, HashTable.u32Bytes]))
    · by_cases hki : k = g.key i
      · subst hki
        exact iff_of_true (by simp) ⟨i, hi, hf, rfl⟩
      · show (if k = g.key i then some v' else mp k).isSome ↔ _
        simp only [hki, ↓reduceIte]
        exact hiff k
  -- The machine.
  have hset : s.setSlot (h.x.over.key i) x =
      { s with seg.overlay := (ProverAsm.Model.Segments.setAt s.seg.overlay (h.x.over.key i)
        (some { h.x.over.val i with cell := x })) } := by
    simp only [SegMem.setSlot, hc, Bool.false_eq_true, ↓reduceIte, hmi]
    rfl
  rw [hset]
  refine H.of_full H.caps hk rfl rfl (fun p hp ↦ ?_) (SegFullAt.of_over H agS agB agE hO' hOG') rfl rfl
    fun k hk' hr ↦ ?_
  · -- The page table, the g-power table and its blocks, `TABLE` and the static groups.
    rcases hp with hp | hp | ⟨r, hr, hp⟩ | hp | ⟨e, he, hp⟩
    · exact (agR (pgt, 8 * n) (by simp [fixedRegs])).get hp
    · exact (agR (ga, gpowBytes) (by simp [fixedRegs])).get hp
    · exact (agR r (by simp [hr])).get hp
    · refine hagQ p (.inr (.inl hp)) fun hq ↦ ?_
      obtain ⟨y, hynw, hyS, hpy⟩ : ∃ y : Region, NoWrap y.1 y.2 ∧
          (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart r.1 r.2 y.1 y.2) ∧
            InRange y.1 y.2 p := by
        have hT := H.table
        rcases hp with hp | ⟨z, rfl, b, hb, hpb⟩
        · exact ⟨(addrOf tableLabel, tableBytes), hT.2.1, fun r hr ↦ (H.offTable r hr).1, hp⟩
        · exact ⟨b, hT.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb),
            fun r hr ↦ (H.offTable r hr).2 z rfl b hb, hpb⟩
      exact not_inRange_of_apart' hynw hnwq (Hints.apart_symm (hyS _ hqR)) hpy hq
    · exact (agE e he).get hp
  · -- The cells the segment reads, in the pages.
    obtain ⟨-, -, hj⟩ := cellAddr_toNat H hk'
    have hpr : (pg (k / pageCells), cellBytes * pageCells) ∈ pageRegs pg n :=
      List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
    have hpage : (pg (k / pageCells), cellBytes * pageCells) ∈
        (fixedRegs sa ga pgt n pg ++ overBefore h) ++ (overAfter h ++ gh.blocks s.mem.g) := by
      simp [fixedRegs, hpr]
    have hnwp : NoWrap (pg (k / pageCells)) (cellBytes * pageCells) := H.disj.1 _ (restR _ hpage)
    exact CellAt.agree (H.cells k hk' hr) (AgreeAt.of_inRange fun p hp ↦ (agR _ hpage).get
      (inRange_of_off hnwp (o := cellBytes * (k % pageCells)) (k := cellBytes) (by
        have := Nat.mod_lt k (show 0 < pageCells by decide)
        unfold cellBytes; omega) hp))

end

end

end ProverX64V3Clmul.Execute.SegWalk
