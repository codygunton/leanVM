module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TabBlk
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOverDef
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgreeMore

/-!
# An output after its overlay's deltas are written

The merge writes `delta` (the last four bytes) of the full buckets of output `j`'s overlay, and
nothing else (`segments.rs:389-397`). `DeltaWr` is that change of memory, for the function `D` from a
key and its value to the value written; `remapOver` the segment after it.

- `Rep.remap`, `Rep.reVal`: the two table models with every full bucket's value replaced;
- `heapAt_delta`: the output's heap holds the segment after the change, its blocks the old ones;
- `outAt_delta`: so does the output, its tables' control bytes' pointers the old ones.
-/

namespace ProverAsm.Runtime.HashTable.RawTable

public section

variable {K V : Type} [DecidableEq K] {hash : K → Nat} {t : RawTable K V} {m : K → Option V}

omit [DecidableEq K] in
theorem probeAt_reVal (w : Nat → V) (hh n : Nat) :
    ({ t with val := w } : RawTable K V).probeAt hh n = t.probeAt hh n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [probeAt, ih]

/-- **Every bucket's value rewritten**: the table holds a map with the same keys. -/
theorem Rep.reVal (hr : t.Rep hash m) (w : Nat → V) :
    ∃ m', ({ t with val := w } : RawTable K V).Rep hash m' ∧
      ∀ k, (m' k).isSome ↔ (m k).isSome := by
  classical
  have hk : ∀ k, (m k).isSome → ∃ i ≤ t.mask, t.Full i ∧ t.key i = k := fun k h ↦ by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨n, -, j, -, hf, he, -⟩ := hr.reach k v hv
    exact ⟨_, Nat.and_le_right, hf, he⟩
  have hk' : ∀ k, (∃ i ≤ t.mask, t.Full i ∧ t.key i = k) → (m k).isSome := by
    rintro _ ⟨i, hi, hf, rfl⟩
    rw [hr.full i hi hf]; rfl
  refine ⟨fun k ↦ if h : ∃ i ≤ t.mask, t.Full i ∧ t.key i = k then some (w h.choose) else none, {
    pow2 := hr.pow2
    small := hr.small
    empty := hr.empty
    ctrlOk := hr.ctrlOk
    mirror := hr.mirror
    full := fun i hi hf ↦ ?_
    h2Ok := hr.h2Ok
    uniq := hr.uniq
    reach := fun k v h ↦ ?_
    items := hr.items
    growth := hr.growth }, fun k ↦ ?_⟩
  · have h : ∃ i' ≤ t.mask, t.Full i' ∧ t.key i' = t.key i := ⟨i, hi, hf, rfl⟩
    obtain ⟨h1, h2, h3⟩ := h.choose_spec
    show (if h : ∃ i' ≤ t.mask, t.Full i' ∧ t.key i' = t.key i then some (w h.choose) else none) =
      some (w i)
    rw [dite_eq_left h, hr.uniq _ h1 i hi h2 hf h3]
  · simp only [probeAt_reVal]
    have h1 : ∃ i ≤ t.mask, t.Full i ∧ t.key i = k := by
      by_contra hn
      simp only [hn, ↓reduceDIte] at h
      cases h
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp (hk' k h1)
    exact hr.reach k v' hv'
  · constructor
    · intro h
      refine hk' k ?_
      by_contra hn
      simp only [hn, ↓reduceDIte] at h
      cases h
    · intro h
      simp only [hk k h, ↓reduceDIte, Option.isSome_some]

end

end ProverAsm.Runtime.HashTable.RawTable

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open LeanVM.Semantics (KeccakState)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Run Cell)

open ProverAsm.Model.Segments (Segment SegOut Over)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegWalk

open ProverX64V3Clmul.Execute.SegWalk.Kit (HeapAt)

open ProverX64V3Clmul.Execute.SegWalk.Loop (heapBlocks)

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

@[expose] public section

/-! ## The models -/

/-- The table with each bucket's value `D` of its key and value. -/
def remapTab (t : ProverAsm.Model.Segments.RawTable Over) (D : Nat → Over → Over) :
    ProverAsm.Model.Segments.RawTable Over :=
  { t with val := fun i ↦ D (t.key i) (t.val i) }

/-- The segment with each overlay cell's entry `D` of its cell and entry. -/
def remapOver (g : Segment) (D : Nat → Over → Over) : Segment :=
  { g with overlay := fun c ↦ (g.overlay c).map (D c) }

/-- **The table holds the map with `D` applied.** -/
theorem rep_remap {t : ProverAsm.Model.Segments.RawTable Over} {m : Nat → Option Over}
    (hr : t.Rep m) (D : Nat → Over → Over) :
    (remapTab t D).Rep fun c ↦ (m c).map (D c) where
  full j hj hf := by
    show (m (t.key (j &&& t.mask))).map (D (t.key (j &&& t.mask))) =
      some (D (t.key (j &&& t.mask)) (t.val (j &&& t.mask)))
    rw [hr.full j hj hf]; rfl
  reach k v hk := by
    simp only [remapTab, ProverAsm.Model.Segments.RawTable.probeAt_val]
    obtain ⟨o, ho, -⟩ := Option.map_eq_some_iff.mp hk
    exact hr.reach k o ho
  items h0 k := by
    show (m k).map (D k) = none
    rw [hr.items h0 k]; rfl

/-! ## The change of memory -/

/-- **`d'` is `d` with the full buckets' deltas written**: memory kept, changed only in the last four
bytes of the full buckets of the table `t` (control bytes at `ctrl`), which hold `D`'s deltas; `D`
keeps the cell and the count found. -/
structure DeltaWr (d d' : DataMem) (ctrl : BitVec 64)
    (t : ProverAsm.Model.Segments.RawTable Over) (D : Nat → Over → Over) : Prop where
  kept : Kept d d'
  same : ∀ q, (∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 → ¬ InRange (bucketAt ctrl i + 44#64) 4 q) →
    d'.get? q = d.get? q
  word : ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
    WordAt d' (bucketAt ctrl i + 44#64) 4 (D (t.key i) (t.val i)).delta
  cell : ∀ c o, (D c o).cell = o.cell
  init : ∀ c o, (D c o).init = o.init

variable {d d' : DataMem} {ctrl : BitVec 64} {t : ProverAsm.Model.Segments.RawTable Over}
  {D : Nat → Over → Over}

/-- One table's header and map in memory name one table, where buckets below the mask are their own
index: so the change is one of either. -/
theorem DeltaWr.of_same {a ctrl0 : BitVec 64} {t0 : ProverAsm.Model.Segments.RawTable Over}
    {mp : Nat → Option Over} (h : DeltaWr d d' ctrl t D) (hT : OverTableAt d a ctrl t mp)
    (hT0 : OverTableAt d a ctrl0 t0 mp) (hand : ∀ i ≤ t0.mask, i &&& t0.mask = i) :
    ctrl0 = ctrl ∧ DeltaWr d d' ctrl0 t0 D := by
  have e1 : ctrl0 = ctrl := BitVec.eq_of_toNat_eq (hT0.hdr.ptr.2.symm.trans hT.hdr.ptr.2)
  subst e1
  have e2 : t.mask = t0.mask := hT.hdr.mask.2.symm.trans hT0.hdr.mask.2
  have e3 : ∀ i ≤ t0.mask, t.ctrl i = t0.ctrl i := fun i hi ↦ by
    have h1 := hT.hdr.ctrlBytes i (by omega)
    rw [hT0.hdr.ctrlBytes i (by omega)] at h1
    exact (Option.some.inj h1).symm
  refine ⟨rfl, h.kept, fun q hq ↦ h.same q fun i hi hf ↦ ?_, fun i hi hf ↦ ?_, h.cell, h.init⟩
  · rw [e2] at hi
    exact hq i hi (by rw [← e3 i hi]; exact hf)
  · have hi' : i ≤ t.mask := by rw [e2]; exact hi
    have hf' : (t.ctrl i).toNat < 0x80 := by rw [e3 i hi]; exact hf
    have ek : t.key i = t0.key i := (hT.full i hi' hf').1.2.symm.trans (hT0.full i hi hf).1.2
    have h1 := hT.rep.full i (by omega) hf'
    have h2 := hT0.rep.full i (by omega) hf
    rw [e2, hand i hi, ek] at h1
    rw [hand i hi] at h2
    have ev : t.val i = t0.val i := Option.some.inj (h1.symm.trans h2)
    have := h.word i hi' hf'
    rwa [ek, ev] at this

/-- The table's block: its base and its bytes. -/
abbrev ovBase (ctrl : BitVec 64) (mask : Nat) : BitVec 64 := ctrl - BitVec.ofNat 64 (48 * (mask + 1))

abbrev ovLen (mask : Nat) : Nat := 48 * (mask + 1) + mask + 1 + 16

/-- Memory outside the table's block is as before. -/
theorem DeltaWr.off_block (h : DeltaWr d d' ctrl t D)
    (hnw : NoWrap (ovBase ctrl t.mask) (ovLen t.mask))
    {q : BitVec 64} (hq : ¬ InRange (ovBase ctrl t.mask) (ovLen t.mask) q) :
    d'.get? q = d.get? q := h.same q fun i hi _ hp ↦ hq (by
  have hp' : InRange (bucketAt ctrl i + BitVec.ofNat 64 44) 4 q := hp
  rw [bucket_off hi 44] at hp'
  exact inRange_of_off hnw (by unfold ovLen; omega) hp')

/-- In the block, bytes off every delta are as before. -/
theorem DeltaWr.in_block (h : DeltaWr d d' ctrl t D)
    (hnw : NoWrap (ovBase ctrl t.mask) (ovLen t.mask))
    {o k : Nat} (hok : o + k ≤ ovLen t.mask)
    (hsep : ∀ x ≤ t.mask, o + k ≤ 48 * x + 44 ∨ 48 * x + 48 ≤ o) :
    AgreeAt d d' (ovBase ctrl t.mask + BitVec.ofNat 64 o) k :=
  AgreeAt.of_inRange fun q hq ↦ h.same q fun i hi _ hp ↦ by
    have hp' : InRange (bucketAt ctrl i + BitVec.ofNat 64 44) 4 q := hp
    rw [bucket_off hi 44] at hp'
    exact not_both_off hnw hok (by unfold ovLen; omega) (hsep (t.mask - i) (Nat.sub_le _ _)) hq hp'

/-- **The control bytes and each bucket's first 44 bytes are as before.** -/
theorem DeltaWr.agree (h : DeltaWr d d' ctrl t D)
    (hnw : t.mask ≠ 0 → NoWrap (ovBase ctrl t.mask) (ovLen t.mask))
    (hem : t.mask = 0 → ¬ (t.ctrl 0).toNat < 0x80) :
    AgreeAt d d' ctrl (t.mask + 16) ∧ ∀ i ≤ t.mask, AgreeAt d d' (bucketAt ctrl i) 44 := by
  by_cases hm : t.mask = 0
  · have hall : ∀ q, d'.get? q = d.get? q := fun q ↦ h.same q fun i hi hf ↦ by
      have : i = 0 := by omega
      subst this
      exact absurd hf (hem hm)
    exact ⟨fun _ _ ↦ hall _, fun _ _ _ _ ↦ hall _⟩
  · refine ⟨?_, fun i hi ↦ ?_⟩
    · have := h.in_block (hnw hm) (o := 48 * (t.mask + 1)) (k := t.mask + 16)
        (by unfold ovLen; omega) (fun x hx ↦ .inr (by omega))
      rwa [← SegWalk.eq_base_add] at this
    · have := h.in_block (hnw hm) (o := 48 * (t.mask - i)) (k := 44)
        (by unfold ovLen; omega) (fun x hx ↦ by omega)
      rwa [← bucket_base hi] at this

/-! ## The overlay's table -/

/-- **The overlay in the segments' model.** -/
theorem overTab_delta {a : BitVec 64} {mp : Nat → Option Over} (h : DeltaWr d d' ctrl t D)
    (hT : OverTableAt d a ctrl t mp) (ha : AgreeAt d d' a 32)
    (hc : AgreeAt d d' ctrl (t.mask + 16)) (hb : ∀ i ≤ t.mask, AgreeAt d d' (bucketAt ctrl i) 44) :
    OverTableAt d' a ctrl (remapTab t D) (fun c ↦ (mp c).map (D c)) where
  hdr := TableHdrAt.agree (t := remapTab t D)
    ⟨hT.hdr.ptr, hT.hdr.mask, hT.hdr.items, hT.hdr.ctrlBytes⟩ ha hc
  full i hi hf := by
    obtain ⟨h1, h2, h3, -⟩ := hT.full i hi hf
    refine ⟨wAgree0 h1 (hb i hi) (by decide), ?_, ?_, h.word i hi hf⟩
    · show CellAt d' _ (D (t.key i) (t.val i)).cell
      rw [h.cell]
      exact CellAt.agree h2 ((hb i hi).sub (o := 8) (by decide))
    · show WordAt d' _ 4 (D (t.key i) (t.val i)).init
      rw [h.init]
      exact wAgreeLit 40 h3 (hb i hi) (by decide)
  rep := rep_remap hT.rep D

/-- **The overlay in the generic model**: each full bucket's 44 bytes after its key as `d'` holds
them. -/
theorem overGen_delta {a : BitVec 64} (hk : Kept d d')
    (hG : GenTableAt 48 encOver ProverAsm.Model.Segments.foldHash id d a ctrl t)
    (ha : AgreeAt d d' a 32) (hc : AgreeAt d d' ctrl (t.mask + 16))
    (hb : ∀ i ≤ t.mask, AgreeAt d d' (bucketAt ctrl i) 44) :
    GenTableAt 48 encOver ProverAsm.Model.Segments.foldHash id d' a ctrl (remapTab t D) := by
  obtain ⟨g, hg, hgm, hgi, hgc, hgk, -, mp, hrep, hiff⟩ := hG
  let w : Nat → Vector UInt8 44 := fun i ↦
    ⟨⟨bytesOf d' (bucketAt ctrl i + 4#64) 44⟩, by
      show (bytesOf d' (bucketAt ctrl i + 4#64) 44).length = 44; simp [bytesOf]⟩
  obtain ⟨mp', hrep', hiff'⟩ := hrep.reVal w
  have hu4 : ∀ k : Nat, (HashTable.u32Bytes (UInt32.ofNat k)).length = 4 := fun _ ↦ by
    simp [HashTable.u32Bytes]
  refine ⟨{ g with val := w }, ⟨wAgree0 hg.ptr ha (by decide), wAgreeLit 8 hg.mask ha (by decide),
    wAgreeLit 16 hg.growth ha (by decide), wAgreeLit 24 hg.items ha (by decide), hg.align,
    fun j hj ↦ by
      rw [hc j (by simpa [HashTable.ctrlLen, hgm] using hj)]
      exact hg.ctrlBytes j hj,
    fun i hi hf ↦ ?_⟩, hgm, hgi, hgc, hgk, fun _ _ _ ↦ trivial, mp', hrep',
    fun k ↦ (hiff' k).trans (hiff k)⟩
  have hi' : i ≤ t.mask := by rw [← hgm]; exact hi
  have hold := hg.elems i hi hf
  show BytesAt d' (bucketAt ctrl i) (encOver (g.key i) (w i))
  unfold encOver
  refine bytesAt_append ?_ ?_
  · exact BytesAt.agree (bytesAt_append_left hold)
      (by rw [hu4]; exact (hb i hi').sub0 (by decide))
  · rw [hu4]
    show BytesAt d' _ (bytesOf d' (bucketAt ctrl i + 4#64) 44)
    refine bytesAt_bytesOf fun j hj ↦ ?_
    have hm := hk _ ((show Mapped d (HashTable.bucketAt ctrl 48 i) 48 from fun b hb ↦ by
      have := hold b (by simp only [encOver, List.length_append, hu4, Vector.length_toList]; omega)
      rw [this]; rfl) (4 + j) (by omega))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm

/-! ## The heap -/

/-- A list of pairwise apart ranges: no byte of a member before or after `x` is `x`'s. -/
theorem not_shared {P Q : List Region} {x : Region} (h : Disjoint (P ++ x :: Q)) {y : Region}
    (hy : y ∈ P ++ Q) {q : BitVec 64} (hp : InRange y.1 y.2 q) : ¬ InRange x.1 x.2 q := by
  obtain ⟨hnw, hpw⟩ := h
  obtain ⟨-, hpq, hc⟩ := List.pairwise_append.mp hpw
  have hx : NoWrap x.1 x.2 := hnw x (by simp)
  rcases List.mem_append.mp hy with hy | hy
  · exact not_inRange_of_apart' (hnw y (by simp [hy])) hx
      (hc y hy x List.mem_cons_self) hp
  · exact fun hq ↦ not_inRange_of_apart' hx (hnw y (by simp [hy]))
      ((List.pairwise_cons.mp hpq).1 y hy) hq hp

/-- **The heap after the deltas are written**: the blocks pairwise apart, the objects' bytes and the
read-only data off them; the heap holds the segment with `D` applied to its overlay, its blocks the
old ones. -/
theorem heapAt_delta {ro : List Region} {ra sa la : BitVec 64} {r : Run} {g : Segment}
    {ks : Array KeccakState} {bl : List Region} (H : HeapAt ro d ra sa la r g ks bl)
    (hT : OverTableAt d (sa + 120#64) ctrl t g.overlay) (hW0 : DeltaWr d d' ctrl t D)
    (hdj : Disjoint bl)
    (hoff : ∀ q, InRange ra runBytes q ∨ InRange sa segBytes q ∨ InRange la 24 q ∨
      InRegions ro q → ¬ InRegions bl q) :
    HeapAt ro d' ra sa la r (remapOver g D) ks bl := by
  obtain ⟨hs0, es, hc, pcs, x, h, rs, lb, hrun, hseg, hP, rfl, hE⟩ := H
  have hx := hP.hx
  subst hx
  -- The heap's own table is the one given.
  have hG := hP.overGen
  obtain ⟨g0, -, hgm, -, hgc, -, -, mp0, hrep0, -⟩ := hP.overGen
  have hand : ∀ i ≤ h.x.over.mask, i &&& h.x.over.mask = i := fun i hi ↦ by
    have := hrep0.shape.and_mask i
    rw [hgm] at this
    rw [this, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)]
  obtain ⟨rfl, hW⟩ := hW0.of_same hT hseg.overlay hand
  have hem : h.x.over.mask = 0 → ¬ (h.x.over.ctrl 0).toNat < 0x80 := fun h0 hf ↦ by
    have e := (hrep0.empty (hgm.trans h0)).2.2 0 (by decide)
    rw [hgc] at e
    rw [e] at hf
    exact absurd hf (by decide)
  -- The other blocks and what is off the blocks are as before.
  let P := hs0.block 40 ++ hc.block 4 ++ overBefore h
  let Q := overAfter h ++ rowBlocks rs ++ lb
  have hbl : heapBlocks hs0 hc h rs lb = P ++ (overBlock h ++ Q) := by
    simp only [heapBlocks, blocks_over, P, Q, List.append_assoc]
  have hnwO : h.x.over.mask ≠ 0 →
      Disjoint (P ++ (ovBase h.x.overCtrl h.x.over.mask, ovLen h.x.over.mask) :: Q) := fun hm ↦ by
    have := hdj
    rw [hbl, overBlock, SegWalk.block_of_dvd (show 48 % 16 = 0 by decide) hm] at this
    exact this
  have hall : h.x.over.mask = 0 → ∀ q, d'.get? q = d.get? q := fun hm q ↦
    hW.same q fun i hi hf ↦ by
      have : i = 0 := by omega
      subst this
      exact absurd hf (hem hm)
  have hnw : h.x.over.mask ≠ 0 → NoWrap (ovBase h.x.overCtrl h.x.over.mask) (ovLen h.x.over.mask) :=
    fun hm ↦ (hnwO hm).1 (ovBase h.x.overCtrl h.x.over.mask, ovLen h.x.over.mask) (by simp)
  have hB : ∀ y ∈ P ++ Q, AgreeAt d d' y.1 y.2 := fun y hy ↦ AgreeAt.of_inRange fun q hq ↦ by
    by_cases hm : h.x.over.mask = 0
    · exact hall hm q
    · exact hW.off_block (hnw hm) (not_shared (hnwO hm) hy hq)
  have hO : ∀ q, InRange ra runBytes q ∨ InRange sa segBytes q ∨ InRange la 24 q ∨
      InRegions ro q → d'.get? q = d.get? q := fun q hq ↦ by
    by_cases hm : h.x.over.mask = 0
    · exact hall hm q
    · refine hW.off_block (hnw hm) fun hp ↦ hoff q hq ?_
      rw [hbl, overBlock, SegWalk.block_of_dvd (show 48 % 16 = 0 by decide) hm]
      exact ⟨(ovBase h.x.overCtrl h.x.over.mask, ovLen h.x.over.mask), by simp, hp⟩
  have hr : AgreeAt d d' ra runBytes := AgreeAt.of_inRange fun q hq ↦ hO q (.inl hq)
  have hs : AgreeAt d d' sa segBytes := AgreeAt.of_inRange fun q hq ↦ hO q (.inr (.inl hq))
  have hl : AgreeAt d d' la 24 := AgreeAt.of_inRange fun q hq ↦ hO q (.inr (.inr (.inl hq)))
  have he : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16 := fun c hc' ↦
    AgreeAt.of_inRange fun q hq ↦ hO q (.inr (.inr (.inr (hE c hc' q hq))))
  have hP1 : ∀ y ∈ hs0.block 40 ++ hc.block 4, y ∈ P ++ Q := fun y hy ↦
    List.mem_append_left _ (List.mem_append_left _ hy)
  have hP2 : ∀ y ∈ overBefore h, y ∈ P ++ Q := fun y hy ↦
    List.mem_append_left _ (List.mem_append_right _ hy)
  have hQ1 : ∀ y ∈ overAfter h, y ∈ P ++ Q := fun y hy ↦
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hy))
  have hQ2 : ∀ y ∈ rowBlocks rs, y ∈ P ++ Q := fun y hy ↦
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hy))
  have hQ3 : ∀ y ∈ lb, y ∈ P ++ Q := fun y hy ↦
    List.mem_append_right _ (List.mem_append_right _ hy)
  -- The other tables.
  have tSeeds := table_agree (size := 40) (ctrl := h.x.seedCtrl) (mask := h.x.seeds.mask)
    (ctrlB := h.x.seeds.ctrl) (d := d) (d' := d')
    (fun hm ↦ hB (_, _) (hP2 _ (by simp [overBefore, seedBlock, hm, Args.cellTableBlock])))
    (fun hm ↦ ⟨he _ (by simp [emptyCtrls, hm]), Kit.GenTableAt.ctrl_empty hP.seedsGen hm⟩)
  have tLinks := table_agree (size := 32) (ctrl := h.x.linkCtrl) (mask := h.x.links.mask)
    (ctrlB := h.x.links.ctrl) (d := d) (d' := d')
    (fun hm ↦ hB (_, _) (hQ1 _ (by
      simp [overAfter, SegWalk.block_of_dvd (size := 32) (by decide) hm])))
    (fun hm ↦ ⟨he _ (by simp [emptyCtrls, hm]), Kit.GenTableAt.ctrl_empty hP.linksGen hm⟩)
  obtain ⟨-, mpc, hrepc, -⟩ := hP.cache
  have tCache := table_agree (size := 16) (ctrl := h.cx.ctrl) (mask := h.cx.t.mask)
    (ctrlB := h.cx.t.ctrl) (d := d) (d' := d')
    (fun hm ↦ hB (_, _) (hQ1 _ (by
      simp [overAfter, SegWalk.block_of_dvd (size := 16) (by decide) hm])))
    (fun hm ↦ ⟨he _ (by simp [emptyCtrls, hm]), fun j hj ↦ (hrepc.empty hm).2.2 j (by omega)⟩)
  have hvecs : VecsAgree d d' h.x.linkCtrl h.x.links := fun i hi hf v hv ↦ by
    obtain ⟨v', hv', hin⟩ := hP.linkVecs.mem i hi hf
    rw [vecHdr_unique hv' hv] at hin
    exact vec_agree (fun b hb' ↦ hB b (hQ1 _ (List.mem_append_right _ (hin b hb')))) hv.2.2.2
  have hev : ∀ b ∈ h.x.events.block 32, AgreeAt d d' b.1 b.2 := fun b hb ↦
    hB b (hP2 _ (by simp [overBefore, hb]))
  have hfx : ∀ b ∈ h.x.fixups.block 12, AgreeAt d d' b.1 b.2 := fun b hb ↦
    hB b (hP2 _ (by simp [overBefore, hb]))
  -- The overlay.
  obtain ⟨hcA, hbA⟩ := hW.agree hnw hem
  have hO' := overTab_delta hW hseg.overlay (hs.sub (o := 120) (by decide)) hcA hbA
  have hG' := overGen_delta (D := D) hW.kept hG (hs.sub (o := 120) (by decide)) hcA hbA
  have hm := Kit.AgreeAt.moved hs
  let h' : SegHdrs := { h with x := { h.x with over := remapTab h.x.over D } }
  have hseg' : SegAt d' sa h'.x (remapOver g D) := {
    events := Kit.vecHdr_mv hseg.events (hm.sub0 (by decide))
    event := fun i hi ↦ EventAt.agree (hseg.event i hi) (vec_elem_agree hev hseg.events.2.2.2 hi)
    fixups := Kit.vecHdr_mv hseg.fixups (hm.sub (o := 24) (by decide))
    fixup := fun i hi ↦ FixupAt.agree (hseg.fixup i hi) (vec_elem_agree hfx hseg.fixups.2.2.2 hi)
    pending := Kit.vecHdr_mv hseg.pending (hm.sub (o := 48) (by decide))
    seeds := Kit.cellTable_mv hseg.seeds (hm.sub (o := 88) (by decide)) tSeeds.1 tSeeds.2
    overlay := hO'
    links := Kit.links_mv hseg.links (hm.sub (o := 152) (by decide)) tLinks.1 tLinks.2 hvecs
    own := ⟨Kit.wordMv 224 hseg.own.1 hm (by decide), Kit.wordMv 228 hseg.own.2.1 hm (by decide),
      Kit.wordMv 232 hseg.own.2.2.1 hm (by decide), Kit.wordMv 236 hseg.own.2.2.2 hm (by decide)⟩
    next := ⟨Kit.wordMv 240 hseg.next.1 hm (by decide), Kit.wordMv 244 hseg.next.2 hm (by decide)⟩
    used := Kit.wordMv 248 hseg.used hm (by decide)
    parLo := Kit.wordMv 256 hseg.parLo hm (by decide)
    counts := Kit.wordMv 260 hseg.counts hm (by decide)
    abandoned := Kit.wordMv 264 hseg.abandoned hm (by decide) }
  refine ⟨hs0, es, hc, pcs, h'.x, h', rs, lb,
    Kit.runAt_mv hrun (Kit.AgreeAt.moved hr)
      (fun b hb' ↦ hB b (hP1 _ (List.mem_append_left _ hb')))
      (fun b hb' ↦ hB b (hP1 _ (List.mem_append_right _ hb'))), hseg', ?_, rfl, hE⟩
  exact {
    hx := rfl
    seedsGen := Kit.genTable_mv hP.seedsGen (fun _ _ ↦ by simp [encSeed, HashTable.u32Bytes])
      (hm.sub (o := 88) (by decide)) tSeeds.1 tSeeds.2
    overGen := hG'
    linksGen := Kit.genTable_mv hP.linksGen
      (fun _ _ ↦ by simp [HashTable.enc32, HashTable.u32Bytes])
      (hm.sub (o := 152) (by decide)) tLinks.1 tLinks.2
    cache := Kit.cache_mv hP.cache (hm.sub (o := 192) (by decide)) tCache.1 tCache.2
    pending := PendingAt.agree hP.pending
      (vec_agree (v := h.x.pending) (fun b hb' ↦ hB b (hP2 _ (List.mem_append_left _
        (List.mem_append_right _ hb')))) hseg.pending.2.2.2)
    nbump := Kit.wordMv 265 hP.nbump hm (by decide)
    linkVecs := LinkVecsIn.agree hP.linkVecs fun i hi hf ↦
      (tLinks.2 i hi hf).sub (o := 8) (by decide)
    rows := fun t ht' ↦ Kit.rowTable_mv (hP.rows t ht')
      ((Kit.AgreeAt.moved hr).sub (o := 48 + 32 * t) (by unfold runBytes; omega))
      fun b hb' ↦ hB b (hQ2 _
        (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht', List.mem_append_left _ hb'⟩))
    counts := hP.counts
    prof := Kit.wordMv 240 hP.prof (Kit.AgreeAt.moved hr) (by decide)
    lanes := Kit.lanesAt_mv hP.lanes (Kit.AgreeAt.moved hl) fun b hb' ↦ hB b (hQ3 _ hb') }

/-- **The heap's rows**: the run's six tables, their blocks among the heap's and apart from the overlay's. -/
theorem heap_rows {ro : List Region} {ra sa la : BitVec 64} {r : Run} {g : Segment}
    {ks : Array KeccakState} {bl : List Region} (H : HeapAt ro d ra sa la r g ks bl) (hdj : Disjoint bl)
    (hT : OverTableAt d (sa + 120#64) ctrl t g.overlay) :
    ∃ rs : Nat → RowTable, (∀ i < 6, RowTableAt d (ra + BitVec.ofNat 64 (48 + 32 * i)) (rs i)) ∧
      (rowBlocks rs).Sublist bl ∧ ∀ b ∈ rowBlocks rs, t.mask ≠ 0 →
        Apart b.1 b.2 (ovBase ctrl t.mask) (ovLen t.mask) := by
  obtain ⟨hs0, es, hc, pcs, x, h, rs, lb, -, hseg, hP, rfl, -⟩ := H
  have hx := hP.hx
  subst hx
  have e1 : ctrl = h.x.overCtrl :=
    BitVec.eq_of_toNat_eq (hT.hdr.ptr.2.symm.trans hseg.overlay.hdr.ptr.2)
  have e2 : t.mask = h.x.over.mask := hT.hdr.mask.2.symm.trans hseg.overlay.hdr.mask.2
  refine ⟨rs, hP.rows, (List.sublist_append_right _ _).trans (List.sublist_append_left _ _),
    fun b hb hm ↦ ?_⟩
  rw [e2] at hm
  have h1 := (List.pairwise_append.mp (List.pairwise_append.mp hdj.2).1).2.2
    (ovBase h.x.overCtrl h.x.over.mask, ovLen h.x.over.mask) (List.mem_append_right _ (by
      rw [blocks_over, overBlock, SegWalk.block_of_dvd (show 48 % 16 = 0 by decide) hm]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))) b hb
  rw [e1, e2]
  simp only [Apart] at h1 ⊢
  omega

/-- **The output after the deltas are written**: it holds the segment with `D` applied to its overlay,
its tables' control bytes' pointers the old ones. -/
theorem outAt_delta {ro : List Region} {o : BitVec 64} {x : OutHdrs} {g : SegOut} {bl : List Region}
    (hO : OutAt d o x g)
    (H : HeapAt ro d' o (o + 288#64) (o + 560#64) g.1 (remapOver g.2.1 D) g.2.2 bl)
    (ho : AgreeAt d d' o outBytes) :
    ∃ x', OutAt d' o x' (g.1, remapOver g.2.1 D, g.2.2) ∧ x'.seg.seedCtrl = x.seg.seedCtrl ∧
      x'.seg.overCtrl = x.seg.overCtrl ∧ x'.seg.linkCtrl = x.seg.linkCtrl := by
  obtain ⟨x', hx'⟩ := Kit.objs_out_of H (Kit.AgreeAt.moved fun _ _ ↦ rfl) (Kit.AgreeAt.moved fun _ _ ↦ rfl)
    (Kit.AgreeAt.moved fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hs : AgreeAt d d' (o + 288#64) segBytes := ho.sub (o := 288) (by decide)
  exact ⟨x', hx',
    BitVec.eq_of_toNat_eq (hx'.seg.seeds.hdr.ptr.2.symm.trans
      (wAgree0 hO.seg.seeds.hdr.ptr (hs.sub (o := 88) (k := 32) (by decide)) (by decide)).2),
    BitVec.eq_of_toNat_eq (hx'.seg.overlay.hdr.ptr.2.symm.trans
      (wAgree0 hO.seg.overlay.hdr.ptr (hs.sub (o := 120) (k := 32) (by decide)) (by decide)).2),
    BitVec.eq_of_toNat_eq (hx'.seg.links.hdr.ptr.2.symm.trans
      (wAgree0 hO.seg.links.hdr.ptr (hs.sub (o := 152) (k := 32) (by decide)) (by decide)).2)⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
