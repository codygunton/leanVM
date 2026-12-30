module

public import ProverX64V3Clmul.Execute.Links.TableMem
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksModel
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksScan
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TakeEnv

/-!
# `merge`'s links in `segments::run` (x86-64): the loop over the table taken

- `TakenTab`: the table taken as the iterator reads it, in the memory `d0` at `Mid`: `takenTab_of`, from the
  output's facts there; `TakenTab.entries`, its full buckets are the segment's links;
- `MoveAt`: the loop's state after `v` items: memory holds the links moved so far (`linksTo`), the table and the
  `Vec`s of the items left are the call's;
- `MoveAt.group_win`, `MoveAt.bucket_win`: the windows of a group's control bytes and of a bucket.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RawTable segMerge)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview shape_of block_eq tblk)

open ProverX64V3Clmul.Execute.SegRun.Worker (of_mem_fullList mem_fullList)

@[expose] public section

/-- **The table taken**, as the iterator reads it in memory `d`: its control bytes, shape and items, each full
bucket's key and `Vec`. -/
structure TakenTab [Kraken.Labels] (T : RawTable (List Nat)) (ctrl : BitVec 64) (lvh : Nat → VecHdr)
    (links : Nat → List Nat) (d : DataMem) : Prop where
  align : ctrl.toNat % 16 = 0
  bytes : ∀ j < T.mask + 16, d.get? (ctrl + BitVec.ofNat 64 j) = some (T.ctrl j)
  shape : (lview T).Shape
  items : T.items = (lview T).fullList.length
  key : ∀ i ≤ T.mask, (T.ctrl i).toNat < 0x80 → WordAt d (linkBucket ctrl i) 4 (T.key i)
  vec : ∀ i ≤ T.mask, (T.ctrl i).toNat < 0x80 →
    VecHdrAt d (linkBucket ctrl i + 8#64) (lvh i) (T.val i).length
  elems : ∀ i ≤ T.mask, (T.ctrl i).toNat < 0x80 → Links.ElemsAt d (lvh i).ptr (T.val i)
  nonempty : ∀ i ≤ T.mask, (T.ctrl i).toNat < 0x80 → T.val i ≠ []
  empty : T.mask = 0 → ∀ i ≤ T.mask, ¬ (T.ctrl i).toNat < 0x80
  entries : EntriesOf T links
  uniq : ∀ i ≤ T.mask, ∀ i' ≤ T.mask, (T.ctrl i).toNat < 0x80 → (T.ctrl i').toNat < 0x80 → T.key i = T.key i' → i = i'

/-- The `Vec`s' blocks of the items left after `v`. -/
def leftBlocks (T : RawTable (List Nat)) (lvh : Nat → VecHdr) (v : Nat) : List Region :=
  ((lview T).fullList.drop v).flatMap fun i ↦ (lvh i).block 4

/-- **The loop at directive `i`, `v` items moved.** `d0` is the memory at `Mid`: the table and the `Vec`s of the
items left still hold what they held there. -/
structure MoveAt [ObPin] [Host] (c : Ctx) (i : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own ab : List Region) (σ : RtState)
    (tb : Option GPowHdr) (d0 : DataMem) (ctrl : BitVec 64) (T : RawTable (List Nat)) (lvh : Nat → VecHdr)
    (v : Nat) (st : MachineState) : Prop where
  env : MergeEnv c i s t yp p n bl own (ab ++ (HashTable.block 32 ctrl T.mask ++ leftBlocks T lvh v)) σ tb st
  passE : PassE c p n yp es'
  aEnd : AEnd c p (bnd n c.threads j) ab st.data.dmem
  held : HeldW c p n j yp st.data.dmem
  next : NextOut c j st.data.dmem
  same : ∀ q, InRegions (HashTable.block 32 ctrl T.mask ++ leftBlocks T lvh v) q ∨
    (T.mask = 0 ∧ InRange ctrl 16 q) → st.data.dmem.get? q = d0.get? q
  group : T.mask = 0 → ∀ q, InRange ctrl 16 q → InRegions c.KS.ro q
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut)
      (ob : BitVec 64) (obl : Nat → List Region),
    MergeOuts c yp p n j own s' gs w g ob obl
      (g.1, taken (midSeg w.1 g (lastOf j gs.length)), g.2.2) st.data.dmem ∧
    TakenTab T ctrl lvh g.2.1.links d0 ∧
    segMerge w g p (bnd n c.threads j) (lastOf j gs.length) =
      mergeRest (ensured w.1 g) { w.2.1 with steps := w.2.1.steps + g.1.steps } w.2.2
        (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length) ∧
    ObjsHeld c σ tb st.data.dmem
      ({ ensured w.1 g with links := (linksTo (ownOf (midSeg w.1 g (lastOf j gs.length))) T
          ((lview T).fullList.take v) (ensured w.1 g).links) },
        { w.2.1 with steps := w.2.1.steps + g.1.steps }, w.2.2) (c.es0 ++ es') bl

end

public section

/-- The item `v`'s `Vec`, then those left after it. -/
theorem leftBlocks_succ {T : RawTable (List Nat)} {lvh : Nat → VecHdr} {v i : Nat}
    (h : (lview T).fullList[v]? = some i) : leftBlocks T lvh v = (lvh i).block 4 ++ leftBlocks T lvh (v + 1) := by
  obtain ⟨hv, rfl⟩ := List.getElem?_eq_some_iff.mp h
  unfold leftBlocks
  rw [List.drop_eq_getElem_cons hv, List.flatMap_cons]

/-- **The full buckets of a table that holds a map** are its entries. -/
theorem entriesOf_of_rep {T : RawTable (List Nat)} (hs : (lview T).Shape) {m : Nat → Option (List Nat)}
    (hr : T.Rep m) {links : Nat → List Nat} (hl : ∀ k, (m k).getD [] = links k) : EntriesOf T links := by
  refine ⟨m, fun k v ↦ ⟨fun h ↦ ?_, ?_⟩, hl⟩
  · obtain ⟨q, -, u, hu, hc, hk, -⟩ := hr.reach k v h
    have hp : T.probeAt (ProverAsm.Model.Segments.foldHash k) q ≤ T.mask :=
      ProverAsm.Model.Segments.RawTable.probeAt_le T _ q
    have hf : (T.ctrl (T.probeAt (ProverAsm.Model.Segments.foldHash k) q + u)).toNat < 0x80 := by
      rw [hc]
      exact ProverAsm.Model.Segments.RawTable.h2_lt k
    have hv := hr.full _ (by omega) hf
    rw [hk, h] at hv
    refine ⟨_, Nat.and_le_right, ?_, hk, (Option.some.inj hv).symm⟩
    have e : T.ctrl (T.probeAt (ProverAsm.Model.Segments.foldHash k) q + u) =
        T.ctrl ((T.probeAt (ProverAsm.Model.Segments.foldHash k) q + u) &&& T.mask) :=
      hs.ctrl_full (t := lview T) hp hu hf
    rw [← e]
    exact hf
  · rintro ⟨i, hi, hf, rfl, rfl⟩
    have e : i &&& T.mask = i := (hs.and_mask i).trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi))
    have h := hr.full i (by omega) hf
    rwa [e] at h

/-- **The table taken**, from the output's facts at `Mid`. -/
theorem takenTab_of [Kraken.Labels] {T : RawTable (List Nat)} {ctrl a : BitVec 64} {lvh : Nat → VecHdr}
    {links : Nat → List Nat} {d : DataMem} (hL : LinksAt d a ctrl T links)
    (hG : SegWalk.GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d a ctrl T)
    (hv : ∀ i ≤ T.mask, (T.ctrl i).toNat < 0x80 →
      VecHdrAt d (linkBucket ctrl i + 8#64) (lvh i) (T.val i).length) : TakenTab T ctrl lvh links d := by
  obtain ⟨g, hRT, hgm, hgi, hgc, hgk, -, mp, hrep, -⟩ := hG
  have hs : (lview T).Shape := shape_of (t := g) hgm.symm (fun j ↦ (hgc j).symm) hrep.shape
  obtain ⟨m, hr, hl⟩ := hL.rep
  refine ⟨hRT.align, fun j hj ↦ ?_, hs, ?_, fun i hi hf ↦ (hL.full i hi hf).1, hv,
    fun i hi hf ↦ ?_, hL.nonempty, fun h0 i hi ↦ ?_, entriesOf_of_rep hs hr hl, fun i hi i' hi' hf hf' he ↦ ?_⟩
  · rw [hRT.ctrlBytes j (by simp only [HashTable.ctrlLen, hgm]; exact hj), hgc]
  · rw [← hgi, hrep.items]
    simp only [HashTable.RawTable.count, HashTable.RawTable.fullList, HashTable.RawTable.Full, lview, hgm, hgc]
    congr 1
  · obtain ⟨-, h', h1, h2⟩ := hL.full i hi hf
    rw [SegWalk.vecHdr_unique (hv i hi hf) h1]
    exact h2
  · rw [← hgc, (hrep.empty (hgm.trans h0)).2.2 i (by omega)]
    decide
  · refine hrep.uniq i (hgm.symm ▸ hi) i' (hgm.symm ▸ hi') ?_ ?_ (UInt32.toNat_inj.mp ?_)
    · show (g.ctrl i).toNat < 0x80
      rwa [hgc]
    · show (g.ctrl i').toNat < 0x80
      rwa [hgc]
    · rw [hgk, hgk, he]

/-- **Item `v`'s key is none of the items' before it.** -/
theorem TakenTab.fresh [Kraken.Labels] {T : RawTable (List Nat)} {ctrl : BitVec 64} {lvh : Nat → VecHdr}
    {links : Nat → List Nat} {d : DataMem} (h : TakenTab T ctrl lvh links d) {v x : Nat}
    (hx : (lview T).fullList[v]? = some x) : ∀ y ∈ (lview T).fullList.take v, T.key y ≠ T.key x := fun y hy he ↦ by
  obtain ⟨hv, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hnd : (lview T).fullList.Nodup := by
    unfold HashTable.RawTable.fullList
    exact List.nodup_range.filter _
  obtain ⟨u, hu, hu'⟩ := List.getElem_of_mem hy
  rw [List.length_take] at hu
  rw [List.getElem_take] at hu'
  obtain ⟨a1, a2⟩ := of_mem_fullList (List.getElem_mem (show u < (lview T).fullList.length by omega))
  obtain ⟨b1, b2⟩ := of_mem_fullList (List.getElem_mem hv)
  have e := h.uniq _ a1 _ b1 a2 b2 (by rw [hu']; exact he)
  have := (List.Nodup.getElem_inj_iff hnd).mp e
  omega

variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j v : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {tb : Option GPowHdr}
  {σ : RtState} {st : MachineState} {d0 : DataMem} {ctrl : BitVec 64} {T : RawTable (List Nat)}
  {lvh : Nat → VecHdr}

/-- An output's block is none of the extra ones. -/
theorem MergeEnv.ne_extra {xb : List Region} (hE : MergeEnv c i s t yp p n bl own xb σ tb st) {x y : Region}
    (hx : x ∈ xb) (hy : y ∈ own) : x ≠ y := fun e ↦ by
  subst e
  have h := (List.pairwise_append.mp hE.disj.2).2.2 x (List.mem_append_right _ hy) x hx
  have := (hE.ownLive x (List.mem_append_right _ hx)).2
  unfold Apart at h
  omega

/-- **A window of the table taken**, writable. -/
theorem MoveAt.winTab [ObPin] (hL : Layout c) (h : MoveAt c i s t yp p n j es' bl own ab σ tb d0 ctrl T lvh v st)
    (h0 : T.mask ≠ 0) {ob : BitVec 64} {L : Nat} (hob : (ob, outBytes * L) ∈ own) (hj : j < L) {x sz : Nat}
    (hsz : 0 < sz) (hx : x + sz ≤ 33 * (T.mask + 1) + 16) :
    WinL c st.data.dmem (slot ob j) (ctrl - BitVec.ofNat 64 (32 * (T.mask + 1)) + BitVec.ofNat 64 x) sz := by
  have hb : tblk ctrl T.mask ∈ ab ++ (HashTable.block 32 ctrl T.mask ++ leftBlocks T lvh v) := by
    rw [block_eq h0]
    simp
  have hj' : outBytes * j + 584 ≤ outBytes * L := by
    unfold outBytes
    omega
  exact win_live hL h.env.base.sofar (List.mem_append_right _ hb)
    (List.mem_append_left _ (List.mem_append_right _ hob)) (h.env.ne_extra hb hob) hj' hsz hx

/-- **A group of the table taken**: its window and its bytes, 16-aligned; the first, or a whole one. -/
theorem MoveAt.group_win [ObPin] (hL : Layout c) (hK : KitImage c)
    (h : MoveAt c i s t yp p n j es' bl own ab σ tb d0 ctrl T lvh v st) {links : Nat → List Nat}
    (hT : TakenTab T ctrl lvh links d0) {ob : BitVec 64} {L : Nat} (hob : (ob, outBytes * L) ∈ own) (hj : j < L)
    {G : Nat} (hG : G = 0 ∨ 16 * G + 16 ≤ T.mask + 1) :
    WinOk c st.data.dmem (slot ob j) (ctrl + BitVec.ofNat 64 (16 * G)) 16 ∧
      (ctrl + BitVec.ofNat 64 (16 * G)).toNat % 16 = 0 ∧
      ∀ u < 16, st.data.dmem.get? (ctrl + BitVec.ofNat 64 (16 * G) + BitVec.ofNat 64 u) =
        some (T.ctrl (16 * G + u)) := by
  have hal := hT.align
  have ha : (ctrl + BitVec.ofNat 64 (16 * G)).toNat % 16 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hby : ∀ u < 16, (InRegions (HashTable.block 32 ctrl T.mask ++ leftBlocks T lvh v)
      (ctrl + BitVec.ofNat 64 (16 * G + u)) ∨ T.mask = 0 ∧ InRange ctrl 16 (ctrl + BitVec.ofNat 64 (16 * G + u))) →
      st.data.dmem.get? (ctrl + BitVec.ofNat 64 (16 * G) + BitVec.ofNat 64 u) =
        some (T.ctrl (16 * G + u)) := fun u hu hq ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.same _ hq]
    exact hT.bytes _ (by omega)
  by_cases h0 : T.mask = 0
  · obtain rfl : G = 0 := hG.resolve_right (by omega)
    refine ⟨?_, ha, fun u hu ↦ hby u hu (.inr ⟨h0, ?_⟩)⟩
    · rw [show ctrl + BitVec.ofNat 64 (16 * 0) = ctrl from BitVec.add_zero ctrl]
      exact h.env.winRo hob hj (by decide) (by unfold NoWrap; omega) fun q hq ↦ hK q (.inl (h.group h0 q hq))
    · rw [Nat.mul_zero, Nat.zero_add]
      exact ProverX64V3Clmul.Hints.inRange_off0 hu
  · have hw := (h.winTab hL h0 hob hj (x := 32 * (T.mask + 1) + 16 * G) (sz := 16) (by decide) (by omega)).win.ok
    rw [sub_add_off] at hw
    refine ⟨hw, ha, fun u hu ↦ hby u hu (.inl ⟨tblk ctrl T.mask, List.mem_append_left _ ?_, ?_⟩)⟩
    · rw [block_eq h0]
      exact List.mem_singleton_self _
    · rw [← sub_add_off ctrl (32 * (T.mask + 1)) (16 * G + u)]
      exact ProverX64V3Clmul.Hints.inRange_off0
        (show 32 * (T.mask + 1) + (16 * G + u) < 33 * (T.mask + 1) + 16 by omega)

/-- **A bucket of the table taken**: its window, its key and its `Vec`'s header. -/
theorem MoveAt.bucket_win [ObPin] (hL : Layout c)
    (h : MoveAt c i s t yp p n j es' bl own ab σ tb d0 ctrl T lvh v st) {links : Nat → List Nat}
    (hT : TakenTab T ctrl lvh links d0) {ob : BitVec 64} {L : Nat} (hob : (ob, outBytes * L) ∈ own) (hj : j < L)
    (h0 : T.mask ≠ 0) {x : Nat} (hx : x ≤ T.mask) (hf : (T.ctrl x).toNat < 0x80) :
    WinL c st.data.dmem (slot ob j) (linkBucket ctrl x) 32 ∧ WordAt st.data.dmem (linkBucket ctrl x) 4 (T.key x) ∧
      VecHdrAt st.data.dmem (linkBucket ctrl x + 8#64) (lvh x) (T.val x).length := by
  have e : linkBucket ctrl x =
      ctrl - BitVec.ofNat 64 (32 * (T.mask + 1)) + BitVec.ofNat 64 (32 * (T.mask - x)) := by
    unfold linkBucket
    rw [show 32 * (T.mask + 1) = 32 * (T.mask - x) + 32 * (x + 1) by omega, BitVec.ofNat_add,
      BitVec.add_comm (BitVec.ofNat 64 (32 * (T.mask - x))), ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have ag : SegWalk.AgreeAt d0 st.data.dmem (linkBucket ctrl x) 32 := fun u hu ↦ by
    refine h.same _ (.inl ⟨tblk ctrl T.mask, List.mem_append_left _ ?_, ?_⟩)
    · rw [block_eq h0]
      exact List.mem_singleton_self _
    · rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverX64V3Clmul.Hints.inRange_off0
        (show 32 * (T.mask - x) + u < 33 * (T.mask + 1) + 16 by omega)
  refine ⟨?_, WordAt.of_agree (hT.key x hx hf) (ag.sub0 (by decide)),
    SegWalk.VecHdrAt.agree (hT.vec x hx hf) (ag.sub (o := 8) (by decide))⟩
  rw [e]
  exact h.winTab hL h0 hob hj (by decide) (by omega)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
