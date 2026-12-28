module

public import ProverX64V3Clmul.Execute.Links.Insert

/-!
# `link` (x86-64): an element pushed onto a key's `Vec`

- `hit_stage`: at the bucket found, the machine loads the `Vec`'s length and compares it with the
  capacity: to the push, or to the growth when full.
- `grow_stage`: `grow_one` on a full `Vec`: a step to the same table with the `Vec`'s block regrown.
- `push_stage`: the element written, the length one up.
- `push_half`: the whole of `entry(x).or_default().push(y)`, from the probe's first group to the
  copy's end.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Statement.RawVec (GrowOneSpecFor GrowOnePreFor GrowOnePostFor GrownPost RawVecAt)

open ProverAsm.Runtime.HashTable (foldHash32)

open ProverX64V3Clmul.Execute.SegRun (linkBucket)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange vec_agree wAgree0 wAgreeOff
  not_both_off base_off apart_of_bytes disjoint_replace)

open ProverX64V3Clmul.Execute.WalkMem (u32GrowOneLabel)

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome toNat_add_of_lt)

open ProverX64V3Clmul.Hints (inRange_off0)

open ProverX64V3Clmul.Pool.Fixups (H2At load_eval wordAt_lt)

public section

/-! ## The blocks of two buckets -/

/-- Different buckets' `Vec`s' blocks are apart. -/
theorem gBlocks_apart {K V : Type} {g : HashTable.RawTable K V} {lvh : Nat → VecHdr}
    (h : (gBlocks g lvh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) {i j : Nat} (hi : i ≤ g.mask)
    (hfi : g.Full i) (hj : j ≤ g.mask) (hfj : g.Full j) (hne : i ≠ j) :
    ∀ a ∈ (lvh i).block 4, ∀ b ∈ (lvh j).block 4, Apart a.1 a.2 b.1 b.2 := by
  have h' := (List.pairwise_flatMap.1 h).2
  have : Std.Symm fun i j ↦ ∀ a ∈ (lvh i).block 4, ∀ b ∈ (lvh j).block 4,
      Apart a.1 a.2 b.1 b.2 := ⟨fun _ _ hab a ha b hb ↦ apart_symm (hab b hb a ha)⟩
  exact List.Pairwise.forall h'
    (mem_fullL.2 ⟨hi, hfi⟩) (mem_fullL.2 ⟨hj, hfj⟩) hne

theorem setVal_self {K V : Type} (g : HashTable.RawTable K V) (i : Nat) :
    setVal g i (g.val i) = g := by
  obtain ⟨m, it, gr, c, k, v⟩ := g
  simp only [setVal, HashTable.RawTable.mk.injEq, true_and]
  funext j
  split
  · rename_i h; rw [h]
  · rfl

variable [Host] {c : LCtx} {x y : UInt32} {r9 ctrl : BitVec 64} {g : LinkG}
  {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {σ : RtState}
  {mp : UInt32 → Option (List Nat)} {lvh : Nat → VecHdr} {i : Nat}

/-- A bucket's words, at its offsets. -/
theorem bucket_words {d : DataMem} (H : LH c σ d ctrl g mp lvh) (hi : i ≤ g.mask) (hf : g.Full i) :
    WordAt d (linkBucket ctrl i + BitVec.ofNat 64 8) 8 (lvh i).cap.toNat ∧
      WordAt d (linkBucket ctrl i + BitVec.ofNat 64 16) 8 (lvh i).ptr.toNat ∧
      WordAt d (linkBucket ctrl i + BitVec.ofNat 64 24) 8 (g.val i).length := by
  obtain ⟨h1, h2, h3, -⟩ := H.tab.hdr i hi hf
  refine ⟨h1, ?_, ?_⟩
  · rw [show linkBucket ctrl i + BitVec.ofNat 64 16 = linkBucket ctrl i + 8#64 + 8#64 from by
      rw [BitVec.add_assoc]; rfl]; exact h2
  · rw [show linkBucket ctrl i + BitVec.ofNat 64 24 = linkBucket ctrl i + 8#64 + 16#64 from by
      rw [BitVec.add_assoc]; rfl]; exact h3

/-- **`grow_one`'s precondition** on bucket `i`'s `Vec`. -/
theorem growPre {m : MachineData} (H : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo)
    (hrsp : rspOf m = c.F) (hdf : m.df = false) (hi : i ≤ g.mask) (hf : g.Full i)
    (hrdi : reg m .rdi = linkBucket ctrl i + 8#64) : GrowOnePreFor 4 c.rt c.S σ (lvh i) m := by
  have hm := H.mask_ne hi hf
  have hT := LH.mem_tblk (ctrl := ctrl) (lvh := lvh) hm
  have hTn := (H.blk hT).2.1
  have hbl : ∀ b ∈ (lvh i).block 4, b ∈ gBlocks g lvh := fun b hb ↦ mem_gBlocks.2 ⟨i, hi, hf, hb⟩
  have hbl' : ∀ b ∈ (lvh i).block 4, b ∈ lb ctrl g lvh := fun b hb ↦
    List.mem_append_right _ (hbl b hb)
  have ea : linkBucket ctrl i + 8#64 = (tblk ctrl g.mask).1 +
      BitVec.ofNat 64 (32 * (g.mask + 1) - 32 * (i + 1) + 8) := by
    rw [bucket_base ctrl hi, BitVec.ofNat_add, BitVec.add_assoc]
  have hai : ∀ p, InRange (linkBucket ctrl i + 8#64) 16 p →
      InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p := fun p hp ↦
    inRange_part hTn (by simp only [tblk]; omega) (ea ▸ hp)
  have hpw := H.disj
  rw [lb, List.pairwise_append, tableBlock_eq hm] at hpw
  have hsn : NoWrap c.stk.1 (c.S + 8) := by
    have := LH.stkNw G; unfold NoWrap at this ⊢; simp only [LCtx.stk, frameBytes] at this ⊢; omega
  have han : NoWrap (linkBucket ctrl i + 8#64) 16 := by
    have := (H.off_bucket G hm hi).sub (o := 8) (k := 16) (by decide) (by decide)
    exact this.2.1
  have es : stackRegion m c.S = (c.stk.1, c.S + 8) := by unfold stackRegion; rw [hrsp]; rfl
  unfold GrowOnePreFor
  simp only [hrdi]
  refine ⟨hdf, H.rtPre G hrsp, ⟨(H.tab.hdr i hi hf).1, (H.tab.hdr i hi hf).2.1⟩, ?_,
    fun b hb ↦ ⟨H.live b (hbl' b hb), (H.blk (hbl' b hb)).1, (H.blk (hbl' b hb)).2.1⟩, ?_, ?_, ?_⟩
  · by_cases hc : (lvh i).cap = 0
    · rw [hc]; decide
    · have : ((lvh i).ptr, 4 * (lvh i).cap.toNat) ∈ (lvh i).block 4 := by
        simp only [VecHdr.block, hc, ↓reduceIte, List.mem_singleton]
      exact (H.blk (hbl' _ this)).2.2.2
  · rw [es]
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact han
      · exact hsn
      · exact (H.blk (hbl' r hr)).2.1
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ H.apart_blk (hbl' r hr) hsn (by omega) fun q hq ↦
        G.wr (.inl hq), (List.pairwise_flatMap.1 hpw.2.1).1 i (mem_fullL.2 ⟨hi, hf⟩)⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact apart_of_bytes (x := (_, _)) (b := (_, _)) han hsn (Nat.succ_pos 15)
          (by show 0 < c.S + 8; omega) fun p h1 h2 ↦
          (H.off p (G.wr (.inl h2))).2.2 ⟨_, hT, hai p h1⟩
      · exact apart_of_bytes (x := (_, _)) han (H.blk (hbl' r hr)).2.1 (Nat.succ_pos 15)
          (H.blk (hbl' r hr)).2.2.1 fun p h1 h2 ↦ not_inRange_of_apart' hTn
            (H.blk (hbl' r hr)).2.1 (hpw.2.2 _ (List.mem_singleton_self _) r (hbl r hr)) (hai p h1) h2
  · rintro p ⟨r, hr, hp⟩
    rw [List.mem_singleton] at hr
    subst hr
    have := H.la.1 _ (H.live _ hT) _ (hai p hp)
    rwa [base_off] at this
  · exact fun l hl j hj hp ↦ H.got.2.1 _ (H.live _ hT) l hl j hj (hai _ hp)

/-- **Bucket `i`'s `Vec` regrown on the links held** (`GrownPost`): in another block, its elements among the
`keep` first ones kept (`hkeep`), its new capacity as `P` says, not below its length (`hP`). -/
theorem LH.regrown {m m' : MachineData} {P : Nat → Prop} {keep : Nat} (H : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo)
    (hrsp : rspOf m = c.F) (hi : i ≤ g.mask) (hf : g.Full i)
    (hrdi : reg m .rdi = linkBucket ctrl i + 8#64) (hkeep : (g.val i).length ≤ keep)
    (hP : ∀ n, P n → (g.val i).length ≤ n) (hp : GrownPost 4 4 c.rt c.S σ (lvh i) P keep m m') :
    ∃ σ' lvh', LStep c σ (lb ctrl g lvh) σ' (lb ctrl g lvh') m m' ∧
      LH c σ' m'.dmem ctrl g mp lvh' ∧ P (lvh' i).cap.toNat := by
  unfold GrownPost at hp
  simp only [hrdi] at hp
  obtain ⟨σ', h', hrp, hraw, hcap, -, -, hbl, hbytes, hlv, hmv, hno, -, hhole, -⟩ := hp
  have hm := H.mask_ne hi hf
  have hT := LH.mem_tblk (ctrl := ctrl) (lvh := lvh) hm
  have hTn := (H.blk hT).2.1
  have hold : ∀ b ∈ (lvh i).block 4, b ∈ gBlocks g lvh := fun b hb ↦ mem_gBlocks.2 ⟨i, hi, hf, hb⟩
  have hold' : ∀ b ∈ (lvh i).block 4, b ∈ lb ctrl g lvh := fun b hb ↦
    List.mem_append_right _ (hold b hb)
  have ea : linkBucket ctrl i + 8#64 = (tblk ctrl g.mask).1 +
      BitVec.ofNat 64 (32 * (g.mask + 1) - 32 * (i + 1) + 8) := by
    rw [bucket_base ctrl hi, BitVec.ofNat_add, BitVec.add_assoc]
  have hai : ∀ p, InRange (linkBucket ctrl i + 8#64) 16 p →
      InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p := fun p hp ↦
    inRange_part hTn (by simp only [tblk]; omega) (ea ▸ hp)
  have hpw := H.disj
  rw [lb, List.pairwise_append, tableBlock_eq hm] at hpw
  -- A live byte of the links outside the header of the `Vec` and its old block is kept.
  have hget : ∀ p, (∃ b ∈ lb ctrl g lvh, InRange b.1 b.2 p) ∨ c.Stat p ∧ ¬ InRange c.stk.1 c.stk.2 p →
      ¬ InRange (linkBucket ctrl i + 8#64) 16 p → ¬ InRegions ((lvh i).block 4) p →
      m'.dmem.get? p = m.dmem.get? p := by
    intro p hin h1 h2
    refine hrp.2.2.2.1 p ?_
    have hown : ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRange c.stk.1 (c.S + 8) p := by
      rcases hin with ⟨b, hb, hpb⟩ | ⟨hs, hns⟩
      · have h0 := H.la.1 b (H.live b hb) _ hpb
        rw [base_off] at h0
        exact ⟨h0, SegWalk.mapped_byte (H.blk hb).1 hpb, fun h ↦
          (H.off p (G.wr (.inl h))).2.2 ⟨b, hb, hpb⟩⟩
      · exact ⟨(H.off p hs).2.1, (H.off p hs).1, fun h ↦ hns (inRange_mono h
          (by simp only [LCtx.stk, frameBytes]; omega))⟩
    rintro (h | h | (h | h) | h)
    · exact hown.1 h
    · refine hown.2.2 (stk_wr (m := m) G ?_ hrsp)
      unfold scratch at h
      exact inRange_mono h (by omega)
    · exact h1 h
    · exact h2 h
    · exact not_isNone_of_isSome hown.2.1 h
  have hTold : ∀ p, InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p →
      ¬ InRegions ((lvh i).block 4) p := fun p hp ⟨b, hb, hpb⟩ ↦
    not_inRange_of_apart' hTn (H.blk (hold' b hb)).2.1
      (hpw.2.2 _ (List.mem_singleton_self _) b (hold b hb)) hp hpb
  have hTget : ∀ p, InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p →
      ¬ InRange (linkBucket ctrl i + 8#64) 16 p → m'.dmem.get? p = m.dmem.get? p := fun p hp h1 ↦
    hget p (.inl ⟨_, hT, hp⟩) h1 (hTold p hp)
  have hd : ∀ {o n p}, o + n ≤ 32 * (g.mask + 1) + g.mask + 1 + 16 →
      (o + n ≤ 32 * (g.mask + 1) - 32 * (i + 1) + 8 ∨
        32 * (g.mask + 1) - 32 * (i + 1) + 24 ≤ o) →
      InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o) n p → m'.dmem.get? p = m.dmem.get? p :=
    fun h1 h2 h3 ↦ hTget _ (inRange_part hTn (by simp only [tblk]; omega) h3) fun h4 ↦
      not_both_off hTn (by simp only [tblk]; omega) (by simp only [tblk]; omega) (by omega) h3
        (ea ▸ h4)
  have hhdrget : ∀ p, InRange c.hdr 32 p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    hget p (.inr ⟨G.wr (.inr hp), fun h ↦ not_inRange_of_apart' (LH.stkNw G) G.selfNw G.stkSelf h
        (inRange_part G.selfNw G.hdrIn hp)⟩)
      (fun h ↦ (H.off p (G.wr (.inr hp))).2.2 ⟨_, hT, hai p h⟩)
      fun ⟨b, hb, h⟩ ↦ (H.off p (G.wr (.inr hp))).2.2 ⟨b, hold' b hb, h⟩
  have hcap' : (g.val i).length ≤ h'.cap.toNat := hP _ hcap
  have hbk : ∀ j < 32, InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 (linkBucket ctrl i + BitVec.ofNat 64 j) :=
    fun j hj ↦ by
      rw [bucket_base ctrl hi]
      exact inRange_part hTn (by simp only [tblk]; omega) (ProverX64V3Clmul.Hints.inRange_off0 hj)
  have hbkOwn : ∀ j < 32, ¬ σ.own (linkBucket ctrl i + BitVec.ofNat 64 j) := fun j hj h ↦ by
    have h0 := H.la.1 _ (H.live _ hT) _ (hbk j hj)
    rw [base_off] at h0
    exact h0 h
  -- The table.
  have hbI := bucket_base ctrl hi
  obtain ⟨w8, w16, w24⟩ := bucket_words H hi hf
  have hset : LTab m'.dmem c.hdr ctrl (setVal g i (g.val i))
      (fun k ↦ if k = g.key i then some (g.val i) else mp k) fun j ↦ if j = i then h' else lvh j := by
    refine H.tab.setVec hi hf (AgreeAt.of_inRange hhdrget) (AgreeAt.of_inRange fun p hp ↦ ?_)
      (AgreeAt.of_inRange fun p hp ↦ ?_) (fun j hj ↦ hrp.1.2 _ (fun h ↦ h.elim (hbkOwn j hj)
        (hTold _ (hbk j hj))) ((H.off_bucket G hm hi).1 j hj))
      ⟨hraw.1, hraw.2, ?_, hcap'⟩ (fun j hj ↦ ?_) fun j hj hfj hne ↦
        ⟨AgreeAt.of_inRange fun p hp ↦ ?_, vec_agree (fun b hb ↦ AgreeAt.of_inRange fun p hp ↦ ?_)
          (H.tab.hdr j hj hfj).2.2.2⟩
    · rw [ctrl_base ctrl g.mask] at hp
      unfold HashTable.ctrlLen at hp
      exact hd (by omega) (.inr (by omega)) hp
    · rw [hbI] at hp
      exact hd (by omega) (.inl (by omega)) hp
    · rw [show linkBucket ctrl i + 8#64 + 16#64 = linkBucket ctrl i + BitVec.ofNat 64 24 from by
        rw [BitVec.add_assoc]; rfl]
      refine w24.of_agree fun t ht ↦ ?_
      have : InRange (linkBucket ctrl i + BitVec.ofNat 64 24) 8
          (linkBucket ctrl i + BitVec.ofNat 64 24 + BitVec.ofNat 64 t) := inRange_off0 ht
      rw [hbI, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      rw [hbI, BitVec.add_assoc _ (BitVec.ofNat 64 _) (BitVec.ofNat 64 24), ← BitVec.ofNat_add]
      exact hd (by omega) (.inr (by omega)) this
    · have hw := H.tab.elems i hi hf j hj
      refine hw.move fun t ht ↦ ?_
      have hlt : 4 * j + t < 4 * keep := by omega
      have hb := hbytes (4 * j + t) (by simpa [NativeRustcX64.bytesOf] using hlt)
      have hmp := hw.1 t ht
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hmp
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hmp
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hv, Option.getD_some]
    · have hbj := bucket_base ctrl hj
      rw [hbj] at hp
      exact hd (by omega) (by omega) hp
    · have hbB : b ∈ gBlocks g lvh := mem_gBlocks.2 ⟨j, hj, hfj, hb⟩
      have hbl0 : b ∈ lb ctrl g lvh := List.mem_append_right _ hbB
      refine hget p (.inl ⟨b, hbl0, hp⟩) (fun h ↦ ?_) fun ⟨r, hr, h⟩ ↦ ?_
      · exact not_inRange_of_apart' hTn (H.blk hbl0).2.1
          (hpw.2.2 _ (List.mem_singleton_self _) b hbB) (hai p h) hp
      · exact not_inRange_of_apart' (H.blk (hold' r hr)).2.1 (H.blk hbl0).2.1
          (gBlocks_apart hpw.2.1 hi hf hj hfj (Ne.symm hne) r hr b hb) h hp
  have hmp : (fun k ↦ if k = g.key i then some (g.val i) else mp k) = mp := by
    funext k
    split
    · rename_i h; rw [h]; exact (H.tab.rep.full i hi hf).symm
    · rfl
  rw [setVal_self, hmp] at hset
  -- The blocks.
  obtain ⟨A, C, hA, hA'⟩ := gBlocks_split hi hf lvh
  have hA2 := hA' g h' rfl rfl
  have hsrc := moved_src hmv
  have hform := vecBlock_form (lvh i)
  have hP : lb ctrl g lvh = (tblk ctrl g.mask :: A) ++ (lvh i).block 4 ++ C := by
    rw [lb, hA, tableBlock_eq hm]; simp only [List.cons_append, List.nil_append]
  have hP' : lb ctrl g (fun j ↦ if j = i then h' else lvh j) =
      (tblk ctrl g.mask :: A) ++ h'.block 4 ++ C := by
    rw [lb, hA2, tableBlock_eq hm]; simp only [List.cons_append, List.nil_append]
  have hDj : Disjoint ((tblk ctrl g.mask :: A) ++ (lvh i).block 4 ++ C) :=
    hP ▸ ⟨fun r hr ↦ (H.blk hr).2.1, H.disj⟩
  have hkeep : ∀ r ∈ (tblk ctrl g.mask :: A) ++ C, r ∈ lb ctrl g lvh := fun r hr ↦ by
    rw [hP]; simp only [List.mem_append] at hr ⊢; tauto
  have hkapart : ∀ r ∈ (tblk ctrl g.mask :: A) ++ C, ∀ b ∈ (lvh i).block 4,
      Apart r.1 r.2 b.1 b.2 := by
    have h2 := hDj.2
    rw [List.pairwise_append, List.pairwise_append] at h2
    intro r hr b hb
    rcases List.mem_append.1 hr with hr | hr
    · exact h2.1.2.2 r hr b hb
    · exact apart_symm (h2.2.2 b (List.mem_append_right _ hb) r hr)
  have hnew : ∀ r ∈ (tblk ctrl g.mask :: A) ++ C, ∀ b ∈ h'.block 4, Apart r.1 r.2 b.1 b.2 := by
    intro r hr b hb
    have hrk := H.blk (hkeep r hr)
    have hb1 := hbl b hb
    refine apart_of_bytes hrk.2.1 hb1.2.2 hrk.2.2.1 (hrp.2.2.1.2.2 b hb1.1).2.2.2.2.1 fun p h1 h2 ↦ ?_
    rcases hsrc p ⟨b, hb, h2⟩ with h | h | ⟨q, hq, h⟩
    · have := H.la.1 r (H.live r (hkeep r hr)) _ h1
      rw [base_off] at this
      exact this h
    · exact not_isNone_of_isSome (SegWalk.mapped_byte hrk.1 h1) h
    · exact not_inRange_of_apart' hrk.2.1 (H.blk (hold' q hq)).2.1 (hkapart r hr q hq) h1 h
  have hDj' : Disjoint ((tblk ctrl g.mask :: A) ++ h'.block 4 ++ C) := by
    refine disjoint_replace hDj ⟨fun b hb ↦ (hbl b hb).2.2, ?_⟩ hnew
    rcases vecBlock_form h' with e | ⟨r, e, -⟩ <;> rw [e]
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
  have hs : LStep c σ (lb ctrl g lvh) σ' (lb ctrl g fun j ↦ if j = i then h' else lvh j) m m' := by
    refine LStep.of_post H G hrsp hrp (fun _ ↦ id) (fun p hp ↦ ?_) hhole (fun q hq ↦ .inr ⟨_, hT, hai q hq⟩)
      (keep := (tblk ctrl g.mask :: A) ++ C) (new := h'.block 4) (fun b ↦ ?_) (fun b hb hb' ↦
        not_apart_self (H.blk (hold' b hb)).2.2.1 (hkapart b hb' b hb)) (fun b ↦ ?_) (fun b ↦ ?_) hsrc
    · rcases hrp.2.2.2.2.1 p hp with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact absurd hp (hno p ⟨_, List.mem_singleton_self _, h⟩)
      · exact .inr (.inr h)
    · rw [hP]; simp only [List.mem_append]; tauto
    · rw [hlv, List.mem_append, mem_foldl_erase' H.la.2.1 hform]
    · rw [hP']; simp only [List.mem_append]; tauto
  exact ⟨σ', _, hs, H.next G hs hset (by rw [hP']; exact hDj'.2) fun h0 ↦ absurd h0 hm,
    by rw [ite_eq_left rfl]; exact hcap⟩

end

end ProverX64V3Clmul.Execute.Links
