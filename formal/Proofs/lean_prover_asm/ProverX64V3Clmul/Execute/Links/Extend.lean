module

public import ProverX64V3Clmul.Execute.Links.Push

/-!
# The links held (x86-64): a key's `Vec` extended by a slice

`segments::run`'s merge extends an entry's `Vec<u32>` by another (`Vec::extend`): the room made by
`do_reserve_and_handle`, the elements copied by `memcpy`, the length set.

- `reservePre`, `LH.reserved`: `do_reserve_and_handle` on bucket `i`'s `Vec`, a step to the same table;
- `LH.extended`: the elements and the length written, a step to the table with the elements appended.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Statement.RawVec (ReservePreFor ReservePostFor)

open ProverX64V3Clmul.Execute.SegRun (linkBucket)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange vec_agree wAgree0 not_both_off)

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

open ProverX64V3Clmul.Hints (inRange_off0)

public section

variable [Host] {c : LCtx} {ctrl : BitVec 64} {g : LinkG} {σ : RtState}
  {mp : UInt32 → Option (List Nat)} {lvh : Nat → VecHdr} {i : Nat} {m m' : MachineData}

/-- **`do_reserve_and_handle`'s precondition** on bucket `i`'s `Vec`. -/
theorem reservePre (H : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) (hrsp : rspOf m = c.F)
    (hdf : m.df = false) (hi : i ≤ g.mask) (hf : g.Full i)
    (hrdi : reg m .rdi = linkBucket ctrl i + 8#64) (hrsi : (reg m .rsi).toNat = (g.val i).length)
    (hrcx : (reg m .rcx).toNat = 4) (hr8 : (reg m .r8).toNat = 4) :
    ReservePreFor 4 4 true c.rt c.S σ (lvh i) m := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := growPre H G hrsp hdf hi hf hrdi
  exact ⟨h1, h2, h3, by rw [hrsi]; exact (H.tab.hdr i hi hf).2.2.2, h5, fun _ ↦ ⟨hrcx, hr8⟩, h6, h7, h8⟩

/-- **`do_reserve_and_handle` on the links held**: bucket `i`'s `Vec` with room for `rdx` more elements. -/
theorem LH.reserved (H : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) (hrsp : rspOf m = c.F)
    (hi : i ≤ g.mask) (hf : g.Full i) (hrdi : reg m .rdi = linkBucket ctrl i + 8#64)
    (hrsi : (reg m .rsi).toNat = (g.val i).length) (hp : ReservePostFor 4 4 c.rt c.S σ (lvh i) m m') :
    ∃ σ' lvh', LStep c σ (lb ctrl g lvh) σ' (lb ctrl g lvh') m m' ∧
      LH c σ' m'.dmem ctrl g mp lvh' ∧
      (g.val i).length + (reg m .rdx).toNat ≤ (lvh' i).cap.toNat := by
  obtain ⟨σ', lvh', h1, h2, h3⟩ := H.regrown G hrsp hi hf hrdi hrsi.symm.le
    (fun n hn ↦ by omega) hp
  exact ⟨σ', lvh', h1, h2, by omega⟩

/-- **The room past bucket `i`'s last element written**: the links held stay so. -/
theorem LH.spare (H : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) (hi : i ≤ g.mask) (hf : g.Full i) {k : Nat}
    (hk : 0 < k) (hroom : (g.val i).length + k ≤ (lvh i).cap.toNat) (hk1 : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem fun p ↦ InRange c.stk.1 (c.S + 8) p ∨
      InRange ((lvh i).ptr + BitVec.ofNat 64 (4 * (g.val i).length)) (4 * k) p) :
    LStep c σ (lb ctrl g lvh) σ (lb ctrl g lvh) m m' ∧ LH c σ m'.dmem ctrl g mp lvh := by
  have hm0 := H.mask_ne hi hf
  have hT := LH.mem_tblk (ctrl := ctrl) (lvh := lvh) hm0
  have hTn := (H.blk hT).2.1
  have hcne : (lvh i).cap ≠ 0 := fun h ↦ by
    rw [h] at hroom
    have : (0 : BitVec 64).toNat = 0 := rfl
    omega
  have hvb : ((lvh i).ptr, 4 * (lvh i).cap.toNat) ∈ (lvh i).block 4 := by
    simp only [VecHdr.block, hcne, ↓reduceIte, List.mem_singleton]
  have hvB : ((lvh i).ptr, 4 * (lvh i).cap.toNat) ∈ gBlocks g lvh := mem_gBlocks.2 ⟨i, hi, hf, hvb⟩
  have hvl : ((lvh i).ptr, 4 * (lvh i).cap.toNat) ∈ lb ctrl g lvh := List.mem_append_right _ hvB
  obtain ⟨-, hvn, -, -⟩ := H.blk hvl
  dsimp only at hvn
  have hpw := H.disj
  rw [lb, List.pairwise_append, tableBlock_eq hm0] at hpw
  have hEV : ∀ p, InRange ((lvh i).ptr + BitVec.ofNat 64 (4 * (g.val i).length)) (4 * k) p →
      InRange (lvh i).ptr (4 * (lvh i).cap.toNat) p := fun p hp ↦ inRange_part hvn (by omega) hp
  have hstep : LStep c σ (lb ctrl g lvh) σ (lb ctrl g lvh) m m' := H.writes G hk1
    (fun p hp ↦ hw p fun h ↦ hp (h.imp .inl fun h ↦ ⟨_, hvl, hEV p h⟩)) fun _ ↦ .rfl
  -- a byte of the links' blocks, off the room
  have hbl : ∀ b ∈ lb ctrl g lvh, ∀ p, InRange b.1 b.2 p →
      ¬ InRange ((lvh i).ptr + BitVec.ofNat 64 (4 * (g.val i).length)) (4 * k) p →
      m'.dmem.get? p = m.dmem.get? p := fun b hb p hp hn ↦
    hw p fun h ↦ h.elim (fun h ↦ (H.off _ (G.wr (.inl h))).2.2 ⟨_, hb, hp⟩) hn
  have hTb : ∀ p, InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p → m'.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hbl _ hT p hp fun h ↦ not_inRange_of_apart' hTn hvn
      (hpw.2.2 _ (List.mem_singleton_self _) _ hvB) hp (hEV p h)
  refine ⟨hstep, H.next G hstep (H.tab.agree (AgreeAt.of_inRange fun p hp ↦ hw p fun h ↦ ?_)
    (AgreeAt.of_inRange fun p hp ↦ hTb p ?_) fun j hj hfj ↦ ⟨AgreeAt.of_inRange fun p hp ↦ hTb p ?_, ?_⟩)
    H.disj H.emp⟩
  · exact h.elim (fun h ↦ LH.hdr_off G hp h) fun h ↦ (H.off p (G.wr (.inr hp))).2.2 ⟨_, hvl, hEV p h⟩
  · rw [ctrl_base ctrl g.mask] at hp
    exact inRange_part hTn (by simp only [tblk, HashTable.ctrlLen]; omega) hp
  · rw [bucket_base ctrl hj] at hp
    exact inRange_part hTn (by simp only [tblk]; omega) hp
  · by_cases hne : j = i
    · subst hne
      refine AgreeAt.of_inRange fun p hp ↦ hbl _ hvl p (inRange_mono hp (by omega)) fun h ↦ ?_
      exact not_both_off (o := 0) (k := 4 * (g.val j).length) hvn (by omega) (by omega) (.inl (by omega))
        (by simpa using hp) h
    · refine vec_agree (fun b hb ↦ AgreeAt.of_inRange fun p hp ↦ ?_) (H.tab.hdr j hj hfj).2.2.2
      have hbB : b ∈ gBlocks g lvh := mem_gBlocks.2 ⟨j, hj, hfj, hb⟩
      have hbl0 : b ∈ lb ctrl g lvh := List.mem_append_right _ hbB
      exact hbl b hbl0 p hp fun h ↦ not_inRange_of_apart' hvn (H.blk hbl0).2.1
        (gBlocks_apart hpw.2.1 hi hf hj hfj (Ne.symm hne) _ hvb b hb) (hEV p h) hp

/-- **Elements appended to bucket `i`'s `Vec`**, which has the room: memory changed in the length, in the
elements past the last one and on the callees' stack. -/
theorem LH.extended (H : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) (hi : i ≤ g.mask) (hf : g.Full i)
    {l : List Nat} (hl : 0 < l.length) (hroom : (g.val i).length + l.length ≤ (lvh i).cap.toNat)
    (hk1 : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem fun p ↦ InRange c.stk.1 (c.S + 8) p ∨
      InRange (linkBucket ctrl i + BitVec.ofNat 64 24) 8 p ∨
      InRange ((lvh i).ptr + BitVec.ofNat 64 (4 * (g.val i).length)) (4 * l.length) p)
    (hlenw : WordAt m'.dmem (linkBucket ctrl i + BitVec.ofNat 64 24) 8 ((g.val i).length + l.length))
    (hel : ElemsAt m'.dmem ((lvh i).ptr + BitVec.ofNat 64 (4 * (g.val i).length)) l) :
    LStep c σ (lb ctrl g lvh) σ (lb ctrl g lvh) m m' ∧
      LH c σ m'.dmem ctrl (setVal g i (g.val i ++ l))
        (fun k ↦ if k = g.key i then some (g.val i ++ l) else mp k) lvh := by
  have hm0 := H.mask_ne hi hf
  have hT := LH.mem_tblk (ctrl := ctrl) (lvh := lvh) hm0
  have hTn := (H.blk hT).2.1
  set len := (g.val i).length with hlen
  have hcne : (lvh i).cap ≠ 0 := fun h ↦ by
    rw [h] at hroom
    have : (0 : BitVec 64).toNat = 0 := rfl
    omega
  have hvb : ((lvh i).ptr, 4 * (lvh i).cap.toNat) ∈ (lvh i).block 4 := by
    simp only [VecHdr.block, hcne, ↓reduceIte, List.mem_singleton]
  have hvB : ((lvh i).ptr, 4 * (lvh i).cap.toNat) ∈ gBlocks g lvh := mem_gBlocks.2 ⟨i, hi, hf, hvb⟩
  have hvl : ((lvh i).ptr, 4 * (lvh i).cap.toNat) ∈ lb ctrl g lvh := List.mem_append_right _ hvB
  obtain ⟨-, hvn, -, -⟩ := H.blk hvl
  dsimp only at hvn
  have hpw := H.disj
  rw [lb, List.pairwise_append, tableBlock_eq hm0] at hpw
  have hbI := bucket_base ctrl hi
  set ea := (lvh i).ptr + BitVec.ofNat 64 (4 * len) with hea
  obtain ⟨w8, w16, -⟩ := bucket_words H hi hf
  -- A byte of the links' blocks or of the header is none of the callees' stack.
  have hstk : ∀ {p b}, b ∈ lb ctrl g lvh → InRange b.1 b.2 p → ¬ InRange c.stk.1 (c.S + 8) p :=
    fun hb hp h ↦ (H.off _ (G.wr (.inl h))).2.2 ⟨_, hb, hp⟩
  have hg1 : ∀ p, ¬ InRange c.stk.1 (c.S + 8) p →
      ¬ InRange (linkBucket ctrl i + BitVec.ofNat 64 24) 8 p → ¬ InRange ea (4 * l.length) p →
      m'.dmem.get? p = m.dmem.get? p := fun p h1 h2 h3 ↦ hw p fun h ↦ h.elim h1 fun h ↦ h.elim h2 h3
  have hEV : ∀ p, InRange ea (4 * l.length) p → InRange (lvh i).ptr (4 * (lvh i).cap.toNat) p :=
    fun p hp ↦ inRange_part hvn (by omega) hp
  have e24 : linkBucket ctrl i + BitVec.ofNat 64 24 = (tblk ctrl g.mask).1 +
      BitVec.ofNat 64 (32 * (g.mask + 1) - 32 * (i + 1) + 24) := by
    rw [hbI, BitVec.ofNat_add, BitVec.add_assoc]
  have h24T : ∀ p, InRange (linkBucket ctrl i + BitVec.ofNat 64 24) 8 p →
      InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p := fun p hp ↦
    inRange_part hTn (by simp only [tblk]; omega) (e24 ▸ hp)
  have hVT : ∀ {p}, InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p →
      ¬ InRange (lvh i).ptr (4 * (lvh i).cap.toNat) p := fun hp ↦
    not_inRange_of_apart' hTn hvn (hpw.2.2 _ (List.mem_singleton_self _) _ hvB) hp
  have hstep : LStep c σ (lb ctrl g lvh) σ (lb ctrl g lvh) m m' := H.writes G hk1
    (fun p hp ↦ hg1 p (fun h ↦ hp (.inl (.inl h))) (fun h ↦ hp (.inr ⟨_, hT, h24T p h⟩))
      fun h ↦ hp (.inr ⟨_, hvl, hEV p h⟩)) fun _ ↦ .rfl
  have hd : ∀ {o n p}, o + n ≤ 32 * (g.mask + 1) + g.mask + 1 + 16 →
      (o + n ≤ 32 * (g.mask + 1) - 32 * (i + 1) + 24 ∨
        32 * (g.mask + 1) - 32 * (i + 1) + 32 ≤ o) →
      InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o) n p →
      m'.dmem.get? p = m.dmem.get? p := fun h1 h2 h3 ↦ by
    have hin := inRange_part hTn (by simp only [tblk]; omega) h3
    exact hg1 _ (hstk hT hin) (fun h4 ↦ not_both_off hTn (by simp only [tblk]; omega)
      (by simp only [tblk]; omega) (by omega) h3 (e24 ▸ h4)) fun h4 ↦ hVT hin (hEV _ h4)
  have hhdr : ∀ p, InRange c.hdr 32 p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    hg1 p (fun h ↦ LH.hdr_off G hp h) (fun h ↦ (H.off p (G.wr (.inr hp))).2.2 ⟨_, hT, h24T p h⟩)
      fun h ↦ (H.off p (G.wr (.inr hp))).2.2 ⟨_, hvl, hEV p h⟩
  have hbd : ∀ o n, o + n ≤ 24 → AgreeAt m.dmem m'.dmem
      (linkBucket ctrl i + BitVec.ofNat 64 o) n := fun o n ho ↦ AgreeAt.of_inRange fun p hp ↦ by
    rw [hbI, BitVec.add_assoc, ← BitVec.ofNat_add] at hp
    exact hd (by omega) (.inl (by omega)) hp
  have b0 : AgreeAt m.dmem m'.dmem (linkBucket ctrl i) 4 := by
    have := hbd 0 4 (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have htab : LTab m'.dmem c.hdr ctrl (setVal g i (g.val i ++ l))
      (fun k ↦ if k = g.key i then some (g.val i ++ l) else mp k)
      fun j ↦ if j = i then lvh i else lvh j := by
    refine H.tab.setVec hi hf (AgreeAt.of_inRange hhdr) (AgreeAt.of_inRange fun p hp ↦ ?_)
      b0 (fun j hj ↦ hk1 _ ((H.off_bucket G hm0 hi).1 j hj)) ⟨wAgree0 w8 (hbd 8 8 (by decide)) le_rfl,
        ?_, ?_, ?_⟩ (fun j hj ↦ ?_) fun j hj hfj hne ↦ ⟨AgreeAt.of_inRange fun p hp ↦ ?_,
        vec_agree (fun b hb ↦ AgreeAt.of_inRange fun p hp ↦ ?_) (H.tab.hdr j hj hfj).2.2.2⟩
    · rw [ctrl_base ctrl g.mask] at hp
      unfold HashTable.ctrlLen at hp
      exact hd (by omega) (.inr (by omega)) hp
    · rw [show linkBucket ctrl i + 8#64 + 8#64 = linkBucket ctrl i + BitVec.ofNat 64 16 from by
        rw [BitVec.add_assoc]; rfl]
      exact wAgree0 w16 (hbd 16 8 (by decide)) le_rfl
    · rw [show linkBucket ctrl i + 8#64 + 16#64 = linkBucket ctrl i + BitVec.ofNat 64 24 from by
        rw [BitVec.add_assoc]; rfl, List.length_append]
      exact hlenw
    · rw [List.length_append]; exact hroom
    · rw [List.length_append] at hj
      by_cases hjl : j < len
      · rw [List.getElem_append_left hjl]
        refine (H.tab.elems i hi hf j hjl).of_agree fun t ht ↦ ?_
        have hq : InRange ((lvh i).ptr + BitVec.ofNat 64 (4 * j)) 4
            ((lvh i).ptr + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 t) := inRange_off0 ht
        have hqV := inRange_part hvn (by omega) hq
        exact hg1 _ (hstk hvl hqV) (fun h ↦ hVT (h24T _ h) hqV)
          fun h ↦ not_both_off hvn (by omega) (by omega) (.inl (by omega)) hq h
      · have hj2 : j - len < l.length := by omega
        rw [List.getElem_append_right (by omega)]
        have := hel (j - len) hj2
        rw [hea, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 4 * len + 4 * (j - len) = 4 * j by omega] at this
        exact this
    · rw [bucket_base ctrl hj] at hp
      exact hd (by omega) (by omega) hp
    · have hbB : b ∈ gBlocks g lvh := mem_gBlocks.2 ⟨j, hj, hfj, hb⟩
      have hbl0 : b ∈ lb ctrl g lvh := List.mem_append_right _ hbB
      exact hg1 p (hstk hbl0 hp) (fun h ↦ not_inRange_of_apart' hTn (H.blk hbl0).2.1
          (hpw.2.2 _ (List.mem_singleton_self _) b hbB) (h24T p h) hp)
        fun h ↦ not_inRange_of_apart' hvn (H.blk hbl0).2.1
          (gBlocks_apart hpw.2.1 hi hf hj hfj (Ne.symm hne) _ hvb b hb) (hEV p h) hp
  have hlv : (fun j ↦ if j = i then lvh i else lvh j) = lvh := by
    funext j; split
    · rename_i h; rw [h]
    · rfl
  rw [hlv] at htab
  exact ⟨hstep, H.next (ctrl' := ctrl) (g' := setVal g i (g.val i ++ l)) (lvh' := lvh) G hstep htab
    H.disj H.emp⟩

end

end ProverX64V3Clmul.Execute.Links
