module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Put
public import ProverX64V3Clmul.Execute.WalkMem.RowsAppend
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read

/-!
# `Rows::push` and the loop's state (x86-64)

An op handler's push of its row (`RowPush.lean`) writes only the `RowSet` in the loop's frame
(`c.rows`, 192 bytes) and the rows' blocks (`rowSetBlocks`): `RowW`.

- `Held.rowW_off`: a byte of `RowW` is none of what `Held` reads besides the `RowSet` and its
  blocks, nor a fixed local.
- `Held.of_rows`: `Held` after a push in place (`RowsPushed`, the rows' blocks the same), the step
  appended to the steps handed the trace.
- `On.of_rows`, `Step.of_rows`: the loop's state and the step, for such a push.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Hints (TableMem)

@[expose] public section

/-- **The bytes a push writes**: the `RowSet` in the frame and the rows' blocks. -/
def RowW (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange c.rows 192 p ∨ InRegions (rowSetBlocks s.rh) p

end

public section

variable [Host] {c : Ctx} {s : LS} {d d' : DataMem}

omit [Host] in
/-- The loop's regions, the frame first, the rows' blocks between the others. -/
theorem LS.regions_rows (c : Ctx) (s : LS) : s.regions c =
    c.frameReg :: ([(c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes), (c.la, 24)] ++
      (((s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4) ++ rowSetBlocks s.rh) ++
        s.hk.block lanesBytes)) := by
  simp only [LS.regions, LS.blocks, Ctx.fixedRegs, List.append_assoc, List.cons_append,
    List.nil_append]

/-- **A byte of a region of the loop's** is none the plan's reads, `TABLE`'s memory, the read-only
data's, or the links' static empty group's. -/
theorem Held.region_not_reads (H : Held c s d) {x : Region} (hx : x ∈ s.regions c) {p : BitVec 64}
    (hp : InRange x.1 x.2 p) :
    ¬ c.K.reads p ∧ ¬ TableMem s.tb p ∧ ¬ (∃ q ∈ roData, InRange q.1 q.2 p) ∧
      ¬ (s.hm.t.mask = 0 ∧ InRange s.hm.ctrl 16 p) := by
  have hnwx := H.disj.1 x hx
  refine ⟨fun hr ↦ H.reads p ⟨x, hx, hp⟩ hr, ?_, ?_, ?_⟩
  · obtain ⟨hT, hTb⟩ := H.offTable x hx
    rintro (hq | ⟨hb, htb, b, hbm, hq⟩)
    · exact not_inRange_of_apart' hnwx H.table.2.1 hT hp hq
    · have hT := H.table.2.2.2.2
      rw [htb] at hT
      exact not_inRange_of_apart' hnwx (hT.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hbm))
        (hTb hb htb b hbm) hp hq
  · rintro ⟨q, hq, hpq⟩
    exact not_inRange_of_apart' hnwx (H.roOk q hq).2.1 (H.ro x hx q hq) hp hpq
  · rintro ⟨hm0, hq⟩
    have hl := H.mem.mem.links.hdr
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := hl.mask
    rw [e, hm0] at hmask
    obtain ⟨hnw, -, -, -, hap⟩ := H.empty.1 s.hm.ctrl hl.ptr hmask
    exact not_inRange_of_apart' hnw hnwx (hap x hx) hq hp

omit [Host] in
/-- The `RowSet` in the frame: region `0`'s bytes `[1496, 1688)`. -/
theorem rows_frame (hnw : NoWrap (c.R - 8#64) frameBytes) {p : BitVec 64}
    (hp : InRange c.rows 192 p) :
    InRange c.frameReg.1 c.frameReg.2 p ∧ (c.R - 8#64).toNat + 1496 ≤ p.toNat ∧
      p.toNat < (c.R - 8#64).toNat + 1688 := by
  have hr : c.rows = c.slot 1488 := rfl
  rw [hr] at hp
  have := slot_range hnw (o := 1488) (n := 192) (by decide) (by decide) hp
  have hF : frameBytes = 2696 := rfl
  have hnw' := hnw
  unfold NoWrap at hnw'
  refine ⟨?_, by omega, by omega⟩
  show InRange (c.R - 8#64) frameBytes p
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
  omega

/-- **A byte a push writes** is in none of the `Mem`'s regions, the result's, the `Run`'s, the
`Vec<Lanes>`'s header, the other blocks, `fp`'s or `next_free`'s slot, the fixed locals, and none
of what `Held` reads in no region. -/
theorem Held.rowW_off (H : Held c s d) {p : BitVec 64} (hp : RowW c s p) :
    ¬ InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p ∧ ¬ InRange c.res SegRun.walkResBytes p ∧
      ¬ InRange c.ra SegRun.runBytes p ∧ ¬ InRange c.la 24 p ∧
      ¬ InRegions (s.hs.block 40 ++ s.hc.block 4 ++ s.hk.block lanesBytes) p ∧
      ¬ InRange (c.slot 92) 4 p ∧ ¬ InRange (c.slot 956) 4 p ∧ ¬ slotBytes c p ∧
      ¬ c.K.reads p ∧ ¬ TableMem s.tb p ∧ ¬ (∃ q ∈ roData, InRange q.1 q.2 p) ∧
      ¬ (s.hm.t.mask = 0 ∧ InRange s.hm.ctrl 16 p) := by
  obtain ⟨hnwR, hpw⟩ := H.disj
  have hRe := LS.regions_rows c s
  rw [hRe] at hnwR hpw
  obtain ⟨hF, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨-, hBp, hX⟩ := List.pairwise_append.mp hpw
  obtain ⟨hAR, -, hARK⟩ := List.pairwise_append.mp hBp
  obtain ⟨-, -, hAxR⟩ := List.pairwise_append.mp hAR
  have hnwF : NoWrap (c.R - 8#64) frameBytes := hnwR _ List.mem_cons_self
  have nw : ∀ {r : Region}, r ∈ [(c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
      (c.la, 24)] ++ (((s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4) ++ rowSetBlocks s.rh) ++
        s.hk.block lanesBytes) → NoWrap r.1 r.2 := fun hr ↦ hnwR _ (List.mem_cons_of_mem _ hr)
  have hRegion : ∀ {r : Region}, r ∈ c.frameReg :: ([(c.res, SegRun.walkResBytes), (c.ma, memBytes),
      (c.ra, SegRun.runBytes), (c.la, 24)] ++ (((s.hm.blocks s.mem ++ s.hs.block 40 ++
        s.hc.block 4) ++ rowSetBlocks s.rh) ++ s.hk.block lanesBytes)) → r ∈ s.regions c :=
    fun hr ↦ hRe ▸ hr
  -- `x` the region `p` is in: the frame (at the `RowSet`) or a row block; `off` what `p` misses.
  obtain ⟨x, hxR, hpx, off⟩ : ∃ x ∈ s.regions c, InRange x.1 x.2 p ∧
      ∀ y, y ∈ [(c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes), (c.la, 24)] ∨
        y ∈ s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4 ∨ y ∈ s.hk.block lanesBytes →
        ¬ InRange y.1 y.2 p := by
    rcases hp with hp | ⟨b, hb, hpb⟩
    · have hpF := (rows_frame (c := c) hnwF hp).1
      refine ⟨c.frameReg, hRegion List.mem_cons_self, hpF, fun y hy ↦ ?_⟩
      have hyM : y ∈ [(c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
          (c.la, 24)] ++ (((s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4) ++
            rowSetBlocks s.rh) ++ s.hk.block lanesBytes) := by
        rcases hy with hy | hy | hy
        · exact List.mem_append_left _ hy
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hy))
        · exact List.mem_append_right _ (List.mem_append_right _ hy)
      exact not_inRange_of_apart' hnwF (nw hyM) (hF y hyM) hpF
    · have hbM : b ∈ [(c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
          (c.la, 24)] ++ (((s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4) ++
            rowSetBlocks s.rh) ++ s.hk.block lanesBytes) :=
        List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hb))
      refine ⟨b, hRegion (List.mem_cons_of_mem _ hbM), hpb, fun y hy ↦ ?_⟩
      rcases hy with hy | hy | hy
      · have hyM : y ∈ [(c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
            (c.la, 24)] ++ (((s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4) ++
              rowSetBlocks s.rh) ++ s.hk.block lanesBytes) := List.mem_append_left _ hy
        exact not_inRange_of_apart' (nw hbM) (nw hyM)
          (Hints.apart_symm (hX y hy b (List.mem_append_left _ (List.mem_append_right _ hb)))) hpb
      · have hyM : y ∈ [(c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
            (c.la, 24)] ++ (((s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4) ++
              rowSetBlocks s.rh) ++ s.hk.block lanesBytes) :=
          List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hy))
        exact not_inRange_of_apart' (nw hbM) (nw hyM) (Hints.apart_symm (hAxR y hy b hb)) hpb
      · have hyM : y ∈ [(c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
            (c.la, 24)] ++ (((s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4) ++
              rowSetBlocks s.rh) ++ s.hk.block lanesBytes) :=
          List.mem_append_right _ (List.mem_append_right _ hy)
        exact not_inRange_of_apart' (nw hbM) (nw hyM) (hARK b (List.mem_append_right _ hb) y hy) hpb
  -- The frame's locals: in the `RowSet`'s bytes they are not; in a block, not in the frame.
  have hframe : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      (o + 8 + n ≤ 1496 ∨ 1688 ≤ o + 8) → ¬ InRange (c.slot o) n p := by
    intro o n hle hn hout hps
    have hsr := slot_range hnwF hle hn hps
    rcases hp with hp | ⟨b, hb, hpb⟩
    · have := rows_frame (c := c) hnwF hp
      omega
    · have hpF : InRange c.frameReg.1 c.frameReg.2 p := by
        have hnw' := hnwF
        unfold NoWrap at hnw'
        show InRange (c.R - 8#64) frameBytes p
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
        have : frameBytes = 2696 := rfl
        omega
      exact H.frame_not_block hpF ⟨b, LS.mem_blocks.2.2.2.1 hb, hpb⟩
  have hR := H.region_not_reads hxR hpx
  refine ⟨?_, off (c.res, SegRun.walkResBytes) (.inl (by simp)), off (c.ra, SegRun.runBytes)
    (.inl (by simp)), off (c.la, 24) (.inl (by simp)), ?_,
    hframe (by decide) (by decide) (by decide), hframe (by decide) (by decide) (by decide), ?_,
    hR.1, hR.2.1, hR.2.2.1, hR.2.2.2⟩
  · rintro ⟨y, hy, hpy⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact off (c.ma, memBytes) (.inl (by simp)) hpy
    · exact off y (.inr (.inl (List.mem_append_left _ (List.mem_append_left _ hy)))) hpy
  · rintro ⟨y, hy, hpy⟩
    simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact off y (.inr (.inl (List.mem_append_left _ (List.mem_append_right _ hy)))) hpy
    · exact off y (.inr (.inl (List.mem_append_right _ hy))) hpy
    · exact off y (.inr (.inr hy)) hpy
  · intro hs
    obtain ⟨r, hr, h1, h2⟩ := local_range (hl := false) hnwF (.inl hs)
    rcases hp with hp | ⟨b, hb, hpb⟩
    · have := rows_frame (c := c) hnwF hp
      have hmiss : ∀ r ∈ localRanges false, r.1 + r.2 ≤ 1496 ∨ 1688 ≤ r.1 := by decide
      have := hmiss r hr
      omega
    · have hpF : InRange c.frameReg.1 c.frameReg.2 p := by
        have hle := localRanges_le false r hr
        have hnw' := hnwF
        unfold NoWrap at hnw'
        show InRange (c.R - 8#64) frameBytes p
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
        omega
      exact H.frame_not_block hpF ⟨b, LS.mem_blocks.2.2.2.1 hb, hpb⟩

omit [Host] in
/-- **The `RowSet` and its blocks are apart**, where the loop's regions are. -/
theorem rowSet_disjoint (hd : Disjoint (s.regions c)) : Disjoint ((c.rows, 192) :: rowSetBlocks s.rh) := by
  have hnwF : NoWrap (c.R - 8#64) frameBytes := hd.1 c.frameReg (List.mem_append_left _
    List.mem_cons_self)
  rw [LS.regions_rows] at hd
  have hsub : (rowSetBlocks s.rh).Sublist ([(c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
      (c.la, 24)] ++ (((s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4) ++ rowSetBlocks s.rh) ++
        s.hk.block lanesBytes)) :=
    ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _)
  obtain ⟨hF, hp⟩ := List.pairwise_cons.mp hd.2
  have hr : (c.rows).toNat = (c.R - 8#64).toNat + 1496 := by
    have h0 := (rows_frame (c := c) hnwF (p := c.rows) (by simp [InRange])).2.1
    have h1 := (rows_frame (c := c) hnwF (p := c.rows + BitVec.ofNat 64 191)
      (ProverX64V3Clmul.Hints.inRange_off0 (by decide))).2
    have h2 := (rows_frame (c := c) hnwF (p := c.rows) (by simp [InRange])).2.2
    have e : (c.rows + BitVec.ofNat 64 191).toNat = c.rows.toNat + 191 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold NoWrap at hnwF
      have hB : frameBytes = 2696 := rfl
      omega
    omega
  have hB : frameBytes = 2696 := rfl
  unfold NoWrap at hnwF
  refine ⟨fun r hr' ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hp.sublist hsub⟩⟩
  · rcases List.mem_cons.mp hr' with rfl | hr'
    · unfold NoWrap; dsimp only; omega
    · exact hd.1 r (List.mem_cons_of_mem _ (hsub.subset hr'))
  · have h := hF b (hsub.subset hb)
    have hR : c.frameReg = (c.R - 8#64, frameBytes) := rfl
    rw [hR] at h
    unfold Apart at h ⊢
    dsimp only at h ⊢
    omega

/-- **`Held` after a push in place**: memory changed only in `RowW` (the `RowSet` and its blocks),
the rows pushed (`RowsPushed`) to the shape `rh'` of the same blocks; the steps handed the trace
one more, `e`. -/
theorem Held.of_rows (H : Held c s d) (hk : Kept d d') {rh' : List RowsHdr} (hform : RowSetForm rh')
    {e : ProverAsm.Model.Trace.Emit}
    (hrp : RowsPushed d d' c.rows s.rh rh' (esCnt s.es) (esBc s.es) e)
    (hbl : rowSetBlocks rh' = rowSetBlocks s.rh)
    (hag : ∀ p, ¬ RowW c s p → (HeldReads c s p ∨ ¬ InRange (c.R - 8#64) frameBytes p) →
      d'.get? p = d.get? p) :
    Held c { s with es := s.es ++ [e], rh := rh' } d' := by
  have hbls : ({ s with es := s.es ++ [e], rh := rh' } : LS).blocks = s.blocks := by
    simp only [LS.blocks, hbl]
  have hregs : ({ s with es := s.es ++ [e], rh := rh' } : LS).regions c = s.regions c := by
    simp only [LS.regions, hbls]
  have agR : ∀ p, HeldReads c s p → (RowW c s p → False) → d'.get? p = d.get? p :=
    fun p hr h ↦ hag p h (.inl hr)
  have hnwF : NoWrap (c.R - 8#64) frameBytes := H.disj.1 c.frameReg (List.mem_append_left _
    List.mem_cons_self)
  have memF : ∀ p, InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p →
      ¬ InRange (c.R - 8#64) frameBytes p := by
    rintro p ⟨x, hx, hpx⟩ hpf
    have hd := H.disj
    rw [LS.regions_rows] at hd
    have hxT : x ∈ [(c.res, SegRun.walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
        (c.la, 24)] ++ (((s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4) ++
          rowSetBlocks s.rh) ++ s.hk.block lanesBytes) := by
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ hx))))
    exact not_inRange_of_apart' hnwF (hd.1 x (List.mem_cons_of_mem _ hxT))
      ((List.pairwise_cons.mp hd.2).1 x hxT) hpf hpx
  have off := fun {p : BitVec 64} (h : RowW c s p) ↦ H.rowW_off h
  -- The rows' new shape, from the push.
  obtain ⟨n, -, hrs', -⟩ := id hrp
  have hlanes : ∀ p, InRange c.la 24 p ∨ InRegions (s.hk.block lanesBytes) p →
      d'.get? p = d.get? p := fun p hp ↦ by
      rcases hp with hp | ⟨y, hy, hpy⟩
      · exact agR p (.inr (.inr (.inr (.inr (.inr (.inl hp)))))) fun hw ↦ (off hw).2.2.2.1 hp
      · exact agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨y, LS.mem_blocks.2.2.2.2 hy, hpy⟩))))))) fun hw ↦
          (off hw).2.2.2.2.1 ⟨y, by simp [hy], hpy⟩
  have hsep := rowSet_disjoint H.disj
  have hheld := c.K.held_rows _ _ _ _ _ _ _ _ _ _ H.held hrp hsep (by rw [hbl]; exact hsep) hlanes
  have hMemR : ∀ p, InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p → d'.get? p = d.get? p :=
    fun p hp ↦ hag p (fun hw ↦ (off hw).1 hp) (.inr (memF p hp))
  have hM : MemFullAt d' c.ma s.hm s.mem := by
    refine MemFullAt.of_agree H.mem (fun hm0 ↦ ?_)
      (ProverX64V3Clmul.Execute.SegWalk.AgreeAt.of_inRange fun p hp ↦
        (hMemR p ⟨_, List.mem_cons_self, hp⟩))
      (fun r hr ↦ ProverX64V3Clmul.Execute.SegWalk.AgreeAt.of_inRange fun p hp ↦
        (hMemR p ⟨r, List.mem_cons_of_mem _ hr, hp⟩))
      (fun hm0 ↦ ProverX64V3Clmul.Execute.SegWalk.AgreeAt.of_inRange fun p hp ↦
        (agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by rw [hm0]; exact hp)))))))))
          fun hw ↦ (off hw).2.2.2.2.2.2.2.2.2.2.2 ⟨hm0, hp⟩))
    have hmask := H.mem.mem.links.hdr.mask
    rw [show c.ma + 696#64 + 8#64 = c.ma + 704#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      hm0] at hmask
    exact (H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask).2.1
  have hreads : ∀ p, c.K.reads p → d'.get? p = d.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))))) fun hw ↦
      (off hw).2.2.2.2.2.2.2.2.1 hp
  have hro : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → d'.get? p = d.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))))))
      fun hw ↦ (off hw).2.2.2.2.2.2.2.2.2.2.1 hp
  have herr : ∀ p, InRegions errConstRegions p → d'.get? p = d.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))))))))
      fun hw ↦ by
        rcases hw with hw | ⟨b, hb, hpb⟩
        · exact H.err_off (List.mem_append_left _ List.mem_cons_self) (rows_frame hnwF hw).1 hp
        · exact H.err_off (List.mem_append_right _ (LS.mem_blocks.2.2.2.1 hb)) hpb hp
  have hother : ∀ p, InRegions (s.hs.block 40 ++ s.hc.block 4 ++ s.hk.block lanesBytes) p →
      d'.get? p = d.get? p := fun p hp ↦ by
    obtain ⟨y, hy, hpy⟩ := hp
    have hyB : y ∈ s.blocks := by
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact LS.mem_blocks.2.1 hy
      · exact LS.mem_blocks.2.2.1 hy
      · exact LS.mem_blocks.2.2.2.2 hy
    exact agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨y, hyB, hpy⟩))))))) fun hw ↦
      (off hw).2.2.2.2.1 ⟨y, hy, hpy⟩
  have htaken : TakenAt c s d' := takenAt_of_agree H.taken fun p hp ↦ by
    rcases hp with ⟨y, hy, hpy⟩ | ⟨y, hy, hpy⟩ | hp
    · exact hother p ⟨y, by simp [hy], hpy⟩
    · exact hother p ⟨y, by simp [hy], hpy⟩
    · exact hreads p hp
  have hemp : EmptyGroupOk s.σ d' c.ma (s.regions c) := fun ctrl h1 h2 ↦ by
    have hc : ctrl = s.hm.ctrl := BitVec.eq_of_toNat_eq (wordAt_unique h1 hM.mem.links.hdr.ptr)
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := hM.mem.links.hdr.mask
    rw [e] at hmask
    have hm0 : s.hm.t.mask = 0 := (wordAt_unique h2 hmask).symm
    have hmask0 := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask0
    obtain ⟨hnw, hbt, hown, hgot, hap⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask0
    subst hc
    have hin : ∀ i < 16, InRange s.hm.ctrl 16 (s.hm.ctrl + BitVec.ofNat 64 i) :=
      fun i hi ↦ Hints.inRange_off0 hi
    exact ⟨hnw, ProverX64V3Clmul.Hints.BytesAt.of_agree hbt fun i hi ↦
      agR _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by
        rw [hm0]; exact hin i (by simpa using hi)))))))))) fun hw ↦
      (off hw).2.2.2.2.2.2.2.2.2.2.2 ⟨hm0, hin i (by simpa using hi)⟩, hown, hgot, hap⟩
  exact { H with
    mem := hM
    fp := wordAt_of_agree0 H.fp (le_refl _) fun p hp ↦ agR p (.inl hp) fun hw ↦
      (off hw).2.2.2.2.2.1 hp
    nextFree := wordAt_of_agree0 H.nextFree (le_refl _) fun p hp ↦
      agR p (.inr (.inl hp)) fun hw ↦ (off hw).2.2.2.2.2.2.1 hp
    taken := htaken
    rows := hrs'
    rowsForm := hform
    lanes := Hints.VecHdrAt.of_agree H.lanes fun p hp ↦
      agR p (.inr (.inr (.inr (.inr (.inr (.inl hp)))))) fun hw ↦ (off hw).2.2.2.1 hp
    held := hheld
    places := runTaken_of_agree H.places fun p hp ↦
      agR p (.inr (.inr (.inr (.inr (.inl hp))))) fun hw ↦ (off hw).2.2.1 hp
    shared := c.K.shared_frame _ _ _ _ _ _ H.shared hreads
    prog := wordAt_of_agree0 H.prog (le_refl _) fun p hp ↦ hMemR p ⟨(c.ma, memBytes),
      List.mem_cons_self, Hints.inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide) hp⟩
    pcAt := fun pc hpc ↦ wordAt_of_agree0 (H.pcAt pc hpc) (le_refl _) fun p hp ↦
      hMemR p ⟨(c.ma, memBytes), List.mem_cons_self,
        Hints.inRange_sub (o := 764) (N := 4) (M := memBytes) (by decide) hp⟩
    table := ProverX64V3Clmul.Hints.DlogTableAt.of_agree H.table fun p hp ↦
      agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))))))
        fun hw ↦ (off hw).2.2.2.2.2.2.2.2.2.1 hp
    live := hbls ▸ fun b hb ↦ ⟨(H.live b hb).1, fun i hi ↦ hk _ ((H.live b hb).2.1 i hi),
      (H.live b hb).2.2⟩
    mapped := fun r hr i hi ↦ hk _ (H.mapped r hr i hi)
    disj := hregs ▸ H.disj
    notOwned := hregs ▸ H.notOwned
    got := hregs ▸ H.got
    offTable := hregs ▸ H.offTable
    consts := hregs ▸ H.consts
    vtable := hregs ▸ H.vtable
    ro := hregs ▸ H.ro
    reads := hregs ▸ H.reads
    readsOk := fun p hp ↦ ⟨(H.readsOk p hp).1, hk _ (H.readsOk p hp).2.1, (H.readsOk p hp).2.2⟩
    jt := fun k hp ↦ jtAt_of_agree (H.jt k hp) hro
    wconsts := walkConsts_of_agree H.wconsts hro
    roOk := fun q hq ↦ ⟨fun i hi ↦ hk _ ((H.roOk q hq).1 i hi), (H.roOk q hq).2⟩
    pos := hbls ▸ H.pos
    empty := ⟨hregs ▸ hemp, H.empty.2⟩
    stack := hbls ▸ H.stack
    errConsts := ⟨errBytesAt_of_agree H.errConsts.1 herr, hregs ▸ H.errConsts.2⟩ }

/-- **The loop's state after a push in place**: memory changed only in frame bytes off what `Held`
reads and the fixed locals, and in `RowW`, the rows pushed (`RowsPushed`) to the shape `rh'` of the
same blocks; RSP back at `R`. -/
theorem On.of_rows {L : Nat} {m m' : MachineData} (h : On c s L m) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → (InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p) ∨
      RowW c s p)
    {rh' : List RowsHdr} {e : ProverAsm.Model.Trace.Emit}
    (hrp : RowsPushed m.dmem m'.dmem c.rows s.rh rh' (esCnt s.es) (esBc s.es) e)
    (hbl : rowSetBlocks rh' = rowSetBlocks s.rh) (hform : RowSetForm rh') :
    On c { s with es := s.es ++ [e], rh := rh' } L m' := by
  have H := h.held
  have hr : rspOf m' = rspOf m := hrsp.trans h.rsp.symm
  have hfrR : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
  have hreg : ∀ p, W p → InRegions (s.regions c) p := fun p hw ↦ by
    rcases hW p hw with ⟨hf, -⟩ | hp
    · exact ⟨_, hfrR, hf⟩
    · rcases hp with hp | ⟨b, hb, hpb⟩
      · exact ⟨_, hfrR, (rows_frame (c := c) h.frame_noWrap hp).1⟩
      · exact ⟨b, List.mem_append_right _ (LS.mem_blocks.2.2.2.1 hb), hpb⟩
  have hf := h.frame_of_same hk fun p hp ↦ hs p fun hw ↦ hp (hreg p hw)
  have hfr : ∀ (a : BitVec 64) (n : Nat), (∀ r ∈ s.regions c, Apart a n r.1 r.2) → NoWrap a n →
      ∀ p, InRange a n p → m'.dmem.get? p = m.dmem.get? p := fun a n hap hnw p hp ↦
    hs p fun hw ↦ by
      obtain ⟨r, hr', hpr⟩ := hreg p hw
      exact not_inRange_of_apart' hnw (H.disj.1 r hr') (hap r hr') hp hpr
  -- The blocks are off the callees' stack.
  have hG : ∀ p, InRegions s.blocks p → ¬ scratchRet m (c.S + 8) p := by
    rintro p ⟨b, hbm, hpb⟩ hsc
    have hT := h.rt.1
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff hT.1 hT.2.1, h.rsp] at hsc
    have hbR : b ∈ s.regions c := List.mem_append_right _ hbm
    have hnwb := H.disj.1 b hbR
    have hap1 := H.stack.1 b (List.mem_append_left _ hbm)
    have hap2 := H.disj.2
    have hapF : Apart b.1 b.2 c.frameReg.1 c.frameReg.2 := by
      have := (List.pairwise_cons.mp (show List.Pairwise _ (c.frameReg :: (c.fixedRegs.tail ++
        s.blocks)) from hap2)).1 b (List.mem_append_right _ hbm)
      exact Hints.apart_symm this
    have hnwF : NoWrap (c.R - 8#64) frameBytes := H.disj.1 c.frameReg hfrR
    unfold NoWrap at hnwb hnwF
    unfold Apart at hap1 hapF
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwb] at hpb
    have hS : c.S + 8 ≤ c.R.toNat := by rw [← h.rsp]; exact hT.1
    have e1 : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS
    have e2 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    simp only [Ctx.frameReg] at hapF hnwF
    rw [e1] at hap1
    rw [e2] at hapF hnwF
    have : frameBytes = walkFrame + 8 := rfl
    have : walkFrame = 2688 := rfl
    omega
  obtain ⟨hc, hv, hvo, hco⟩ := h.consts
  refine ⟨hrsp, h.align, hdf, ProverX64V3Clmul.KeccakGkr.RtPre.of_frame h.rt hf hr (le_refl _) hG,
    ⟨?_, ?_, ?_, hco⟩, ?_, ?_, ?_⟩
  · exact Hints.HintsConsts.of_agree hc (fun p hp ↦ by
      rcases hp with ⟨l, hl, hp⟩ | hp | hp
      · exact hfr _ _ (fun r hr ↦ (H.consts r hr).1 l hl) (hc.1 l hl).2.2.1 p hp
      · exact hfr _ _ (fun r hr ↦ (H.consts r hr).2.1) hc.2.2.1 p hp
      · exact hfr _ _ (fun r hr ↦ (H.consts r hr).2.2) hc.2.1.2.1.2.1 p hp)
      h.rt.1.1 (by rw [hr]; exact h.rt.1.1) (by rw [hr]) (by rw [hr])
  · exact ⟨hv.1.of_agree fun i hi ↦ hfr _ _ (fun r hr ↦ H.vtable r hr) hv.2 _
      (Hints.inRange_off0 hi), hv.2⟩
  · unfold Hints.VtableOffStack Hints.ConstArea; rw [hr]; exact hvo
  · unfold Hints.TableOffStack Hints.TableBlocksOffStack; rw [hr]; exact h.tableOff
  · refine H.of_rows hk hform hrp hbl fun p hp hr ↦ hs p fun hw ↦ ?_
    rcases hW p hw with ⟨hf, hn, -⟩ | hw'
    · rcases hr with hr | hr
      · exact hn hr
      · exact hr hf
    · exact hp hw'
  · exact h.slots.of_agree fun p hp ↦ hs p fun hw ↦ by
      rcases hW p hw with ⟨-, -, hn⟩ | hw'
      · exact hn hp
      · exact (H.rowW_off hw').2.2.2.2.2.2.2.1 hp


/-- **Writes in the loop's regions are a step** to a state of the same runtime, `TABLE` and blocks:
memory changed only in the loop's regions. -/
theorem Step.of_same {L : Nat} {m m' : MachineData} (h : On c s L m) (hk : Kept m.dmem m'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions (s.regions c) p) {s' : LS} (hσ : s'.σ = s.σ) (htb : s'.tb = s.tb)
    (hbl : s'.blocks = s.blocks) (hg : s'.hs = s.hs ∧ s'.ent = s.ent ∧ s'.hc = s.hc ∧ s'.pcs = s.pcs)
    (hhm : s'.hm = s.hm) :
    Step c s s' [] m m' := by
  have hr := Step.refl h
  have ht : Hints.tableNew s.tb s'.tb = [] := by rw [htb]; cases s.tb <;> rfl
  refine ⟨?_, ?_, fun b hb' ↦ .inl ?_, htb ▸ hr.table, hg, fun h0 ↦ by rw [hhm] at h0 ⊢; exact ⟨h0, rfl⟩,
    fun _ hb ↦ absurd hb List.not_mem_nil⟩
  · rw [hσ]
    exact (h.frame_of_same hk fun p hp ↦ hs p fun hw ↦ hp (hW p hw)).mono
      (fun p hp ↦ .inl hp) fun p hp ↦ hp
  · have hl := hr.live
    rw [show Hints.tableNew s.tb s.tb = [] by cases s.tb <;> rfl, List.append_nil] at hl
    rw [hbl, hσ, ht, List.append_nil]; exact hl
  · rw [hbl, ht] at hb'; simpa only [List.append_nil] using hb'

/-- **A push in place is a step**: memory changed only in the loop's regions, the rows' blocks the
same. -/
theorem Step.of_rows {L : Nat} {m m' : MachineData} (h : On c s L m) (hk : Kept m.dmem m'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions (s.regions c) p) {rh' : List RowsHdr}
    {es' : List ProverAsm.Model.Trace.Emit} (hbl : rowSetBlocks rh' = rowSetBlocks s.rh) :
    Step c s { s with es := es', rh := rh' } [] m m' :=
  Step.of_same h hk hs hW rfl rfl (by simp only [LS.blocks, hbl]) ⟨rfl, rfl, rfl, rfl⟩
    rfl

end

end ProverX64V3Clmul.Execute.WalkMem
