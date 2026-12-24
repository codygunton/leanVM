module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Model
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Bump
public import ProverX64V3Clmul.Execute.WalkMem.RowHeld

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the tail's common facts

- The model: `Mem.ensure` before a bump changes nothing (`bump_ensure`); the counts' bounds through
  the bumps.
- `pageLt_eval`: the bump's page check, of the cell in any register.
- `On.bumpLeaf`: a bump's leaf (`BumpLeaf`), at a machine with the leaf's memory and RSP `R` (the
  leaf's own, or, at a call leaf, the call's return slot written above), holds the loop with the
  `Mem` bumped; a step; the locals and the frame above `R` kept. `On.bumpLeafW`: the same with
  frame spills `lim0` besides, the frame kept off them.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 ProverX64V3Clmul.Execute.WalkMem.E3.Set
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes)
open ProverAsm.Model.Execute (Mem maxCells)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The model -/

section
variable {T : Type} (m : Mem T) (a : Nat)

theorem ensure_ensure : (m.ensure a).ensure a = m.ensure a := by
  unfold Mem.ensure
  by_cases h : m.used ≤ a
  · simp only [h, ↓reduceIte, Mem.grow, Mem.reserve]
    split <;> first | rfl | omega
  · simp only [h, ↓reduceIte]

/-- **A bump covers its cell first**: after `ensure`, the same. -/
theorem bump_ensure : (m.ensure a).bump a = m.bump a := by
  unfold Mem.bump; rw [ensure_ensure]

theorem ensure_cells : (m.ensure a).cells = m.cells := by
  unfold Mem.ensure; split <;> rfl

theorem ensure_counts : (m.ensure a).counts = m.counts := by
  unfold Mem.ensure; split <;> rfl

theorem lt_ensure_used : a < (m.ensure a).used := by
  unfold Mem.ensure
  split
  · simp [Mem.grow, Mem.reserve]
  · omega

theorem bump_counts : (m.bump a).2.counts = max m.counts ((m.cells a).count + 1) := by
  unfold Mem.bump; simp [ensure_counts]

theorem bump_cells (i : Nat) : (m.bump a).2.cells i =
    if i = a then { m.cells a with count := (m.cells a).count + 1 } else m.cells i := by
  unfold Mem.bump; simp [Mem.setCell]

/-- The counts stay at most the largest through a bump. -/
theorem countsLe_bump (h : m.CountsLe) :
    (m.bump a).2.CountsLe := fun k ↦ by
  rw [bump_cells, bump_counts]
  split
  · subst_vars; simp only; omega
  · have := h k; omega

end

/-! ## The page check -/

section
variable [Kraken.Labels] {env : Env}

/-- **The page check** `a >> 16 < pages` (`pageLt`), `a` in register `r`. -/
theorem pageLt_eval {r : Reg64} {a n : Nat} (hr : env.regs r = BitVec.ofNat 64 a) (ha : a < 2 ^ 32)
    (hn : env.load 2 16 8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) :
    (pageLt r).eval env = decide (a / pageCells < n) := by
  show CmpOp.apply .ult .W64 (Sym.eval env (.bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit 16)))
    (env.load 2 16 8) = _
  rw [pageS_eval hr ha, hn]
  have hp : a / pageCells < 2 ^ 64 := by unfold pageCells; omega
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
    E1.toNat_ofNat_lt hp, E1.toNat_ofNat_lt hn64]

end

/-! ## A bump's leaf -/

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **The cell `a` in register `r`, at a bump's cut** (`sCell r`): the environment with the cell's
regions matches the machine. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.cell_match (h : On c s L m) {a : Nat} (hlt : a < s.mem.used) (ha32 : a < 2 ^ 32)
    {r : Reg64} (hr : reg m r = BitVec.ofNat 64 a) (ret : BitVec 64) :
    (c.env m (cellEx s.hm a) [5] ret).WFRo ∧ Match (c.env m (cellEx s.hm a) [5] ret) (sCell r) m := by
  have H := h.held
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  have hpgi : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  have hb5 := cellEx_base5 (c := c) (s := s) m a [5] ret
  have hb6 := cellEx_base6 (c := c) (s := s) m a [5] ret
  have hr' : (c.env m (cellEx s.hm a) [5] ret).regs r = BitVec.ofNat 64 a := hr
  have hptr : (c.env m (cellEx s.hm a) [5] ret).load 2 8 8 = s.hm.pt.ptr :=
    (mem_load (o := 8) H.mem.mem.pages.hdr.2).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgp : (c.env m (cellEx s.hm a) [5] ret).load 5 0 8 = s.hm.pg (a / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have htr : (Sym.un .trunc .W32 (.reg r)).eval (c.env m (cellEx s.hm a) [5] ret) =
      BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 ((c.env m (cellEx s.hm a) [5] ret).regs r)).toNat = _
    rw [hr']
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  refine ⟨E3.On.cell_wf h hpg ret, h.handler_match (by simp) (by simp) (by simp) (by simp) (fun p hp ↦ ?_)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · show (entryOf (.un .trunc .W32 (.reg r))).eval _ = _ + _
    rw [hb5, hz]
    refine entry_eval hptr ?_
    apply BitVec.eq_of_toNat_eq
    simp [Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask, hr',
      Nat.shiftRight_eq_div_pow, pageCells]
    omega
  · show (cellOf 5 (.reg r)).eval _ = _ + _
    rw [hb6, hz]
    exact cell_eval hpgp (low16_eval hr') (Nat.mod_lt _ (by decide))

/-- **A covered cell's count**, as the cell's environment loads it (region `6`'s `24`). -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.cell_count (h : On c s L m) {a : Nat}
    (hlt : a < s.mem.used) (ret : BitVec 64) :
    (c.env m (cellEx s.hm a) [5] ret).load 6 24 4 = BitVec.ofNat 64 (s.mem.cells a).count := by
  have H := h.held
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  apply E1.load_of_wordAt
  rw [cellEx_base6 (c := c) (s := s) m a [5] ret]
  exact (H.mem.mem.pages.cell a hpg).count

/-- **A bump's leaf with spills**: from the loop's state `s` at `m`, the cell `a` covered, its count
below `2^32 - 1`, a leaf `S` of the cell's environment writing the bump's words (`BumpLeaf`'s) and
besides only frame ranges `lim0` (spills, `frameFree`), at a machine `m'` with the leaf's memory,
direction flag and RSP `R`: the loop at `s` with the `Mem` bumped, a step from `m`, the locals and
the frame above `R` off `lim0` kept. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.bumpLeafW (h : On c s L m) {a : Nat}
    (hlt : a < s.mem.used) (hcnt : (s.mem.cells a).count + 1 < 2 ^ 32) {ret : BitVec 64}
    {S : SState} {st : MachineData} (hm1 : Match (c.env m (cellEx s.hm a) [5] ret) S st)
    {lim0 : List (Nat × Nat × Nat)} (hw : writesWithin S (bumpLim ++ lim0) = true)
    (h6 : ∀ i < 4, findWrite 6 (24 + i) S.mem = some (E3.Set.cntS, i))
    (h2 : ∀ i < 4, findWrite 2 (760 + i) S.mem = some (E3.Set.maxS, i))
    (hl0 : ∀ q ∈ lim0, q.1 = 0 ∧ q.2.2 ≤ frameBytes) (hff : frameFree false [5] lim0 = true)
    {m' : MachineData} (hd : m'.dmem = st.dmem) (hdf : m'.df = st.df) (hrsp : rspOf m' = c.R) :
    On c { s with mem := (s.mem.bump a).2 } L m' ∧ Step c s { s with mem := (s.mem.bump a).2 } [] m m' ∧
      KeepsLocals c false m m' ∧ ∀ p, InRange c.R walkFrame p →
        ¬ LeafW c m (cellEx s.hm a) [5] ret lim0 p → m'.dmem.get? p = m.dmem.get? p := by
  have H := h.held
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  have hpgi : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  have hwf := E3.On.cell_wf h hpg ret
  have hb6 := cellEx_base6 (c := c) (s := s) m a [5] ret
  have hcell := H.mem.mem.pages.cell a hpg
  have hcnt4 : (c.env m (cellEx s.hm a) [5] ret).load 6 24 4 = BitVec.ofNat 64 (s.mem.cells a).count := by
    apply E1.load_of_wordAt; rw [hb6]; exact hcell.count
  have hcs32 : s.mem.counts < 2 ^ 32 := E1.wordAt_lt H.mem.mem.counts
  have hmax4 : (c.env m (cellEx s.hm a) [5] ret).load 2 760 4 = BitVec.ofNat 64 s.mem.counts :=
    mem_load (o := 760) H.mem.mem.counts
  have hnw := h.frame_noWrap
  have hnwPg := (H.live _ (page_block hpg)).2.2
  have hnwM : NoWrap c.ma memBytes := h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  have hb6r : (c.env m (cellEx s.hm a) [5] ret).regions[6]? = some (cellAddr s.hm.pg a, 32) := rfl
  have hb2r : (c.env m (cellEx s.hm a) [5] ret).regions[2]? = some (c.ma, memBytes) := rfl
  have hb0r : (c.env m (cellEx s.hm a) [5] ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hs : SameOutside m.dmem m'.dmem (LeafW c m (cellEx s.hm a) [5] ret (bumpLim ++ lim0)) := by
    rw [hd]; exact hm1.sameOutside_within hwf hw
  -- The two words written.
  have hwc : WordAt m'.dmem (cellAddr s.hm.pg a + 24#64) 4 ((s.mem.cells a).count + 1) := by
    rw [hd]
    have := wordAt_of_write hm1 hb6r (o := 24) (n := 4) (by decide) h6 (by
      rw [cntS_eval hcnt4 hcnt, E1.toNat_ofNat_lt (by omega)]; omega)
    rwa [cntS_eval hcnt4 hcnt, E1.toNat_ofNat_lt (by omega)] at this
  have hwm : WordAt m'.dmem (c.ma + 760#64) 4 (max s.mem.counts ((s.mem.cells a).count + 1)) := by
    rw [hd]
    have hlt' : max s.mem.counts ((s.mem.cells a).count + 1) < 2 ^ 32 := by omega
    have := wordAt_of_write hm1 hb2r (o := 760) (n := 4) (by decide) h2 (by
      rw [maxS_eval hcnt4 hcnt hmax4 hcs32, E1.toNat_ofNat_lt (by omega)]; omega)
    rwa [maxS_eval hcnt4 hcnt hmax4 hcs32, E1.toNat_ofNat_lt (by omega)] at this
  -- A written byte is the return slot's, the count's or the largest count's.
  -- The spills: the return slot and `lim0`.
  let Sp : BitVec 64 → Prop := fun p ↦ LeafW c m (cellEx s.hm a) [5] ret [(0, 0, 8)] p ∨
    LeafW c m (cellEx s.hm a) [5] ret lim0 p
  have hinW : ∀ p, LeafW c m (cellEx s.hm a) [5] ret (bumpLim ++ lim0) p →
      Sp p ∨ InRange (c.ma + 760#64) 4 p ∨ InRange (cellAddr s.hm.pg a + 24#64) 4 p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2'⟩
    rcases List.mem_append.mp hq with hq | hq
    swap
    · exact .inl (.inr ⟨q, hq, b, sz, hb, h1, h2'⟩)
    simp only [bumpLim, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl (.inl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2'⟩)
    · rw [hb2r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr (.inl ?_)
      have hnwM' := hnwM
      unfold NoWrap at hnwM'
      have hM : memBytes = 768 := rfl
      have ht : (c.ma + 760#64).toNat = c.ma.toNat + 760 :=
        KeccakGkr.toNat_add_of_lt (i := 760) (by omega)
      simp only at h1 h2'
      rw [Runtime.inRange_iff (by rw [ht]; omega), ht]; omega
    · rw [hb6r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr (.inr ?_)
      have hnwC : NoWrap (cellAddr s.hm.pg a) 32 := hwf.noWrap 6 _ _ hb6r
      unfold NoWrap at hnwC
      have ht : (cellAddr s.hm.pg a + 24#64).toNat = (cellAddr s.hm.pg a).toNat + 24 :=
        KeccakGkr.toNat_add_of_lt (i := 24) (by omega)
      simp only at h1 h2'
      rw [Runtime.inRange_iff (by rw [ht]; omega), ht]; omega
  have hcellIn : ∀ p, InRange (cellAddr s.hm.pg a + 24#64) 4 p → InRange (cellAddr s.hm.pg a) 32 p :=
    fun p hp ↦ Hints.inRange_sub (o := 24) (by decide) hp
  have hmaxIn : ∀ p, InRange (c.ma + 760#64) 4 p → InRange c.ma memBytes p :=
    fun p hp ↦ Hints.inRange_sub (o := 760) (by decide) hp
  -- The return slot: free frame bytes, off the `Mem`'s footprint.
  have hret := fun p hp ↦ h.range_free (lo := 0) (hi := 8) (by decide) (p := p) hp
  have hok0 := h.spills_ok (ex := cellEx s.hm a) (ret := ret) hff
  have retF : ∀ p, Sp p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := by
    rintro p (⟨q, hq, b, sz, hb, h1, h2'⟩ | hp)
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [hb0r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact hret p ⟨by simp only at h1; omega, by simp only at h2'; omega⟩
    · refine ⟨?_, (hok0 p hp).1.2⟩
      obtain ⟨q, hq, b, sz, hb, h1, h2'⟩ := hp
      obtain ⟨hq0, hqF⟩ := hl0 q hq
      rw [hq0, hb0r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hnw' := hnw
      unfold NoWrap at hnw'
      rw [Runtime.inRange_iff hnw']; omega
  have retNotFoot : ∀ p, Sp p → ¬ memFoot c.ma s.hm s.mem p := fun p hp hf ↦ by
    obtain ⟨-, hn, -⟩ := retF p hp
    rcases hf with ⟨x, hx, hpx⟩ | ⟨hm0, hc⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · have hap : Apart (c.R - 8#64) frameBytes c.ma memBytes :=
          h.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide) rfl rfl
        exact not_inRange_of_apart hap hnw hnwM (retF p hp).1 hpx
      · exact hn (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨x, LS.mem_blocks.1 hx, hpx⟩)))))))
    · exact hn (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by rw [hm0]; exact hc)))))))))
  have hag : ∀ p, memFoot c.ma s.hm s.mem p → ¬ InRange (cellAddr s.hm.pg a + 24#64) 4 p →
      ¬ InRange (c.ma + 760#64) 4 p → m'.dmem.get? p = m.dmem.get? p := fun p hf h1 h2' ↦
    hs p fun hw' ↦ (hinW p hw').elim (fun hr ↦ retNotFoot p hr hf) fun h ↦ h.elim h2' h1
  have hEG := H.emptyGroup
  have hM := H.mem.bump H.memHeld.disj hEG.1 hEG.2 hlt hag hwc hwm
  have hblk : s.hm.blocks (s.mem.bump a).2 = s.hm.blocks s.mem := by
    rw [bump_of_lt hlt]; rfl
  have hk1 : Kept m.dmem m'.dmem := by rw [hd]; exact hm1.kept_ro hwf
  have hdf1 : m'.df = false := hdf.trans (hm1.df.trans h.df)
  have hInM : ∀ p, InRange (c.ma + 760#64) 4 p ∨ InRange (cellAddr s.hm.pg a + 24#64) 4 p →
      InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p := fun p hw' ↦ by
    rcases hw' with h1 | h1
    · exact ⟨_, List.mem_cons_self, hmaxIn p h1⟩
    · exact ⟨_, List.mem_cons_of_mem _ (mem_blocks_page hpgi), cell_in_page hnwPg (hcellIn p h1)⟩
  have hprog : ∀ p, InRange (c.ma + 728#64) 8 p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    hag p (.inl ⟨_, List.mem_cons_self, Hints.inRange_sub (o := 728) (N := 8) (M := memBytes)
        (by decide) hp⟩)
      (fun hc ↦ page_not_mem H.memHeld.disj
        ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr hpgi, rfl⟩, cell_in_page hnwPg (hcellIn p hc)⟩
        (Hints.inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide) hp))
      (SegWalk.not_both_off hnwM (o := 728) (k := 8) (o' := 760) (k' := 4) (by decide) (by decide)
        (by decide) hp)
  have hon1 := On.of_mem h hrsp hdf1 hk1 hs (fun p hw' ↦ (hinW p hw').elim (fun hr ↦ .inl (retF p hr))
    fun h ↦ .inr (hInM p h)) hM hblk hprog
  have hstep1 := Step.of_mem h hk1 hs (fun p hw' ↦ (hinW p hw').elim
    (fun hr ↦ ⟨c.frameReg, List.mem_append_left _ List.mem_cons_self, (retF p hr).1⟩)
    fun h ↦ by
      obtain ⟨r, hr, hpr⟩ := hInM p h
      exact ⟨r, (regions_perm c s).mem_iff.mpr (List.mem_append_right _ hr), hpr⟩) hblk
  -- The frame above `R` is kept.
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  obtain ⟨-, -, hcross⟩ :=
    List.pairwise_append.1 (((regions_perm c s).pairwise_iff hsym).1 H.disj.2)
  have hFo : c.frameReg ∈ others c s := by simp [others]
  have hframe : ∀ p, InRange c.R walkFrame p → ¬ LeafW c m (cellEx s.hm a) [5] ret lim0 p →
      m'.dmem.get? p = m.dmem.get? p :=
    fun p hp hn0 ↦ hs p fun hw' ↦ by
      rcases hinW p hw' with (hr | hr) | h1
      · exact not_leafW_ret hnw hp hr
      · exact hn0 hr
      · obtain ⟨r, hr, hpr⟩ := hInM p h1
        have inFr : InRange (c.R - 8#64) frameBytes p := by
          obtain ⟨hS8, hR⟩ := h.stackN
          have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
          have hnw' := hnw
          unfold NoWrap at hnw'
          have hF : frameBytes = 2696 := rfl
          have hW : walkFrame = 2688 := rfl
          rw [Runtime.inRange_iff (by omega)] at hp
          rw [Runtime.inRange_iff hnw']; omega
        exact not_inRange_of_apart (hcross _ hFo _ hr) hnw
          (H.disj.1 r ((regions_perm c s).mem_iff.mpr (List.mem_append_right _ hr))) inFr hpr
  exact ⟨hon1, hstep1, fun p hp ↦ hframe p (local_above hnw hp) fun hw' ↦ (hok0 p hw').2 hp,
    hframe⟩

/-- **A bump's leaf**: from the loop's state `s` at `m`, the cell `a` covered, its count below
`2^32 - 1`, a leaf `S` of the cell's environment (`BumpLeaf`), at a machine `m'` with the leaf's
memory, direction flag and RSP `R`: the loop at `s` with the `Mem` bumped, a step from `m`, the
locals and the frame above `R` kept (`On.bumpLeafW` without spills). -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.bumpLeaf (h : On c s L m) {a : Nat} (hlt : a < s.mem.used)
    (hcnt : (s.mem.cells a).count + 1 < 2 ^ 32) {ret : BitVec 64} {S : SState} {st : MachineData}
    (hm1 : Match (c.env m (cellEx s.hm a) [5] ret) S st) (hS : BumpLeaf S) {m' : MachineData}
    (hd : m'.dmem = st.dmem) (hdf : m'.df = st.df) (hrsp : rspOf m' = c.R) :
    On c { s with mem := (s.mem.bump a).2 } L m' ∧ Step c s { s with mem := (s.mem.bump a).2 } [] m m' ∧
      KeepsLocals c false m m' ∧ ∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨hw, h6, h2⟩ := hS
  obtain ⟨hon, hst, hkl, hfr⟩ := h.bumpLeafW hlt hcnt hm1 (lim0 := []) (by simpa using hw) h6 h2
    (fun _ h ↦ absurd h List.not_mem_nil) (by decide) hd hdf hrsp
  exact ⟨hon, hst, hkl, fun p hp ↦ hfr p hp fun ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
