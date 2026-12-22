module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Cell
public import ProverX64V3Clmul.Execute.WalkMem.E2.Store

/-!
# `walk::<Mem>`'s inlined `Machine::read` (x86-64): the cell's store, from any leaf

`walk::<Mem>` inlines `Machine::read(a)` of a covered cell (`execute.rs:674`) in two stores: the
cell's count one more (`u32` at `24`), its state `written` (`2`, the byte at `28`) and `counts`
their maximum (`u32` at the `Mem`'s `760`) first; then, for a cell not written, `a` pushed on the
unwritten reads. Between them the `Mem` is `readMid x a` (`read_eq_readMid`).

- `MemFullAt.readMid`: memory changed, on what `MemFullAt` reads, only in the cell's count and
  state and in `counts`, which hold the new values, holds `readMid x a`.
- `On.read_leaf`: a leaf of any walk from `E3.cellEx`'s environment (regions `5`, the page's
  entry, and `6`, the cell) that made the first store and spilled only frame bytes off what `Held`
  reads and off the locals (`frameFree`) holds the loop with the `Mem` `readMid`. The handlers'
  reads (`Xor`/`Mul`'s two, `Jump`'s three, `Deref`'s) each give their leaf's facts.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr cellBytes pageCells stateCode)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange wAgree0 wAgreeLit)
open ProverX64V3Clmul.Hints (inRange_sub)

@[expose] public section

/-! ## The model -/

/-- **The `Mem` between the read's stores**: cell `a`'s count one more and its state `written`,
`counts` their maximum; the unwritten reads as before. -/
def readMid (x : Mem GPow) (a : Nat) : Mem GPow :=
  { (x.read a).2.2 with unwrittenReads := x.unwrittenReads }

section
variable {x : Mem GPow} {a : Nat}

/-- `readMid` of a covered cell, field by field. -/
theorem readMid_of_lt (h : a < x.used) :
    readMid x a = { x with
      cells := fun i ↦ if i = a then { x.cells a with state := .written, count := (x.cells a).count + 1 }
        else x.cells i
      counts := max x.counts ((x.cells a).count + 1) } := by
  unfold readMid
  rw [read_of_lt h]

/-- **The read of a covered cell** is `readMid` with `a` pushed if it was not written. -/
theorem read_eq_readMid (h : a < x.used) :
    (x.read a).2.2 = { readMid x a with unwrittenReads :=
      if (x.cells a).state = .written then x.unwrittenReads else x.unwrittenReads.push a } := by
  unfold readMid
  rw [read_of_lt h]

/-- `readMid` keeps the pages and the g-powers, so the `Mem`'s blocks. -/
theorem blocks_readMid (hm : MemHdrs) (h : a < x.used) : hm.blocks (readMid x a) = hm.blocks x := by
  rw [readMid_of_lt h]
  rfl

end

/-! ## In memory -/

section
variable {d d' : DataMem} {ma : BitVec 64} {h : MemHdrs} {x : Mem GPow}

/-- **One cell read, its first store**: memory changed, on what `MemFullAt` reads (`memFoot`), only
in cell `c`'s count and state and in the `Mem`'s largest count, which hold the new values, holds
`readMid x c`. -/
theorem MemFullAt.readMid (H : MemFullAt d ma h x) (hD : Disjoint ((ma, memBytes) :: h.blocks x))
    (hE : h.t.mask = 0 → NoWrap h.ctrl 16 ∧ BytesAt d h.ctrl (List.replicate 16 0xFF))
    (hEp : h.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs h.pg x.pages, Apart h.ctrl 16 q.1 q.2)
    {c : Nat} (hc : c < x.used)
    (hag : ∀ p, memFoot ma h x p → ¬ InRange (cellAddr h.pg c + 24#64) 5 p →
      ¬ InRange (ma + 760#64) 4 p → d'.get? p = d.get? p)
    (hw : WordAt d' (cellAddr h.pg c + 24#64) 4 ((x.cells c).count + 1))
    (hst : WordAt d' (cellAddr h.pg c + 28#64) 1 2)
    (hmax : WordAt d' (ma + 760#64) 4 (max x.counts ((x.cells c).count + 1))) :
    MemFullAt d' ma h (WalkMem.readMid x c) := by
  have hcp : c < pageCells * x.pages := Nat.lt_of_lt_of_le hc H.mem.usedLe
  have hnwP : ∀ k < pageCells * x.pages, NoWrap (h.pg (k / pageCells)) pageBytes := fun k hk ↦
    hD.1 _ (List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
      (List.mem_append_left _ (page_mem hk))))
  have hcntIn : ∀ p, InRange (cellAddr h.pg c + 24#64) 5 p → InRange (cellAddr h.pg c) 32 p :=
    fun p hp ↦ inRange_sub (o := 24) (by decide) hp
  have hmaxIn : ∀ p, InRange (ma + 760#64) 4 p → InRange ma memBytes p :=
    fun p hp ↦ inRange_sub (o := 760) (by decide) hp
  -- A byte of a cell is the `Mem`'s footprint.
  have hfoot : ∀ k < pageCells * x.pages, ∀ p, InRange (cellAddr h.pg k) 32 p → memFoot ma h x p :=
    fun k hk p hp ↦ by
      obtain ⟨q, hq, hpq⟩ := cell_inPages hD hk hp
      exact .inl ⟨q, List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
        (List.mem_append_left _ hq)), hpq⟩
  -- A byte of a cell other than `c`, or of `c` off its count and state, kept.
  have hcell : ∀ k < pageCells * x.pages, ∀ p, InRange (cellAddr h.pg k) 32 p →
      (k = c → ¬ InRange (cellAddr h.pg c + 24#64) 5 p) → d'.get? p = d.get? p := by
    intro k hk p hp hkc
    refine hag p (hfoot k hk p hp) (fun h1 ↦ ?_)
      (fun h2 ↦ page_not_mem hD (cell_inPages hD hk hp) (hmaxIn p h2))
    by_cases he : k = c
    · exact hkc he h1
    · have hap := cells_apart (hm := h) (x := x) (pages_disjoint hD) hk hcp he
      exact KeccakGkr.not_inRange_of_apart' (cellAddr_noWrap (hnwP k hk) hk)
        (cellAddr_noWrap (hnwP c hcp) hcp) hap hp (hcntIn p h1)
  rw [readMid_of_lt hc]
  refine H.agree_cells hD hE hEp (fun p hf hp h2 ↦ hag p hf (fun h1 ↦ hp (cell_inPages hD hcp
    (hcntIn p h1))) h2) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) hmax
  · by_cases he : k = c
    · subst he
      have hy := H.mem.pages.cell k hk
      have ha : AgreeAt d d' (cellAddr h.pg k) 24 := AgreeAt.of_inRange fun p hp ↦
        hcell k hk p (inRange_mono (by decide) hp) fun _ h1 ↦ by
          have hnw := cellAddr_noWrap (hnwP k hk) hk
          rw [inRange_off_iff (M := 32) hnw (by decide)] at h1
          have hnw24 : NoWrap (cellAddr h.pg k) 24 := by unfold NoWrap at hnw ⊢; omega
          have := (inRange_nw_iff hnw24).mp hp
          omega
      simp only [↓reduceIte]
      exact ⟨wAgree0 hy.c0 ha (by decide), wAgreeLit 8 hy.c1 ha (by decide),
        wAgreeLit 16 hy.c2 ha (by decide), hw, hst⟩
    · simp only [he, ↓reduceIte]
      exact SegWalk.CellAt.agree (H.mem.pages.cell k hk)
        (AgreeAt.of_inRange fun p hp ↦ hcell k hk p hp fun h' ↦ absurd h' he)
  · have := H.fresh k hk
    have hkc : k ≠ c := by omega
    simp only [hkc, ↓reduceIte, this]
  · by_cases he : k = c
    · subst he
      simp only [↓reduceIte] at hk
      exact absurd hk (by decide)
    · simp only [he, ↓reduceIte] at hk; exact H.linkedLt k hk

end

/-! ## From a walk's leaf -/

variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- **The read's first store, from a leaf**: from the loop at `s` at `m`, the cell `a` below `used`
(its count below `u32::MAX`), a leaf of a walk from `E3.cellEx`'s environment, RSP back at `R`,
whose writes lie in frame ranges `lim` (off what `Held` reads and off the locals: `frameFree`) and
in the cell's count and state and `counts`: the count `tc` (one more, as `htc` evaluates it), the
state `2`, `counts` `tm` (their maximum, `htm`). The loop holds the `Mem` `readMid`; a step; the
locals kept; the frame off `lim` kept. -/
theorem On.read_leaf {m m' : MachineData} (h : On c s L m) {a : Nat} (ha : a < s.mem.used)
    (hcnt : (s.mem.cells a).count + 1 < 2 ^ 32) {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m (E3.cellEx s.hm a) [5] ret) S m')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S (lim ++ [(2, 760, 764), (6, 24, 29)]) = true)
    (hok : frameFree false [5] lim = true) (hfr : lim.all (fun q ↦ q.1 == 0) = true)
    {tc tm : Sym}
    (hwc : ∀ i < 4, findWrite 6 (24 + i) S.mem = some (tc, i))
    (htc : ∀ {env : Env} {u : Nat}, env.load 6 24 4 = BitVec.ofNat 64 u → u + 1 < 2 ^ 32 →
      tc.eval env = BitVec.ofNat 64 (u + 1))
    (hst : findWrite 6 28 S.mem = some (.lit 2, 0))
    (hwm : ∀ i < 4, findWrite 2 (760 + i) S.mem = some (tm, i))
    (htm : ∀ {env : Env} {u v : Nat}, env.load 6 24 4 = BitVec.ofNat 64 u → u + 1 < 2 ^ 32 →
      env.load 2 760 4 = BitVec.ofNat 64 v → v < 2 ^ 32 →
      tm.eval env = BitVec.ofNat 64 (max v (u + 1))) :
    On c { s with mem := readMid s.mem a } L m' ∧
      Step c s { s with mem := readMid s.mem a } [] m m' ∧ KeepsLocals c false m m' ∧
      ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ limW (c.env m (E3.cellEx s.hm a) [5] ret) lim p →
        m'.dmem.get? p = m.dmem.get? p := by
  have H := h.held
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le ha H.mem.mem.usedLe
  have hpgi : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  set env := c.env m (E3.cellEx s.hm a) [5] ret with henv
  have hwf : env.WFRo := E3.On.cell_wf h hpg ret
  have hb6 := E3.cellEx_base6 (c := c) (s := s) m a [5] ret
  have hb0r : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb2r : env.regions[2]? = some (c.ma, memBytes) := rfl
  have hb6r : env.regions[6]? = some (cellAddr s.hm.pg a, 32) := rfl
  have hcell := H.mem.mem.pages.cell a hpg
  have hcnt4 : env.load 6 24 4 = BitVec.ofNat 64 (s.mem.cells a).count := by
    apply E1.load_of_wordAt; rw [hb6]; exact hcell.count
  have hcs32 : s.mem.counts < 2 ^ 32 := E1.wordAt_lt H.mem.mem.counts
  have hmax4 : env.load 2 760 4 = BitVec.ofNat 64 s.mem.counts := E3.mem_load (o := 760) H.mem.mem.counts
  have hnw := h.frame_noWrap
  have hnwM : NoWrap c.ma memBytes := h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  have hnwPg := (H.live _ (E3.page_block hpg)).2.2
  have hnwC : NoWrap (cellAddr s.hm.pg a) 32 := hwf.noWrap 6 _ _ hb6r
  have hs := hm.sameOutside_within hwf hww
  -- The three words written.
  have hwc' : WordAt m'.dmem (cellAddr s.hm.pg a + 24#64) 4 ((s.mem.cells a).count + 1) := by
    have := E3.wordAt_of_write hm hb6r (o := 24) (n := 4) (by decide) hwc (by
      rw [htc hcnt4 hcnt, E1.toNat_ofNat_lt (by omega)]; omega)
    rwa [htc hcnt4 hcnt, E1.toNat_ofNat_lt (by omega)] at this
  have hst' : WordAt m'.dmem (cellAddr s.hm.pg a + 28#64) 1 2 := by
    have := E3.wordAt_of_write hm hb6r (o := 28) (n := 1) (v := .lit 2) (by decide)
      (fun i hi ↦ by obtain rfl : i = 0 := by omega
                     exact hst) (by show (BitVec.ofNat 64 2).toNat < 256 ^ 1; decide)
    simpa [Sym.eval] using this
  have hwm' : WordAt m'.dmem (c.ma + 760#64) 4 (max s.mem.counts ((s.mem.cells a).count + 1)) := by
    have hlt : max s.mem.counts ((s.mem.cells a).count + 1) < 2 ^ 32 := by omega
    have := E3.wordAt_of_write hm hb2r (o := 760) (n := 4) (by decide) hwm (by
      rw [htm hcnt4 hcnt hmax4 hcs32, E1.toNat_ofNat_lt (by omega)]; omega)
    rwa [htm hcnt4 hcnt hmax4 hcs32, E1.toNat_ofNat_lt (by omega)] at this
  -- The frame ranges of `lim`.
  have hspill := h.spills_ok (ex := E3.cellEx s.hm a) (ret := ret) hok
  have hlimF : ∀ p, limW env lim p → InRange (c.R - 8#64) frameBytes p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    have hq0 : q.1 = 0 := by
      have := List.all_eq_true.mp hfr q hq
      simpa using this
    have hqF : q.2.2 ≤ frameBytes := by
      simp only [frameFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hok
      rcases hok.2 q hq with ⟨⟨-, hF⟩, -⟩ | ⟨⟨h2', -⟩, -⟩
      · exact hF
      · omega
    rw [hq0, hb0r, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw' := hnw
    unfold NoWrap at hnw'
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
    omega
  -- A written byte: a spill, or the `Mem`'s (`counts`, or the cell's count and state).
  have hcellIn : ∀ p, InRange (cellAddr s.hm.pg a + 24#64) 5 p → InRange (cellAddr s.hm.pg a) 32 p :=
    fun p hp ↦ inRange_sub (o := 24) (by decide) hp
  have hmaxIn : ∀ p, InRange (c.ma + 760#64) 4 p → InRange c.ma memBytes p :=
    fun p hp ↦ inRange_sub (o := 760) (by decide) hp
  have hinW : ∀ p, limW env (lim ++ [(2, 760, 764), (6, 24, 29)]) p →
      limW env lim p ∨ InRange (c.ma + 760#64) 4 p ∨ InRange (cellAddr s.hm.pg a + 24#64) 5 p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact .inl ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb2r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      right; left
      have hnwM' := hnwM
      unfold NoWrap at hnwM'
      have hM : memBytes = 768 := rfl
      have ht : (c.ma + 760#64).toNat = c.ma.toNat + 760 :=
        KeccakGkr.toNat_add_of_lt (i := 760) (by omega)
      simp only at h1 h2
      rw [Runtime.inRange_iff (by rw [ht]; omega), ht]; omega
    · rw [hb6r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      right; right
      have hnwC' := hnwC
      unfold NoWrap at hnwC'
      have ht : (cellAddr s.hm.pg a + 24#64).toNat = (cellAddr s.hm.pg a).toNat + 24 :=
        KeccakGkr.toNat_add_of_lt (i := 24) (by omega)
      simp only at h1 h2
      rw [Runtime.inRange_iff (by rw [ht]; omega), ht]; omega
  have hInM : ∀ p, InRange (c.ma + 760#64) 4 p ∨ InRange (cellAddr s.hm.pg a + 24#64) 5 p →
      InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p := by
    rintro p (h1 | h1)
    · exact ⟨_, List.mem_cons_self, hmaxIn p h1⟩
    · exact ⟨_, List.mem_cons_of_mem _ (mem_blocks_page hpgi), cell_in_page hnwPg (hcellIn p h1)⟩
  -- The frame is apart from the `Mem`'s regions and from the empty links' group.
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  obtain ⟨-, -, hcross⟩ :=
    List.pairwise_append.1 (((regions_perm c s).pairwise_iff hsym).1 H.disj.2)
  have hFo : c.frameReg ∈ others c s := by simp [others]
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  have frameNotM : ∀ p, InRange (c.R - 8#64) frameBytes p →
      ¬ InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p := by
    rintro p hp ⟨r, hr, hpr⟩
    exact not_inRange_of_apart (hcross _ hFo _ hr) hnw
      (H.disj.1 r ((regions_perm c s).mem_iff.mpr (List.mem_append_right _ hr))) hp hpr
  have frameNotFoot : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ memFoot c.ma s.hm s.mem p := by
    rintro p hp (hpM | ⟨hm0, hpc⟩)
    · exact frameNotM p hp hpM
    · have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hmask := H.mem.mem.links.hdr.mask
      rw [e, hm0] at hmask
      obtain ⟨hnwE, -, -, -, hapE⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
      exact not_inRange_of_apart (hapE _ hFr) hnwE hnw hpc hp
  -- **The `Mem`.**
  have e704 : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hEG : (s.hm.t.mask = 0 → NoWrap s.hm.ctrl 16 ∧ BytesAt m.dmem s.hm.ctrl (List.replicate 16 0xFF)) ∧
      (s.hm.t.mask = 0 → ∀ q ∈ (c.ma, memBytes) :: pageRegs s.hm.pg s.mem.pages,
        Apart s.hm.ctrl 16 q.1 q.2) := by
    refine ⟨fun hm0 ↦ ?_, fun hm0 q hq ↦ ?_⟩
    · have hmask := H.mem.mem.links.hdr.mask
      rw [e704, hm0] at hmask
      obtain ⟨hnwE, hbt, -⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
      exact ⟨hnwE, hbt⟩
    · have hmask := H.mem.mem.links.hdr.mask
      rw [e704, hm0] at hmask
      obtain ⟨-, -, -, -, hapE⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
      apply hapE
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_append_left _ (by simp [Ctx.fixedRegs])
      · exact List.mem_append_right _ (LS.mem_blocks.1
          ((s.hm.blocks_perm s.mem).mem_iff.mpr (List.mem_append_left _ hq)))
  have hM : MemFullAt m'.dmem c.ma s.hm (readMid s.mem a) :=
    H.mem.readMid H.memHeld.disj hEG.1 hEG.2 ha (fun p hf h1 h2 ↦ hs p fun hw ↦ by
      rcases hinW p hw with hw | hw | hw
      · exact frameNotFoot p (hlimF p hw) hf
      · exact h2 hw
      · exact h1 hw) hwc' hst' hwm'
  have hblk := blocks_readMid s.hm (x := s.mem) ha
  have hk1 : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hrsp1 : rspOf m' = c.R := by
    show m'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    exact (eval_ptr hb0r 8).trans (BitVec.sub_add_cancel _ _)
  have hdf1 : m'.df = false := hm.df.trans h.df
  have hW : ∀ p, limW env (lim ++ [(2, 760, 764), (6, 24, 29)]) p →
      (InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p) ∨
        InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p := fun p hw ↦ by
    rcases hinW p hw with hw | hw
    · exact .inl ⟨hlimF p hw, (hspill p hw).1.2⟩
    · exact .inr (hInM p hw)
  have hon1 := On.of_mem h hrsp1 hdf1 hk1 hs hW hM hblk fun p hp ↦ hs p fun hw ↦ by
    have hpM : InRange c.ma memBytes p := inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide) hp
    rcases hinW p hw with hw | hw | hw
    · exact frameNotM p (hlimF p hw) ⟨_, List.mem_cons_self, hpM⟩
    · exact SegWalk.not_both_off hnwM (o := 728) (k := 8) (o' := 760) (k' := 4) (by decide)
        (by decide) (by decide) hp hw
    · exact page_not_mem H.memHeld.disj
        ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr hpgi, rfl⟩, cell_in_page hnwPg (hcellIn p hw)⟩
        hpM
  have hstep1 := Step.of_mem h hk1 hs (fun p hw ↦ by
    rcases hW p hw with ⟨hf, -⟩ | ⟨r, hr, hpr⟩
    · exact ⟨_, hFr, hf⟩
    · exact ⟨r, (regions_perm c s).mem_iff.mpr (List.mem_append_right _ hr), hpr⟩) hblk
  have hframe : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ limW env lim p →
      m'.dmem.get? p = m.dmem.get? p := fun p hp hnl ↦ hs p fun hw ↦ by
    rcases hinW p hw with hw | hw
    · exact hnl hw
    · exact frameNotM p hp (hInM p hw)
  refine ⟨hon1, hstep1, fun p hp ↦ hs p fun hw ↦ ?_, hframe⟩
  rcases hinW p hw with hw | hw
  · exact (hspill p hw).2 hp
  · have hnw' := hnw
    have hpF : InRange (c.R - 8#64) frameBytes p := by
      have := E3.local_above (hl := false) hnw hp
      obtain ⟨hS8, hR⟩ := h.stackN
      have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      unfold NoWrap at hnw'
      have hF : frameBytes = 2696 := rfl
      have hWk : walkFrame = 2688 := rfl
      rw [Runtime.inRange_iff (by omega)] at this
      rw [Runtime.inRange_iff hnw']; omega
    exact frameNotM p hpF (hInM p hw)

end

end ProverX64V3Clmul.Execute.WalkMem
