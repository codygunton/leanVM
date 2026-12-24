module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Put
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.RowPush

/-!
# `Machine::bump` of `walk::<Mem>` in memory (x86-64)

`Mem::bump` (`execute.rs:695`), inlined in each handler that bumps a cell (`put_counted`'s second
half, `DEREF`'s two bumps): on a covered cell, its count (`u32` at `24`) advanced, and the
largest count (`u32` at the `Mem`'s `760`) raised to it.

`MemFullAt.bump`: memory changed only in those two words, holding the new values, holds the `Mem`
the model's `bump` gives.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange wAgree0 wAgreeLit inRange_of_off)
open ProverX64V3Clmul.Hints (inRange_sub)
open ProverX64V3Clmul.KeccakGkr (apart_symm)

@[expose] public section

section
variable {d d' : DataMem} {ma : BitVec 64} {h : MemHdrs} {x : Mem GPow}

/-- `bump` of a covered cell: its count advanced, `counts` raised to it. -/
theorem bump_of_lt {c : Nat} (hc : c < x.used) :
    (x.bump c).2 = { x with
      cells := fun i ↦ if i = c then { x.cells c with count := (x.cells c).count + 1 } else x.cells i,
      counts := max x.counts ((x.cells c).count + 1) } := by
  simp [Mem.bump, Mem.ensure, Nat.not_le.mpr hc, Mem.setCell]

/-- A byte of cell `c`'s 32 is in its page. -/
theorem cell_inPages (hD : Disjoint ((ma, memBytes) :: h.blocks x)) {c : Nat}
    (hc : c < pageCells * x.pages) {p : BitVec 64} (hp : InRange (cellAddr h.pg c) 32 p) :
    InRegions (pageRegs h.pg x.pages) p :=
  ⟨_, page_mem hc, cell_in_page (hD.1 _ (List.mem_cons_of_mem _
    ((h.blocks_perm x).mem_iff.mpr (List.mem_append_left _ (page_mem hc))))) hp⟩

/-- A byte of a page is not one of the `Mem`'s own bytes. -/
theorem page_not_mem (hD : Disjoint ((ma, memBytes) :: h.blocks x)) {p : BitVec 64}
    (hp : InRegions (pageRegs h.pg x.pages) p) : ¬ InRange ma memBytes p := by
  obtain ⟨q, hq, hpq⟩ := hp
  have hqb : q ∈ (ma, memBytes) :: h.blocks x :=
    List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr (List.mem_append_left _ hq))
  exact fun hm ↦ KeccakGkr.not_inRange_of_apart' (hD.1 q hqb) (hD.1 _ List.mem_cons_self)
    (pages_apart hD hq List.mem_cons_self) hpq hm

/-- The pages, apart from each other. -/
theorem pages_disjoint (hD : Disjoint ((ma, memBytes) :: h.blocks x)) :
    Disjoint (pageRegs h.pg x.pages) := by
  have hP : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      (pageRegs h.pg x.pages ++ h.rest x) :=
    (h.blocks_perm x).pairwise (List.pairwise_cons.mp hD.2).2 fun hab ↦ apart_symm hab
  exact ⟨fun q hq ↦ hD.1 q (List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
    (List.mem_append_left _ hq))), hP.sublist (List.sublist_append_left _ _)⟩

/-- A cell's 32 bytes do not wrap: its page does not. -/
theorem cellAddr_noWrap {k : Nat} (hnw : NoWrap (h.pg (k / pageCells)) pageBytes)
    (_hk : k < pageCells * x.pages) : NoWrap (cellAddr h.pg k) 32 := by
  have hm := Nat.mod_lt k (show 0 < pageCells by decide)
  unfold NoWrap at hnw ⊢
  unfold cellAddr
  rw [KeccakGkr.toNat_add_of_lt (by simp only [pageBytes, cellBytes, pageCells] at hnw hm ⊢; omega)]
  simp only [pageBytes, cellBytes, pageCells] at hnw hm ⊢
  omega

/-- **One cell bumped**: memory changed, in the `Mem`'s footprint (`memFoot`), only in cell `c`'s
count and the `Mem`'s largest count, which hold the new values, holds the `Mem` `bump` gives. -/
theorem MemFullAt.bump (H : MemFullAt d ma h x) (hD : Disjoint ((ma, memBytes) :: h.blocks x))
    (hE : h.t.mask = 0 → NoWrap h.ctrl 16 ∧ BytesAt d h.ctrl (List.replicate 16 0xFF))
    (hEp : h.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs h.pg x.pages, Apart h.ctrl 16 q.1 q.2)
    {c : Nat} (hc : c < x.used)
    (hag : ∀ p, memFoot ma h x p → ¬ InRange (cellAddr h.pg c + 24#64) 4 p →
      ¬ InRange (ma + 760#64) 4 p → d'.get? p = d.get? p)
    (hw : WordAt d' (cellAddr h.pg c + 24#64) 4 ((x.cells c).count + 1))
    (hmax : WordAt d' (ma + 760#64) 4 (max x.counts ((x.cells c).count + 1))) :
    MemFullAt d' ma h (x.bump c).2 := by
  have hcp : c < pageCells * x.pages := Nat.lt_of_lt_of_le hc H.mem.usedLe
  have hnwP : ∀ k < pageCells * x.pages, NoWrap (h.pg (k / pageCells)) pageBytes := fun k hk ↦
    hD.1 _ (List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
      (List.mem_append_left _ (page_mem hk))))
  -- The count's bytes are cell `c`'s; the largest count's are the `Mem`'s.
  have hcntIn : ∀ p, InRange (cellAddr h.pg c + 24#64) 4 p → InRange (cellAddr h.pg c) 32 p :=
    fun p hp ↦ inRange_sub (o := 24) (by decide) hp
  have hmaxIn : ∀ p, InRange (ma + 760#64) 4 p → InRange ma memBytes p :=
    fun p hp ↦ inRange_sub (o := 760) (by decide) hp
  -- A byte of a cell other than `c`, or of `c` off its count, kept.
  have hcell : ∀ k < pageCells * x.pages, ∀ p, InRange (cellAddr h.pg k) 32 p →
      (k = c → ¬ InRange (cellAddr h.pg c + 24#64) 4 p) → d'.get? p = d.get? p := by
    intro k hk p hp hkc
    have hpg := cell_inPages hD hk hp
    obtain ⟨q, hq, hpq⟩ := hpg
    refine hag p (.inl ⟨q, List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
      (List.mem_append_left _ hq)), hpq⟩) (fun h1 ↦ ?_)
      (fun h2 ↦ page_not_mem hD ⟨q, hq, hpq⟩ (hmaxIn p h2))
    by_cases he : k = c
    · exact hkc he h1
    · have hap := cells_apart (hm := h) (x := x) (pages_disjoint hD) hk hcp he
      exact KeccakGkr.not_inRange_of_apart' (cellAddr_noWrap (hnwP k hk) hk)
        (cellAddr_noWrap (hnwP c hcp) hcp) hap hp (hcntIn p h1)
  rw [bump_of_lt hc]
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
      have hs : AgreeAt d d' (cellAddr h.pg k + 28#64) 1 := AgreeAt.of_inRange fun p hp ↦
        hcell k hk p (inRange_sub (o := 28) (by decide) hp) fun _ h1 ↦ by
          have hnw := cellAddr_noWrap (hnwP k hk) hk
          rw [inRange_off_iff (M := 32) hnw (by decide)] at h1 hp
          omega
      simp only [↓reduceIte]
      exact ⟨wAgree0 hy.c0 ha (by decide), wAgreeLit 8 hy.c1 ha (by decide),
        wAgreeLit 16 hy.c2 ha (by decide), hw, by
          have := hy.state
          rw [show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl] at this ⊢
          exact ProverAsm.Runtime.WordAt.of_agree this (hs.sub0 le_rfl)⟩
    · simp only [he, ↓reduceIte]
      exact SegWalk.CellAt.agree (H.mem.pages.cell k hk)
        (AgreeAt.of_inRange fun p hp ↦ hcell k hk p hp fun h' ↦ absurd h' he)
  · have := H.fresh k hk
    have hkc : k ≠ c := by omega
    simp only [hkc, ↓reduceIte, this]
  · by_cases he : k = c
    · subst he; simp only [↓reduceIte] at hk ⊢; exact hc
    · simp only [he, ↓reduceIte] at hk; exact H.linkedLt k hk

end

end

end ProverX64V3Clmul.Execute.WalkMem
