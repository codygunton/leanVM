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
    · have hap := cells_apart (h := h) (x := x) (pages_disjoint hD) hk hcp he
      exact KeccakGkr.not_inRange_of_apart' (cellAddr_noWrap (hnwP k hk) hk)
        (cellAddr_noWrap (hnwP c hcp) hcp) hap hp (hcntIn p h1)
  rw [bump_of_lt hc]
  refine H.agree_cells hD hE hEp (fun p hf hp h2 ↦ hag p hf (fun h1 ↦ hp (cell_inPages hD hcp
    (hcntIn p h1))) h2) (fun k hk ↦ ?_) (fun k hk ↦ ?_) hmax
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

end

end

end ProverX64V3Clmul.Execute.WalkMem
