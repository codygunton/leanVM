module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Call
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Walks

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the calls

The steps whose walk is one call: `over` (`V1`, `V2`; again after the copy, `Q1`, `Q2`) and the
pending counts' `grow_one` (`F1`, `F2`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegWalk.ReadK (afterOver)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

omit [Host] in
/-- The lanes' ghosts kept across a call whose result is none of them. -/
theorem lanes_keep {g g' : Nat → BitVec 64} {i j l : Nat} {v : LeanVM.Parameters.E}
    (hk : g' i = g i ∧ g' j = g j ∧ g' l = g l) (h : LanesAt g i j l v) : LanesAt g' i j l v := by
  unfold LanesAt at *
  rw [hk.1, hk.2.1, hk.2.2]
  exact h

theorem from_V1 (H : r.Hyp ρ k) (hO1 : r.From ρ k O1 r.qO1) : r.From ρ k V1 r.qV1 := by
  intro g st hA
  obtain ⟨hS, hown⟩ := hA.p.2.2
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wV1 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hok, hcov, hrsp, hrdi, hrsi⟩ := ok_V1_O1
  exact cont hO1 (over_call H hA rfl rfl rfl rfl rfl rfl hm hpc hok hcov hrsp hrdi hrsi
    (by decide) hS (SegMem.ensure_ranges _ _) (ghost_aa H.pre hA) fun g' d2 _ _ hS' ↦ ⟨hown, hS'⟩)

theorem from_V2 (H : r.Hyp ρ k) (hO3 : r.From ρ k O3 r.qO3) : r.From ρ k V2 r.qV2 := by
  intro g st hA
  obtain ⟨⟨hS, hown⟩, hLa⟩ := hA.p.2.2
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wV2 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hok, hcov, hrsp, hrdi, hrsi⟩ := ok_V2_O3
  exact cont hO3 (over_call H hA rfl rfl rfl rfl rfl rfl hm hpc hok hcov hrsp hrdi hrsi
    (by decide) hS (s2_ranges.trans (SegMem.ensure_ranges _ _)) (ghost_ab H.pre hA) fun g' d2 _ hk hS' ↦
      ⟨⟨hown, hS'⟩, laK_keep ⟨hk 25 (by decide), hk 26 (by decide), hk 27 (by decide),
        hk 64 (by decide)⟩ hLa⟩)

/-- After `grow_one`, the push's facts with room. -/
theorem pushF_grown {t : SegMem GPow} {g g' : Nat → BitVec 64} (hk : ∀ j, g' j = g j)
    {d d2 : MachineData}
    (hS : r.Seg t (fun h ↦ t.seg.pending.size < h.x.pending.cap.toNat) d2)
    (hS0 : r.Seg t (PushF t true g) d) : r.Seg t (PushF t false g') d2 := by
  obtain ⟨-, -, -, -, -, -, h47, h48⟩ := hS0
  obtain ⟨hown, σc, hc, tbc, hs, hlt⟩ := hS
  exact ⟨hown, σc, hc, tbc, hs, ⟨by simp; omega, (hk 47).trans h47, (hk 48).trans h48⟩⟩

omit [Host] in
/-- `ensure`, `over` and the raised count keep the pending counts. -/
theorem cntOver_pending (s : SegMem GPow) (c : Nat) : (cntOver (afterOver s c) c).seg.pending.size = s.seg.pending.size := by
  obtain ⟨-, -, -, -, -, hp, -⟩ := ProverX64V3Clmul.Execute.SegWalk.ReadK.over_fields (s.ensure c) c
  have hA : (afterOver s c).seg.pending = s.seg.pending := by
    unfold afterOver; dsimp only; split <;> exact hp
  unfold cntOver SegMem.setSlot
  split <;> exact congrArg Array.size hA

theorem from_F1 (H : r.Hyp ρ k) (hG1 : r.From ρ k G1 r.qG1) : r.From ρ k F1 r.qF1 := by
  intro g st hA
  obtain ⟨⟨hown, hS⟩, hLa⟩ := hA.p.2.2
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wF1 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hok, hcov, hrsp, hrdi⟩ := ok_F1_G1
  exact cont hG1 (grow_call H hA rfl rfl rfl rfl rfl rfl hm hpc hok hcov hrsp hrdi hS
    (fun h hX ↦ H.hin.room.imp_right fun hr ↦ hr.counts_growFits (by decide) (by
      have e := hX.1.1 rfl
      rw [cntOver_pending] at e
      show _ ≤ r.s.seg.fixups.size + r.s.seg.pending.size + 1
      omega))
    fun g' d2 _ hk hS' ↦ ⟨⟨hown, pushF_grown (t := cntOver (afterOver r.s r.aa) r.aa) hk hS' hS⟩,
      laK_keep ⟨hk 25, hk 26, hk 27, hk 64⟩ hLa⟩)

theorem from_F2 (H : r.Hyp ρ k) (hG2 : r.From ρ k G2 r.qG2) : r.From ρ k F2 r.qF2 := by
  intro g st hA
  obtain ⟨⟨hown, hS⟩, hLa, hLb⟩ := hA.p.2.2
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wF2 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hok, hcov, hrsp, hrdi⟩ := ok_F2_G2
  exact cont hG2 (grow_call H hA rfl rfl rfl rfl rfl rfl hm hpc hok hcov hrsp hrdi hS
    (fun h hX ↦ (show Room ρ r.s2 1 1 from H.room2).imp_right fun hr ↦ hr.counts_growFits (by decide) (by
      have e := hX.1.1 rfl
      rw [cntOver_pending] at e
      show _ ≤ r.s2.seg.fixups.size + r.s2.seg.pending.size + 1
      omega))
    fun g' d2 _ hk hS' ↦ ⟨⟨hown, pushF_grown (t := cntOver (afterOver r.s2 r.ab) r.ab) hk hS' hS⟩,
      laK_keep ⟨hk 25, hk 26, hk 27, hk 64⟩ hLa, lbK_keep ⟨hk 22, hk 23, hk 24, hk 65⟩ hLb⟩)

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
