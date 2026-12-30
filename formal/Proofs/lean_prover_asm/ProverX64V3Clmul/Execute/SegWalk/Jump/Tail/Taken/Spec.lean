module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Tail.Taken.After
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `tail`: the jump taken

From 5155 under `Tail` (`c ≠ 0`), `g_log_below` twice, inlined: `GLog.jumpD` (the logarithm in
EBP, join 6860, miss 10066) then `GLog.jumpF` (the logarithm at `124(%rsp)`, join the back edge
9534, miss 10111), each at `RowKit.pctx` of `After`'s machine; a miss stores `NotAGPower` and calls
`ExecError::new` on to the error exit 9580 (`MissSpec`).

- `taken_spec`: `TakenSpec` from `DLog`, `FLog` and the misses' `MissSpec`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Plan Run maxCells)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (pctx)
open ProverX64V3Clmul.Execute.SegWalk.GLog (Copy GLogEnd)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx}

variable {plan : Plan} {ks : Array KeccakState} {r : Run}

/-- **The jump taken**: `TakenSpec` from the two copies' contracts and the misses' paths. -/
theorem taken_spec (hI : HIn E c.toHCtx) (hRd : ReadsOff c.toHCtx (rowBlocks c.rs)) (hD : DLog E k c) (hF : FLog E k c)
    (hMD : MissSpec E k c 10066) (hMF : MissSpec E k c 10111) : TakenSpec E k c plan ks r := by
  intro cv d f s m H hr hroom hcs hplan hcv T
  obtain ⟨σ', h', tb', rs', hs, hra, hOn, hFr, hlk, hro, hnew⟩ := T.step
  have hrD : SegMem.SameRanges c.s (s.gLogBelow d plan.prog.size).2 := hr.trans (SegMem.gLogBelow_ranges s d _)
  have rD : Room E (s.gLogBelow d plan.prog.size).2 1 1 := hroom.uses (k := 0) (j := 0) (gLogBelow_uses s d _)
  have hx1 : GLog.jumpD.key.Key (pctx c σ' h' s tb' m) m d := T.dW
  refine (hD σ' h' s tb' m d plan.prog.size (hI.of_rowStep hRd hs hr hroom) hcs (T.hframe H hOn hFr hlk) (T.gWords hOn) hx1 T.progW
    (T.lenW H hplan) hplan.noWrap (by
      simp only [GLog.gRegs, pctx, List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl | rfl)
      exacts [hplan.apart.1, hplan.apart.2.1, hplan.apart.2.2]) hplan.le).bindR fun st h ↦ ?_
  obtain ⟨m2, pc2⟩ := st
  rcases h with ⟨hpc2, e1, s1, hg1, hres1, E1⟩ | ⟨hpc2, hnone1, E1⟩ | hst
  · -- `d`'s logarithm `e1` in EBP: `jumpF` from 6860
    dsimp only at hpc2 hres1 E1
    subst hpc2
    change s.gLogBelow d plan.prog.size = (some e1, s1) at hg1
    have A1 : After c s1 m2 := T.glog H hs hra hOn hFr hlk hro hnew E1 (fun p (h : False) ↦ h.elim)
      (by simp [GLog.jumpD])
      (by have h := gLogBelow_rows s d plan.prog.size; rw [hg1] at h; exact h)
      (by have h := gLogBelow_own s d plan.prog.size; rw [hg1] at h; exact h)
    obtain ⟨σ2, h2, tb2, rs2, hs2, hra2, hOn2, hFr2, hlk2, hro2, hnew2⟩ := A1.step
    have hr1 : SegMem.SameRanges c.s s1 := by have h := hrD; rw [hg1] at h; exact h
    have r1 : Room E s1 1 1 := by have h := rD; rw [hg1] at h; exact h
    have hcs1 : CacheSound s1 := by have h := hcs.gLogBelow hOn.held.inv d hplan.le; rw [hg1] at h; exact h
    -- `f` at `32(%rsp)`, kept by `jumpD`.
    have hx2 : GLog.jumpF.key.Key (pctx c σ2 h2 s1 tb2 m2) m2 f := by
      show WordAt m2.dmem (c.R + BitVec.ofNat 64 32) 8 f.lane.toNat
      refine T.fW.of_agree fun i hi ↦ ?_
      have hin := inRange_of_lt (c.R + BitVec.ofNat 64 32) hi
      have h1 := Arith.frame_in H.toHFrame (o := 32) (k := 8) (by decide) (by decide) hin
      exact E1.keep _ ((Arith.frame_range H.toHFrame (o := 32) (k := 8) (by decide)
        (by decide)).2.2 _ hin) (not_slot H (by omega)) fun h ↦ h
    refine (hF σ2 h2 s1 tb2 m2 f (hI.of_rowStep hRd hs2 hr1 r1) hcs1 (A1.hframe H hOn2 hFr2 hlk2) (A1.gWords hOn2) hx2).bindR
      fun st h ↦ ?_
    obtain ⟨m3, pc3⟩ := st
    rcases h with ⟨hpc3, e2, s2, hg2, hres2, E2⟩ | ⟨hpc3, hnone2, E2⟩ | hst
    · -- the back edge: `f`'s logarithm `e2` at `124(%rsp)`
      dsimp only at hpc3 hres2 E2
      change s1.gLogBelow f maxCells = (some e2, s2) at hg2
      have A2 : After c s2 m3 := A1.glog H hs2 hra2 hOn2 hFr2 hlk2 hro2 hnew2 E2 (fun p h ↦ h)
        (by simp [GLog.jumpF])
        (by have h := gLogBelow_rows s1 f maxCells; rw [hg2] at h; exact h)
        (by have h := gLogBelow_own s1 f maxCells; rw [hg2] at h; exact h)
      have he1 : e1 < 2 ^ 32 := lt_of_lt_of_le (gLogBelow_some_lt _ _ _ hg1)
        (hplan.le.trans (by unfold ProverAsm.Model.Hints.maxIndex; decide))
      refine .done _ (.inl ⟨hpc3, { r with pc := e1, fp := e2 }, s2, ?_, ?_⟩)
      · rw [takenE_eq, gLogThen_some hg1, gLogThen_some hg2]
      · show OpNext c (fw c) s2 e1 e2 4 (rowFs c) m3
        refine A2.opNext ?_ hres2
        rw [E2.saved .rbp (by simp [GLog.jumpF]),
          show reg (pctx c σ2 h2 s1 tb2 m2).m0 .rbp = BitVec.ofNat 64 e1 from hres1,
          BitVec.toNat_ofNat]
        omega
    · -- `f` has no logarithm below `MAX_CELLS`
      dsimp only at hpc3 E2
      subst hpc3
      change (s1.gLogBelow f maxCells).1 = none at hnone2
      -- The machine after the miss, generalized: the kernel would evaluate `.2`.
      change GLogEnd _ _ (s1.gLogBelow f maxCells).2 m3 at E2
      have hrw := gLogBelow_rows s1 f maxCells
      have how := gLogBelow_own s1 f maxCells
      have hr2 := hr1.trans (SegMem.gLogBelow_ranges s1 f maxCells)
      have r2 : Room E (s1.gLogBelow f maxCells).2 1 1 := r1.uses (k := 0) (j := 0) (gLogBelow_uses s1 f _)
      generalize hq : s1.gLogBelow f maxCells = q at E2 hrw how hr2 r2
      obtain ⟨o2, s2⟩ := q
      have A2 := A1.glog H hs2 hra2 hOn2 hFr2 hlk2 hro2 hnew2 E2 (fun p h ↦ h) (by simp [GLog.jumpF])
        hrw how
      refine (hMF _ _ H hr2 r2 A2).monoR fun st h ↦ h.elim (fun ⟨h1, hE⟩ ↦ .inr (.inl ⟨h1, .notAGPower f,
        ?_, hE⟩)) fun h ↦ .inr (.inr h)
      rw [takenE_eq, gLogThen_some hg1, gLogThen_none hnone2]
    · exact .done _ (.inr (.inr hst))
  · -- `d` has no logarithm below the program's length
    dsimp only at hpc2 E1
    subst hpc2
    change (s.gLogBelow d plan.prog.size).1 = none at hnone1
    -- The machine after the miss, generalized: the kernel would evaluate `.2`.
    change GLogEnd _ _ (s.gLogBelow d plan.prog.size).2 m2 at E1
    have hrw := gLogBelow_rows s d plan.prog.size
    have how := gLogBelow_own s d plan.prog.size
    generalize hq : s.gLogBelow d plan.prog.size = q at E1 hrw how hrD rD
    obtain ⟨o1, s1⟩ := q
    have A1 := T.glog H hs hra hOn hFr hlk hro hnew E1 (fun p (h : False) ↦ h.elim) (by simp [GLog.jumpD])
      hrw how
    refine (hMD _ _ H hrD rD A1).monoR fun st h ↦ h.elim (fun ⟨h1, hE⟩ ↦ .inr (.inl ⟨h1, .notAGPower d,
      ?_, hE⟩)) fun h ↦ .inr (.inr h)
    rw [takenE_eq, gLogThen_none hnone1]
  · exact .done _ (.inr (.inr hst))

end

#guard_axioms taken_spec

end ProverX64V3Clmul.Execute.SegWalk.Jump
