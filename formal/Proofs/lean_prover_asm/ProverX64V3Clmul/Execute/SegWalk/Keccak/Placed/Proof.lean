module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Run
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Frees.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.Run
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the placed write (`PlacedSpec`)

From 6768 (`BaseDone`, `place = some cc`) in the code's order (`Iface.lean`'s table): the cells
(`Cells.cells_ok`) to 7823 (`AtCells`) or, past `MAX_CELLS`, the error exit 10562; the prior words
(`PriorSpec`) to 7929 (`AtPlaced`); the put (`PutSpec`) to 8125 (`AtPut`); the frees
(`Frees.frees_run`) to the row (8143, `RowPre`). The model is `placed_run`: `OutOfMemory` past
`MAX_CELLS`, else the prior words' reads (`getRun`) and the put (`putRun`) of `place_value`'s.

`placed_of`: `PlacedSpec` from the two middle pieces' obligations; `placed_spec`: with them
discharged (`Prior.prior_spec`, `Put.put_spec`), from the code's placement and the callees'
contracts alone.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (segCnt)
open ProverAsm.Model.Trace (readCountsN)

public section

variable [Host] {ρ : RunCfg} {k : Nat}

/-- **The placed write** (6768 to 8143, or its error exit 10562), given the prior words' piece
(K9) and the put's (K10). -/
theorem placed_of {c : OpCtx} {la : BitVec 64} (hp : KOn ρ k c la) {hk : VecHdr}
    {ks : Array KeccakState} (Cl : SegKeccakCallees ρ c.rt c.S) (hPr : PriorSpec ρ k c la hk ks)
    (hPu : PutSpec ρ k c la hk ks) : PlacedSpec ρ k c la hk ks := by
  intro mo tail b8 cap out x flags lanes w s base m hpl P sd B hrm
  obtain ⟨cc, hcc⟩ := Option.isSome_iff_exists.mp hpl
  have hrun := placed_run B.baseLt (keccakF1600 lanes) hcc s
  obtain ⟨q, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcells⟩ := Cells.cells_ok hp Cl P hcc B (hrm.mono (by decide) (by decide))
  refine hcells.bindR fun st hG ↦ ?_
  rcases hG with ⟨hpc, hle, hAC⟩ | ⟨hgt, hE⟩ | hS
  · -- the prior words, the put, the frees
    have hrunE := placedE_run B.baseLt (keccakF1600 q.lanes) hcc hle q.r.s
    have hv : (putV q.w q.base (getRun (outs q.cc q.base) q.r.s).2 (placedFills q.cc q.base q.r.s)
        (placedCells q.cc)) = ⟨q.w.1 ++ readCountsN (outsOf q.base flags) (segCnt q.r.s), q.w.2,
          placedFills q.cc q.base q.r.s⟩ := by
      rw [putV, Prior.segCnt_getRun, outsOf, written_some hcc]
    refine Frees.from_pc (fun d hAC ↦ ?_) hpc hAC
    refine (hPr mo tail b8 cap out x flags q.lanes q.cc q.base q.w q.r.s d P sd hcc hAC (hrm.mono le_rfl (by decide))).bindR
      fun st2 h2 ↦ ?_
    rcases h2 with ⟨hpc2, hAP⟩ | hS
    swap
    · exact .done _ (.inr (.inr hS))
    refine Frees.from_pc (fun d2 hAP ↦ ?_) hpc2 hAP
    have hn := placedCells_le q.cc
    have hr : SegWalk.Room ρ (getRun (outs q.cc q.base) q.r.s).2 1 4 :=
      (hrm.uses (n := 1) (k := 3) (r := 14) (j := 0) ((getRun_uses _ _).mono
        (by rw [List.length_map, List.length_range]; omega) le_rfl)).mono le_rfl (by decide)
    refine (hPu mo tail b8 cap out x flags q.lanes q.cc q.base q.w q.r.s d2 P sd hcc hAP hr).bindR
      fun st3 h3 ↦ ?_
    rcases h3 with ⟨hpc3, hAU⟩ | hS
    swap
    · exact .done _ (.inr (.inr hS))
    refine Frees.from_pc (fun d3 hAU ↦ ?_) hpc3 hAU
    have hrU : SegWalk.Room ρ (putRun ((outs q.cc q.base).zip (placedWords q.lanes q.cc q.base q.r.s)) (getRun (outs q.cc q.base) q.r.s).2) 1 1 := by
      rw [Put.putRun_placed]
      exact (hr.mono le_rfl (by omega : 1 + placedCells q.cc ≤ 4)).uses (n := 1) (k := 0) (r := 1) (j := placedCells q.cc) (wrun_uses _ _ hle)
    exact (Frees.frees_run hp P.readsOff hrU P.toOpPre Cl.budget P.r15 hAU).monoR fun st4 h ↦ h.elim (fun ⟨hpc4, hR⟩ ↦
      .inl ⟨hpc4, _, _, hrunE, hv ▸ hR⟩) fun h ↦ .inr (.inr h)
  · -- past `MAX_CELLS`: the error exit
    have hnle : ¬ (q.base + placedCells q.cc ≤ maxCells) := Nat.not_le.mpr hgt
    simp only [hnle, ↓reduceIte] at hrun
    exact .done _ (.inr (.inl ⟨_, hrun, hE⟩))
  · exact .done _ (.inr (.inr hS))

/-- **The placed write** (`PlacedSpec`, 6768 to 8143, or its error exit 10562). -/
theorem placed_spec {c : OpCtx} {la : BitVec 64} (hp : KOn ρ k c la) {hk : VecHdr}
    {ks : Array KeccakState} (Cl : SegKeccakCallees ρ c.rt c.S) : PlacedSpec ρ k c la hk ks :=
  placed_of hp Cl (Prior.prior_spec hp Cl.over Cl.event Cl.placeValue) (Put.put_spec hp Cl)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.placed_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed
