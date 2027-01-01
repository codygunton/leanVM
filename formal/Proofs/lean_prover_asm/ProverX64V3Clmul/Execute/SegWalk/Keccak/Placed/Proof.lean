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
open ProverAsm.Model.Execute (maxCells keccakWriteE)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (readCountsN)

public section

variable [Host] {ρ : RunCfg} {k : Nat}

/-- **The frees** (8125 to the row, 8143). -/
theorem put_row {c : OpCtx} {la : BitVec 64} (hp : KOn ρ k c la) {hk : VecHdr} {ks : Array KeccakState} (Cl : SegKeccakCallees ρ c.rt c.S) {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {lanes : KeccakState} {cc : Fin 8} {base : Nat} {v : RowV} {s : SegMem GPow}
    (P : Pre c mo tail b8 cap out x flags la hk ks) (hle : base + placedCells cc ≤ maxCells) (hr : SegWalk.Room ρ (getRun (outs cc base) s).2 1 4) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 8125))
    (hA : AtPut c la hk ks lanes cc v (putRun ((outs cc base).zip (placedWords lanes cc base s)) (getRun (outs cc base) s).2) st.data) :
    Eventually ρ.tr (fun st ↦ (st.pc = Host.addrOf (k + 8143) ∧
      RowPre c la hk ks lanes v (putRun ((outs cc base).zip (placedWords lanes cc base s)) (getRun (outs cc base) s).2) st.data) ∨ ρ.Stp st) st := by
  refine Frees.from_pc (fun d3 hAU ↦ ?_) hpc hA
  have hn := placedCells_le cc
  have hrU : SegWalk.Room ρ (putRun ((outs cc base).zip (placedWords lanes cc base s)) (getRun (outs cc base) s).2) 1 1 := by
    rw [Put.putRun_placed]
    exact (hr.mono le_rfl (by omega : 1 + placedCells cc ≤ 4)).uses (n := 1) (k := 0) (r := 1) (j := placedCells cc) (wrun_uses _ _ hle)
  exact Frees.frees_run hp P.readsOff hrU P.toOpPre Cl.budget P.r15 hAU

/-- **The output's cells** (6768 to 7823), all below `MAX_CELLS`. -/
theorem placed_cells {c : OpCtx} {la : BitVec 64} (hp : KOn ρ k c la) {hk : VecHdr} {ks : Array KeccakState} (Cl : SegKeccakCallees ρ c.rt c.S) {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {lanes : KeccakState} {w : List Nat × UInt64} {s : SegMem GPow} {base : Nat} {m : MachineData} {cc : Fin 8}
    (P : Pre c mo tail b8 cap out x flags la hk ks) (hcc : flags.place = some cc) (B : BaseDone c la hk ks lanes out w s base m) (hle : base + placedCells cc ≤ maxCells)
    (hrm : SegWalk.Room ρ s 1 1) :
    Eventually ρ.tr (fun st ↦ (st.pc = Host.addrOf (k + 7823) ∧ AtCells c la hk ks lanes cc base w s st.data) ∨ ρ.Stp st) ⟨m, Host.addrOf (k + 6768)⟩ := by
  obtain ⟨q, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcells⟩ := Cells.cells_ok hp Cl P hcc B hrm
  refine hcells.monoR fun st hG ↦ ?_
  rcases hG with ⟨hpc, -, hAC⟩ | ⟨hgt, -⟩ | hS
  · exact .inl ⟨hpc, hAC⟩
  · exact absurd hle (Nat.not_le.mpr hgt)
  · exact .inr hS

/-- **From the first counted write to the row** (7965 to 8143): the put, the frees; the row's words, the model's write. -/
theorem placed_tail {c : OpCtx} {la : BitVec 64} (hp : KOn ρ k c la) {hk : VecHdr} {ks : Array KeccakState} (Cl : SegKeccakCallees ρ c.rt c.S) {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {lanes : KeccakState} {w : List Nat × UInt64} {s : SegMem GPow} {base : Nat} {cc : Fin 8}
    (P : Pre c mo tail b8 cap out x flags la hk ks) (sd : Side c) (hcc : flags.place = some cc) (hb : base < maxCells) (hle : base + placedCells cc ≤ maxCells)
    (hwl : w.1.length = 17) (hfit : ProverX64V3Clmul.Execute.SegWalk.CountsFit 1 s) (hnb : s.seg.nbump + 13 < 2 ^ 8) (hrm : SegWalk.Room ρ s 4 14) {st : MachineState}
    (hH : Put.PutAt k c la hk ks lanes cc base w s 0 st) :
    Eventually ρ.tr (fun st ↦ (st.pc = Host.addrOf (k + 8143) ∧ ∃ s', keccakWriteE base flags (keccakF1600 lanes) s = .ok (placedFills cc base s, s') ∧
      RowPre c la hk ks lanes ⟨w.1 ++ readCountsN (outsOf base flags) (segCnt s), w.2, placedFills cc base s⟩ s' st.data) ∨ ρ.Stp st) st := by
  have hn := placedCells_le cc
  have hr : SegWalk.Room ρ (getRun (outs cc base) s).2 1 4 :=
    (hrm.uses (n := 1) (k := 3) (r := 14) (j := 0) ((getRun_uses _ _).mono (by rw [List.length_map, List.length_range]; omega) le_rfl)).mono le_rfl (by decide)
  have room : Placed.Room (getRun (outs cc base) s).2 := ⟨(Prior.getRun_keeps _ _).fit hfit, by rw [(Prior.getRun_keeps _ _).nbump]; exact hnb⟩
  have hv : (putV w base (getRun (outs cc base) s).2 (placedFills cc base s) (placedCells cc)) =
      ⟨w.1 ++ readCountsN (outsOf base flags) (segCnt s), w.2, placedFills cc base s⟩ := by
    rw [putV, Prior.segCnt_getRun, outsOf, written_some hcc]
  refine (Put.put_loop hp Cl P sd room hwl hr hH).bindR fun st3 h3 ↦ ?_
  rcases h3 with ⟨hpc3, hAU⟩ | hS
  · exact (put_row hp Cl P hle hr hpc3 hAU).monoR fun st4 h ↦ h.imp_left fun ⟨hpc4, hR⟩ ↦
      ⟨hpc4, _, placedE_run hb (keccakF1600 lanes) hcc hle s, hv ▸ hR⟩
  · exact .done _ (.inr hS)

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
    exact (put_row hp Cl P hle hr hpc3 hAU).monoR fun st4 h ↦ h.elim (fun ⟨hpc4, hR⟩ ↦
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
