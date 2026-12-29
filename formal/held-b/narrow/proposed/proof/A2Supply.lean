import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.X64.Budget
import ProverAsm.Runtime.X64.RustAlloc
import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Reserve
import ProverX64V3Clmul.Execute.SegRun.Args.Spec
import ProverX64V3Clmul.Execute.SegRun.Own.Abort
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Iter
import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Extend
import ProverX64V3Clmul.Execute.Wave0.Execution
import ProverX64V3Clmul.Hints.OfLib
import ProverX64V3Clmul.Runtime.GrowOneAborts
import ProverX64V3Clmul.Runtime.HoleLib

/-!
# P.06, clause 3: the checked iterations' callees from the clause's own premises (x86-64)

`a2Lib_of_clause`: `A2Lib` (1123 to 1873) from `RuntimeContracts`, `PinnedCalleePlacement fns workerCode`, `DfKept` and the clause's bound of the
stack. `gpowNew_of_clause`: `GPow::new` from the same. Each callee's only stop is a failed allocation.
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2 (A2Lib)
open ProverX64V3Clmul.Hints (ClosurePlaced extend_of_lib gpowNew_of_lib gpowNewFrame gpowNewLabel GPowNewPre GPowNewPost)

variable [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off S : Nat} {tls cell : BitVec 64}

/-- **`GPow::extend` as a call on the `Mem`, the hole left alone.** -/
theorem extend_of_libs (hL : LibSpecs rt libcStack) (P : ClosurePlaced) (hS : libcStack + 272 ≤ S) : WalkMem.MemExtendHoleSpec rt S := by
  refine WalkMem.memExtendHole_of_holed fun H hH ↦ ?_
  obtain ⟨Sx, rfl⟩ : ∃ Sx, S = Sx + ProverX64V3Clmul.Hints.extendFrame := ⟨S - 112, by show S = S - 112 + 112; omega⟩
  have hS' : libcStack + 272 ≤ Sx + 112 := hS
  exact WalkMem.E2.Callee.memExtend_abort (extend_of_lib P (hL.holed hH) (by omega) (by omega))

/-- The clause's placement, for one of the worker's functions. -/
theorem placed_of (h : PinnedCalleePlacement fns workerCode) {b : List Directive} (hb : b ∈ workerCode) : ∃ k, NativeRustcX64.Placed b k := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (h.1 hb)
  exact h.2 g hg

/-- The g-power table's functions. -/
theorem closurePlaced_of (h : PinnedCalleePlacement fns workerCode) : ClosurePlaced := by
  constructor <;> exact placed_of h (by simp only [workerCode, walkCode, List.mem_append, List.mem_cons, true_or, or_true])

theorem libs_of (hRC : RuntimeContracts rt libcStack workerStack tls cell off) : LibSpecs rt libcStack := by
  obtain ⟨hcp, hmv, hms, -, hma, hca, hre, -, hfr, -⟩ := contracts_up hRC.1 (le_refl libcStack)
  exact ⟨hma, hca, hre, hfr, hcp, hmv, hms⟩

/-- **`GPow::new`** as `segments::run` calls it (`GPowNewSpecA`), from clause 3's premises. -/
theorem gpowNew_of_clause {c : SegRun.Top.Ctx} (hRC : RuntimeContracts rt libcStack workerStack tls cell off)
    (h : PinnedCalleePlacement fns workerCode) (hrt : c.rt = rt) (hS : libcStack + 3344 ≤ c.S) (σ : RtState) :
    ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! gpowNewLabel)
      (fun m ↦ GPowNewPre c.rt (c.S + WalkMem.walkFrame - gpowNewFrame) σ m ∧ (reg m .rsi).toNat < ProverAsm.Model.Execute.maxIndex)
      (GPowNewPost c.rt (c.S + WalkMem.walkFrame - gpowNewFrame) σ) := by
  subst hrt
  have hf : gpowNewFrame ≤ 2688 := by decide
  exact gpowNew_of_lib (closurePlaced_of h) (libs_of hRC) (by show _ ≤ c.S + 2688 - gpowNewFrame; omega)
    (by show _ ≤ c.S + 2688 - gpowNewFrame; omega) σ

/-- **The callees of the checked iterations**, from clause 3's premises. -/
theorem a2Lib_of_clause {c : SegRun.Top.Ctx} (hRC : RuntimeContracts rt libcStack workerStack tls cell off)
    (h : PinnedCalleePlacement fns workerCode) (hdf : DfKept) (hrt : c.rt = rt) (hS : libcStack + 3344 ≤ c.S) : A2Lib c := by
  have P : ∀ {b : List Directive}, b ∈ workerCode → ∃ k, NativeRustcX64.Placed b k := placed_of h
  obtain ⟨_, hown⟩ := P (b := PredictionOwn.code) (by simp only [workerCode, List.mem_append, List.mem_cons, true_or, or_true])
  obtain ⟨_, hargs⟩ := P (b := PredictionArgs.code) (by simp only [workerCode, walkCode, mergeCode, List.mem_append, List.mem_cons, true_or, or_true])
  obtain ⟨_, hseeds⟩ := P (b := ExecuteCellClosure0.code) (by
    simp only [workerCode, walkCode, mergeCode, List.mem_append, List.mem_cons, true_or, or_true])
  obtain ⟨_, hfc⟩ := P (b := Std.AllocGlobal.code) (by simp only [workerCode, walkCode, mergeCode, List.mem_append, List.mem_cons, true_or, or_true])
  obtain ⟨_, hra⟩ := P (b := Isa.RustcRustAlloc.code) (by simp only [workerCode, walkCode, mergeCode, List.mem_append, List.mem_cons, true_or, or_true])
  obtain ⟨_, hcell⟩ := P (b := ExecuteCellGrowOne.code) (by simp only [workerCode, walkCode, mergeCode, List.mem_append, List.mem_cons, true_or, or_true])
  obtain ⟨_, hfg⟩ := P (b := Runtime.FinishGrowCore.code) (by
    simp only [workerCode, walkCode, mergeCode, List.mem_append, List.mem_cons, true_or, or_true])
  have hlone := ProverX64V3Clmul.Runtime.loneLib_of_contracts hdf hRC.withBudget.1
  obtain ⟨hcp, hmv, hms, hcmp, hma, hca, hre, hpm, hfr, -⟩ := contracts_up hRC.1 (le_refl libcStack)
  subst hrt
  refine ⟨?_, ?_, .of_kept hdf (hcmp.up ?_), RustAlloc.rust_alloc_spec hra (hma.up ?_) hpm ?_, hca.up ?_,
    ProverX64V3Clmul.Runtime.cell_abort hcell hfg hma hre ?_, extend_of_libs ⟨hma, hca, hre, hfr, hcp, hmv, hms⟩ (closurePlaced_of h) ?_⟩
  · have hsr : SegRun.Args.SeedsReserveSpec c.rt (c.S + WalkMem.walkFrame - SegRun.Args.argsFrame) :=
      SegRun.Args.Seeds.seedsReserve_spec (rt := c.rt.withBudget libcStack) hseeds hfc hlone (by
        show libcStack + 176 ≤ c.S + 2688 - 224
        omega)
    exact SegRun.Args.args_spec hargs hsr
  · exact fun σ p hc hd ↦ SegRun.Own.own_of_lib hown ⟨hma, hca, hre, hfr, hcp, hmv, hms⟩ (by
      show libcStack ≤ c.S + 2688 - 128
      omega) σ p hc hd
  all_goals omega

end Wave0.Execution

#guard_axioms Wave0.Execution.a2Lib_of_clause
#guard_axioms Wave0.Execution.gpowNew_of_clause
