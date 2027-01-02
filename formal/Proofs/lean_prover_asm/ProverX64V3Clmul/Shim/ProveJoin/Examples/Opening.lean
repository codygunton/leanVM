import ProverX64V3Clmul.Shim.ProveJoin.Examples.Script
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Values
import ProverX64V3Clmul.Shim.ProveJoin.Rows.ToOpening
import ProverAsm.Model.Witness.Columns.Equiv
import ProverAsm.Contract.Prove.CommitSizes
import ProverAsm.Contract.Prove.RunRows
import ProverAsm.Heavy

/-!
# The values at the opening exist for each honest run

**`openingValues_exist`**: an input whose execution has a witness has values that meet `OpeningValues` together: the run from the bus to the opening, and the arguments of the opening's call. So the premises of `OpeningAccepted` (C11.08) and of
`RunIsProof` (C11.10) do not contradict each other.

The values are the specification's own terms and are not evaluated. They are values alone: no memory, no thread and no address. The addresses in the arguments are zero, as the two texts do not read them.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Examples

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Whir (PcsOpenArgs)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open ProverAsm.Contract.Bus.TableInputs (tableForm)
open Rows BusTables

/-! ## The stack -/

theorem cut_build {bytecode : List K} {κ : Nat} (img : MemoryImage κ) {acc : LeanVM.Prover.Rows} {L : Layout} (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hm : acc.mem.size = 2 ^ κ) (hb : acc.bc.size = 2 ^ L.logBytecode) :
    ∃ q : List K, ProverAsm.Model.OrchA.StackCut q.toArray (buildWitness img acc L).stack L.stackLog ∧ q.length / 2 ^ (L.stackLog - 6) = L.stackLanes := by
  obtain ⟨-, -, h64⟩ := ProverAsm.Contract.Prove.stack_bounds hL
  obtain ⟨h1, -, -, -, hpl, hlog, h6, hP, hlanes⟩ := ProverAsm.Model.Witness.Columns.layout_facts hL
  subst h1
  obtain ⟨b1, b2⟩ := ProverAsm.Model.Witness.Columns.committed_bounds _ _ h6 hP
  rw [← hlanes, Nat.shiftLeft_eq] at b1 b2
  obtain ⟨hs, -, hz⟩ := ProverAsm.Model.Witness.Columns.stackArray_colsOf acc L hpl hlog hm hb img
  have e : (buildWitness img acc L).stack = stackArray L (colsOf img acc L.tableLogHeights) := rfl
  rw [e]
  generalize stackArray L (colsOf img acc L.tableLogHeights) = s at hs hz ⊢
  have hl : (s.toList.take (L.stackLanes * 2 ^ (L.stackLog - 6))).length = L.stackLanes * 2 ^ (L.stackLog - 6) := by
    rw [List.length_take, Array.length_toList, hs]
    exact Nat.min_eq_left b2
  refine ⟨s.toList.take (L.stackLanes * 2 ^ (L.stackLog - 6)), ⟨L.stackLanes, h64, by rw [List.size_toArray]; exact hl, fun i ↦ ?_⟩, by rw [hl]; exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)⟩
  by_cases hi : i < L.stackLanes * 2 ^ (L.stackLog - 6)
  · simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_take, hi, ↓reduceIte, Array.getElem?_toList]
  · rw [hz i (by omega)]
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_take, hi, ↓reduceIte, Option.getD_none]

/-- **A witness's stack is cut at its layout's lanes.** -/
theorem cut_witness {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {W : Witness} (hW : witness? prog input t = some W) :
    ∃ q : List K, ProverAsm.Model.OrchA.StackCut q.toArray W.stack W.layout.stackLog ∧ q.length / 2 ^ (W.layout.stackLog - 6) = W.layout.stackLanes := by
  unfold witness? at hW
  split_ifs at hW
  dsimp only at hW
  split at hW
  · split_ifs at hW
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hW
    obtain ⟨h1, h2⟩ := ProverAsm.Model.Witness.Columns.rowsOf_sizes (LeanVM.Extraction.powIndex t.logMemorySize) t.memory prog.logSize (by assumption)
    exact cut_build t.memory hL h1 (by rw [ProverAsm.Model.Witness.Columns.logBytecode_eq hL]; exact h2)
  · cases hW

/-! ## The six tables -/

/-- The six inputs of the table sumcheck, as data. -/
def tablesOf (a : BalanceArgs) (s : BusState) (xi : E) : List TableInputData :=
  (List.range 6).map fun t ↦
    ⟨a.L.tableLogHeights.getD t 0, ((a.colsA.toList.drop (globalColumnBases.getD t 0)).take (widthOf t)).map Array.toList, (inputForm a s xi t).coeffs.toList, (inputForm a s xi t).prods, (inputForm a s xi t).constant⟩

theorem foldl_max_le {n : Nat} : ∀ (l : List Nat) (b : Nat), b ≤ n → (∀ x ∈ l, x ≤ n) → l.foldl max b ≤ n
  | [], _, hb, _ => hb
  | x :: l, _, hb, h => foldl_max_le l _ (Nat.max_le.2 ⟨hb, h x List.mem_cons_self⟩) fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

theorem length_flatMap_zip {α β γ : Type} (f : α × β → List γ) (g : β → Nat) (h : ∀ p, (f p).length = g p.2) : ∀ (as : List α) (bs : List β), ((as.zip bs).flatMap f).length ≤ (bs.map g).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by
    have := length_flatMap_zip f g h as bs
    rw [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, h]
    exact Nat.add_le_add_left this _

/-- The opening has at most 212 claims: 5 of the bus, one for each column of a table, and 3 of the public input. -/
theorem claims_few {x : ProverAsm.Statement.Input} {v : LateVals} (ht : v.ts = tablesOf v.a v.s v.xi) (r : E) : (openingClaims x v r).length < maxStackedClaims := by
  have h1 : v.busClaims.length = 5 := rfl
  have h3 : (ProverAsm.Model.Orch.publicClaimsAt v.W.layout (LeanVM.publicInputDigest x.input) r).length = 3 := rfl
  have h2 : (tableColumnClaims v.evals).length ≤ 204 := by
    refine (length_flatMap_zip _ (fun e ↦ e.2.length) (fun p ↦ by obtain ⟨b, p, vs⟩ := p; simp) globalColumnBases v.evals).trans ?_
    have e : (v.evals.map fun e ↦ e.2.length) = (List.range 6).map fun t ↦ (((v.a.colsA.toList.drop (globalColumnBases.getD t 0)).take (widthOf t))).length := by
      unfold LateVals.evals
      rw [ht, tablesOf]
      simp only [List.map_map, Function.comp_def, tableClaim, List.length_map]
    rw [e]
    have hs : ∀ l : List Nat, (l.map fun t ↦ (((v.a.colsA.toList.drop (globalColumnBases.getD t 0)).take (widthOf t))).length).sum ≤ (l.map widthOf).sum := fun l ↦ by
      induction l with
      | nil => exact Nat.le_refl _
      | cons t l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (List.length_take_le _ _) ih
    exact (hs _).trans (by decide +kernel)
  unfold openingClaims
  rw [List.length_map]
  refine Nat.lt_of_le_of_lt (List.length_filter_le _ _) ?_
  rw [List.length_append, List.length_append, h1, h3]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left h2 _) _) (by decide)

/-! ## The values -/

/-- **The values at the opening exist** for each input whose execution has a witness. -/
theorem openingValues_exist {x : ProverAsm.Statement.Input} {t : Execution x.prog} {W : Witness} (ht : x.execution = .ok t) (hW : witness? x.prog x.input t = some W) :
    ∃ v e o op sp bytes a, v.W = W ∧ OpeningValues x v e o op sp bytes a := by
  -- where the bus starts
  obtain ⟨z, ps, ho, -⟩ := opened_spec (π := keccakF1600) (α := Unit) (β := Unit) W x.rho 0 (W.layout.stackLog - 6 + x.rho) 0
    (.new keccakF1600 (fiatShamirIv (LeanVM.bytecodeWords x.prog)) (LeanVM.publicInputDigest x.input)) (fun _ _ ↦ .fail) (fun _ ↦ .ret ())
  obtain ⟨sp0, hsp⟩ := opened_holds ho
  have start : BusStart x W (z, mleK W.stack z) ps := ⟨⟨t, ht, hW⟩, ho⟩
  -- the bus
  let a0 : BalanceArgs := ⟨W.layout, W.cols.toList.map Array.toList, [], fun _ ↦ False, ⟨sp0, [], [], ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩⟩⟩
  have hc : a0.colsA = W.cols := by simp [BalanceArgs.colsA, a0, Function.comp_def]
  obtain ⟨⟨s, sp1, b1⟩, hr1⟩ := runs_bus a0.L a0.colsA sp0
  have hr2 := tableStart_run hr1
  generalize ProverAsm.Statement.Transcript.sampled sp1 = y at hr2
  obtain ⟨xi, sp2⟩ := y
  -- the tables
  have hB := ProverAsm.Model.Layout.buildLayout_some (ProverAsm.Model.Orch.witness_buildLayout hW)
  have hlen : s.point.length = busDepth a0.L := point_length hr1
  have hblk : ∃ hs rs, busBlocks hs rs = (a0.L.push, a0.L.pull, a0.L.count) := ⟨_, _, hB.2.2.2.1⟩
  have hH : W.layout.tableLogHeights.length = 6 := (ProverAsm.Model.OrchA.buildLayout_placements (ProverAsm.Model.Orch.witness_buildLayout hW)).2
  have hcols := honest_cols hW
  have tb : ∀ n < 6, ProverAsm.Model.OrchA.BusFollows.Wd (widthOf n) (inputForm a0 s xi n) := fun n hn ↦ (sumUp_width xi hblk hlen hn 2 (Nat.le_refl 2)).1
  have hsh : ∀ d ∈ tablesOf a0 s xi, (∀ c ∈ d.cols, c.length = 2 ^ d.tau) ∧ ∀ p ∈ d.prods, p.1 < d.coeffs.length ∧ p.2.1 < d.coeffs.length := fun d hd ↦ by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hd
    have hn := List.mem_range.1 hn
    refine ⟨fun c hc' ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨c', hm, rfl⟩ := List.mem_map.1 hc'
      have hm : c' ∈ (W.cols.toList.drop (globalColumnBases.getD n 0)).take (widthOf n) := by
        rw [← hc]
        exact hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      have hi' : i < widthOf n := by rw [List.length_take] at hi; omega
      have hj : globalColumnBases.getD n 0 + i < W.cols.size := by rw [List.length_take, List.length_drop, Array.length_toList] at hi; omega
      have := (hcols n hn).2 i hi'
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some] at this
      rw [List.getElem_take, List.getElem_drop, Array.getElem_toList, Array.length_toList]
      exact this
    · rw [Array.length_toList, (tb n hn).1]
      exact (tb n hn).2 p hp
  have hzeta : ((tablesOf a0 s xi).map (·.tau)).foldl max 0 ≤ s.point.length := by
    refine foldl_max_le _ _ (Nat.zero_le _) fun h hh ↦ ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hh
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hd
    rw [hlen]
    exact (heights_le hH (hB.1.trans rfl) hB.2.2.2.1 (List.mem_range.1 hn)).1
  have hin : (tablesOf a0 s xi).map ProverAsm.Contract.Bus.toInput = busInputs a0 s xi := by
    rw [busInputs_eq xi hblk hlen, tablesOf, List.map_map]
    refine List.map_congr_left fun n _ ↦ ?_
    simp [ProverAsm.Contract.Bus.toInput, ProverAsm.Contract.Bus.toForm, tableForm, List.map_map, Function.comp_def]
  obtain ⟨⟨⟨chi, ev⟩, sp3, b3⟩, hr3⟩ := runs_table s.point (tablesOf a0 s xi) sp2
  have hev : ev = (tablesOf a0 s xi).flatMap fun d ↦ (tableClaim chi d).2 := by
    have h := hr3
    rw [table_claims _ _ (by simp [tablesOf]) hsh hzeta, ProverAsm.Contract.Bus.transcriptRun_bind, hr3] at h
    exact (congrArg (fun r ↦ r.1.2) (Option.some.inj h)).symm
  subst hev
  let v : LateVals := ⟨W, (z, mleK W.stack z), ps, sp0, a0, s, xi, chi, tablesOf a0 s xi⟩
  have hT : TablesRun x v sp3 (b1 ++ (b3 ++ [])) := ⟨start, hsp, ⟨rfl, hc⟩, hin, by
    show transcriptRun ((tableStart a0.L a0.colsA).bind _) sp0 = _
    rw [ProverAsm.Contract.Bus.transcriptRun_bind, hr2, Option.bind_some, ProverAsm.Contract.Bus.transcriptRun_bind, hr3]
    rfl⟩
  -- the draws, and the Keccak reduction
  obtain ⟨e, zs, sp4, -, hr4⟩ := draws_exist v.evals sp3
  obtain ⟨⟨op, sp5, b5⟩, hr5⟩ := runs_keccak (ProverAsm.Model.KeccakGkr.Stage.stageWitness (keccakSteps W) (keccakColumn W) fun _ ↦ 0) (keccakColumn W)
    (ProverAsm.Model.KeccakGkr.Stage.toGkrOutputClaim (outputAt zs v.evals)) sp4
  -- the arguments of the opening
  obtain ⟨q, hq, hl⟩ := cut_witness hW
  let a : PcsOpenArgs := ⟨0, sp5, ps.proof ++ ((b1 ++ (b3 ++ [])) ++ b5), [], ⟨(0, 0), (0, 0), []⟩, 0, ⟨0, 0, 0⟩, W.layout.stackLog, x.rho, 0, z, mleK W.stack z, 0, 0, q, 0, [], openingClaims x v e, 0, ⟨0, 0, 0⟩, W.layout, op.point, op.slices, []⟩
  exact ⟨v, e, outputAt zs v.evals, op, sp5, _, a, rfl, ⟨sp4, _, b5, ⟨sp3, hT, hr4⟩, hr5, rfl⟩, hq, ⟨rfl, rfl, rfl⟩, hl.symm, rfl, ⟨rfl, claims_few rfl e⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

#guard_axioms claims_few
#guard_axioms cut_witness
#guard_axioms openingValues_exist

end ProverX64V3Clmul.Shim.ProveJoin.Examples
