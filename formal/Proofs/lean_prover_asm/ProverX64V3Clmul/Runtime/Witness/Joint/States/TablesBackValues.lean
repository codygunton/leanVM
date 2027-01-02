import ProverX64V3Clmul.Runtime.Witness.Joint.States.TablesValues
import ProverAsm.Model.Table.Chain
import ProverAsm.Heavy

/-!
# The run of the table sumcheck

**`table_run`**: for the witness of the example, the table sumcheck has a run from each sponge. Its value is a point of 9 coordinates and the tables' claims there, and it sends 231 scalars: three in each of 9 rounds, and a value for each column
(`sends_table`).
-/

namespace ProverAsm.Witness.TablesCut

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open ProverAsm.Witness.BusTwo ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Examples

set_option maxRecDepth 100000

/-- The folded tables have `f t` columns each. -/
def Wide (f : Nat → Nat) (st : TableState) : Prop := ∀ t < 6, (st.cols.getD t #[]).size = f t

/-- A table's form has terms of two columns at most. -/
theorem deg2 (ts : List TableInputData) : ProverAsm.Model.Table.Deg2 (ts.map busFormTerms).toArray := fun t _ x hx ↦ by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at hx
  cases h : ts[t]? with
  | none => rw [h] at hx; exact absurd hx List.not_mem_nil
  | some y =>
    rw [h] at hx
    rcases List.mem_append.1 (show x ∈ (([], y.constant) :: (y.coeffs.zipIdx.map fun ci ↦ ([ci.2], ci.1))) ++ y.prods.map fun p ↦ ([p.1, p.2.1], p.2.2) from hx) with hx | hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.zero_le _
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
        exact Nat.le_succ 1
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      exact Nat.le_refl 2

/-- **The scalars that the table sumcheck sends**: three in each round, and the columns' values. -/
theorem sends_table (zeta : List E) (ts : List TableInputData) {f : Nat → Nat} (hf : ∀ t < 6, ((tableColsA ts).getD t #[]).size = f t) :
    Sends (3 * (ts.map (·.tau)).foldl max 0 + ((List.range 6).map f).sum) (tableSumcheckA zeta ts) fun r ↦ r.1.length = (ts.map (·.tau)).foldl max 0 := by
  have ev : ∀ st : TableState, Wide f st → (tableEvals st).length = ((List.range 6).map f).sum := fun st h ↦ by
    unfold tableEvals finalEvals
    rw [List.length_flatMap]
    refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
    rw [List.length_map, Array.length_toList]
    exact h t (List.mem_range.1 ht)
  unfold tableSumcheckA tableRounds
  refine ((sends_sumcheck (c := 3) (fun _ st ↦ Wide f st) (fun m ↦ m = none) (fun n m st _ hm ↦ ?_) (fun n st r h t ht ↦ ?_) (List.replicate ((ts.map (·.tau)).foldl max 0) none) ⟨tableColsA ts, Array.replicate 6 1, (ts.map (·.tau)).foldl max 0⟩ (fun m hm ↦ List.eq_of_mem_replicate hm) hf).bind fun r hr ↦
    ((sends_sendList (tableEvals r.2)).mono (ev _ hr.2) fun _ h ↦ h).bind (m := 0) fun _ _ ↦ .ret (a := (r.1.reverse, tableEvals r.2)) (Q := fun r : List E × List E ↦ r.1.length = (ts.map (·.tau)).foldl max 0) (by rw [List.length_reverse, hr.1, List.length_replicate])).mono (by rw [List.length_replicate]) fun _ h ↦ h
  · rw [hm, wire, List.length_cons, List.length_drop, ProverAsm.Model.Table.length_tableRound _ _ _ _ (deg2 ts)]
  · rw [← h t ht]
    unfold tableFold
    dsimp only
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left ht, Option.getD_some]
    split
    · rw [Array.size_map]
    · rfl

/-- The scalars that the table sumcheck sends here. -/
def tabN : Nat := 24 * (3 * 9 + 204)

section
variable {W : Witness} {a : BalanceArgs} {s : BusState} {xi : E}

theorem heights_max : (List.map (fun t ↦ [0, 0, 0, 0, 0, 9].getD t 0) (List.range 6)).foldl max 0 = 9 ∧ ((List.range 6).map widthOf).sum = 204 := by decide +kernel

/-- The tables' heights. -/
theorem taus_eq (h : Honest W) (hL : a.L = W.layout) : (tablesOf a s xi).map (·.tau) = (List.range 6).map fun t ↦ [0, 0, 0, 0, 0, 9].getD t 0 := by
  rw [tabs_eq, List.map_map]
  refine List.map_congr_left fun t _ ↦ ?_
  show a.L.tableLogHeights.getD t 0 = _
  rw [hL, h.heights]

/-- **The table sumcheck's run.** -/
theorem table_run (h : Honest W) (hL : a.L = W.layout) (hc : a.colsA = W.cols) (hs : s.point.length = busD) {sp : Sponge} (hg : Good sp) : ∃ chi sp' bytes,
    transcriptRun (tableSumcheckA s.point (tablesOf a s xi)) sp = some ((chi, (tablesOf a s xi).flatMap fun t ↦ (tableClaim chi t).2), sp', bytes) ∧ bytes.length = tabN ∧ chi.length = 9 ∧ Good sp' := by
  obtain ⟨⟨⟨chi, ev⟩, sp', b⟩, hr⟩ := runs_table s.point (tablesOf a s xi) sp
  have hmem : ∀ d ∈ tablesOf a s xi, ∃ t < 6, d = tabP a s xi t := fun d hd ↦ by
    rw [tabs_eq] at hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
    exact ⟨t, List.mem_range.1 ht, rfl⟩
  have hmax : ((tablesOf a s xi).map (·.tau)).foldl max 0 = 9 := by rw [taus_eq h hL]; exact heights_max.1
  have hev : ev = (tablesOf a s xi).flatMap fun d ↦ (tableClaim chi d).2 := by
    have h1 := hr
    rw [table_claims _ _ (by rw [tabs_eq, List.length_map, List.length_range]) (fun d hd ↦ ?_) (by rw [hmax, hs]; decide), ProverAsm.Contract.Bus.transcriptRun_bind, hr] at h1
    · exact (congrArg (fun r ↦ r.1.2) (Option.some.inj h1)).symm
    · obtain ⟨t, ht, rfl⟩ := hmem d hd
      obtain ⟨-, -, k1, k2⟩ := tabs_ok (s := s) (xi := xi) h hL hc hs t ht
      exact ⟨k1, k2⟩
  subst hev
  have hf : ∀ t < 6, ((tableColsA (tablesOf a s xi)).getD t #[]).size = widthOf t := fun t ht ↦ by
    have h1 := (tab_col (s := s) (xi := xi) h hc ht).1
    unfold tableColsA
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, tabs_eq, List.map_map, List.getElem?_map, List.getElem?_range ht]
    show (List.toArray _).size = _
    rw [List.size_toArray, List.length_map]
    exact h1
  obtain ⟨k1, k2⟩ := sends_table s.point (tablesOf a s xi) hf _ _ _ _ hr
  rw [hmax, heights_max.2] at k1
  exact ⟨chi, sp', b, hr, k1, k2.trans hmax, good_run _ hg hr⟩

end

end ProverAsm.Witness.TablesCut
