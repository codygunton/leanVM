import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Facts
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Values
import ProverAsm.Model.Layout.LayoutOf
import ProverAsm.Model.Table.Chain
import ProverAsm.Heavy

/-!
# The proof is short at the Keccak reduction

`draws_short`: the proof's bytes up to the call of `Witness::prove` are less than `2 ^ 31`, for each honest run: the sizes, the commitment and its value before the bus (`start_short`), the bus (`short_bus`), at most five scalars for
each of the at most 30 rounds of the table sumcheck, and a value for each column of the six tables. `KeccakCall.proof` asks it.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open ProverAsm.Statement.Bus ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Contract.Bus
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

theorem log2Ceil_small {n : Nat} (h : n ≤ 2 ^ 30) : log2Ceil n ≤ 30 := ProverAsm.Model.Hints.log2Ceil_le h

private theorem floors_small : ∀ f ∈ tableLogFloors, f ≤ 30 := by decide

private theorem pushes_few : (tables.map fun t ↦ t.flushes.push.length).sum ≤ 64 := by decide +kernel

private theorem widths_small : ∀ t < 6, (tables.getD t default).width ≤ 2 ^ 10 := by decide +kernel

/-- **The layout's sizes**: no table is taller than `2 ^ 30`, and the bus's trees have at most 37 levels. -/
theorem layout_small {bytecode : List K} {m : Nat} {rows : List Nat} {L : Layout} (h : buildLayout bytecode m rows = some L) : (∀ x ∈ L.tableLogHeights, x ≤ 30) ∧ busDepth L ≤ 37 := by
  obtain ⟨h1, h2, -⟩ := ProverAsm.Model.Orch.buildLayout_bounds h
  obtain ⟨-, e2, e3, e4, -⟩ := ProverAsm.Model.Layout.buildLayout_some h
  have hb : L.logBytecode ≤ 30 := by
    unfold buildLayout at h
    split at h
    · cases h
    · split at h
      · rename_i hc
        cases h
        exact hc.2.2.2.2.1
      · cases h
  have hh : ∀ x ∈ L.tableLogHeights, x ≤ 30 := fun x hx ↦ by
    rw [e3] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_zipWith]
    exact Nat.max_le.mpr ⟨log2Ceil_small (h2 _ (List.getElem_mem _)), floors_small _ (List.getElem_mem _)⟩
  have ep : L.push = (List.zip tables (List.zip L.tableLogHeights rows)).flatMap fun (t, h, n) ↦ t.flushes.push.map fun c ↦ ⟨h, n, c, t.opcode⟩ := congrArg Prod.fst e4.symm
  refine ⟨hh, depth_le_of (by rw [e2]; exact h1) hb (fun b hb ↦ ?_) ?_⟩
  · rw [ep] at hb
    obtain ⟨⟨t, x, n⟩, hm, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hb
    exact hh x (List.of_mem_zip (List.of_mem_zip hm).2).1
  · have key : ∀ (ts : List LeanVM.Protocol.Verifier.Table) (zs : List (Nat × Nat)), ((List.zip ts zs).flatMap fun (t, h, n) ↦ t.flushes.push.map fun c ↦ (⟨h, n, c, t.opcode⟩ : BusBlock)).length ≤ (ts.map fun t ↦ t.flushes.push.length).sum := by
      intro ts
      induction ts with
      | nil => intro _; simp
      | cons t ts ih =>
        intro zs
        cases zs with
        | nil => simp
        | cons z zs =>
          rw [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.length_map, List.map_cons, List.sum_cons]
          exact Nat.add_le_add_left (ih zs) _
    rw [ep]
    exact (key _ _).trans pushes_few

/-- What the table sumcheck sends: at most five scalars a round, and the values that it returns. -/
theorem tableSumcheck_sent {zeta : List E} {ts : List TableInputData} {sp sp' : Sponge} {y : List E × List E} {bytes : List UInt8} {n : Nat} (hn : (ts.map (·.tau)).foldl max 0 ≤ n)
    (h : transcriptRun (tableSumcheckA zeta ts) sp = some (y, sp', bytes)) : bytes.length ≤ 24 * (5 * n + y.2.length) := by
  unfold tableSumcheckA at h
  rw [transcriptRun_bind] at h
  obtain ⟨⟨r, s1, b1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z, s2, b2⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨rfl, rfl, rfl⟩ : z = y ∧ s2 = sp' ∧ b1 ++ b2 = bytes := by simpa using h4
  rw [transcriptRun_bind] at h3
  obtain ⟨⟨u, s3, b3⟩, h5, h6⟩ := Option.bind_eq_some_iff.mp h3
  have h6 : (r.1.reverse, tableEvals r.2) = z ∧ s3 = s2 ∧ b3 = b2 := by simpa [transcriptRun] using h6
  obtain ⟨rfl, rfl, rfl⟩ := h6
  have hdeg : ProverAsm.Model.Table.Deg2 (ts.map busFormTerms).toArray := fun t _ term hm ↦ by
    have hb : ∀ y, ∀ x ∈ busFormTerms y, x.1.length ≤ 2 := fun y x hx ↦ by
      simp only [busFormTerms, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hx
      rcases hx with rfl | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at hm
    cases hg : ts[t]? with
    | none => rw [hg] at hm; exact absurd hm List.not_mem_nil
    | some y => rw [hg] at hm; exact hb y term hm
  have l1 : b1.length ≤ 24 * (5 * ((ts.map (·.tau)).foldl max 0)) := by
    have := (short_sumcheck (c := 5) (fun _ _ ↦ True) (fun mode st ↦ (wire_length mode _).trans (Nat.succ_le_succ (Nat.le_of_eq (ProverAsm.Model.Table.length_tableRound _ _ _ _ hdeg st)))) (fun _ _ _ _ ↦ trivial) _ _ trivial _ _ _ _ (by unfold tableRounds at h1; exact h1)).1
    rwa [List.length_replicate] at this
  have l2 : b3.length ≤ 24 * (tableEvals r.2).length := (short_list _ _ _ _ _ h5).1
  rw [List.length_append]
  show _ ≤ 24 * (5 * n + (tableEvals r.2).length)
  omega

/-- **The proof is short at the call of the Keccak reduction.** -/
theorem draws_short {x : ProverAsm.Statement.Input} {v : Rows.LateVals} {r : E} {o : ProverAsm.Model.Orch.OutputClaim} {sp : Sponge} {bytes : List UInt8} (h : Rows.DrawsRun x v r o sp bytes) :
    (v.ps.proof ++ bytes).length < 2 ^ 31 := by
  obtain ⟨sp1, ⟨hs, -, ⟨hL, -⟩, ht, hr⟩, -⟩ := h
  have h0 := start_short hs
  obtain ⟨⟨t, -, hW⟩, -⟩ := hs
  have hlay := ProverAsm.Model.Orch.witness_buildLayout hW
  obtain ⟨hh, hd⟩ := layout_small hlay
  rw [← hL] at hh hd
  have hB : ∃ hs rs, busBlocks hs rs = (v.a.L.push, v.a.L.pull, v.a.L.count) := ⟨_, _, by rw [hL]; exact (ProverAsm.Model.Layout.buildLayout_some hlay).2.2.2.1⟩
  -- The six tables.
  have key : ∀ y ∈ v.ts, y.tau ≤ 30 ∧ y.cols.length ≤ 2 ^ 10 := fun y hy ↦ by
    have hm : toInput y ∈ busInputs v.a v.s v.xi := ht ▸ List.mem_map_of_mem hy
    obtain ⟨t, h6, e⟩ := List.mem_map.1 hm
    have h1 : y.tau = v.a.L.tableLogHeights.getD t 0 := (congrArg (·.tau) e).symm
    have h2 : y.cols.length = ((v.a.colsA.toList.drop (globalColumnBases.getD t 0)).take (tables.getD t default).width).length := (List.length_map _).symm.trans (congrArg (fun z ↦ z.cols.length) e).symm
    have h3 := widths_small t (List.mem_range.1 h6)
    refine ⟨?_, by rw [h2, List.length_take]; omega⟩
    rw [h1, List.getD_eq_getElem?_getD]
    cases hg : v.a.L.tableLogHeights[t]? with
    | none => exact Nat.zero_le _
    | some z => exact hh z (List.mem_of_getElem? hg)
  have h6 : v.ts.length = 6 := by
    have := congrArg List.length ht
    rw [List.length_map] at this
    rw [this]
    unfold busInputs ProverAsm.Model.Table.tableInputs
    simp
  have hmax : ∀ (l : List Nat) (b : Nat), b ≤ 30 → (∀ y ∈ l, y ≤ 30) → l.foldl max b ≤ 30 := fun l ↦ by
    induction l with
    | nil => intro b hb _; exact hb
    | cons y l ih => intro b hb h; exact ih _ (Nat.max_le.mpr ⟨hb, h y (.head _)⟩) fun z hz ↦ h z (.tail _ hz)
  have hevals : ∀ l : List TableInputData, (∀ y ∈ l, y.cols.length ≤ 2 ^ 10) → (l.flatMap fun t ↦ (tableClaim v.chi t).2).length ≤ l.length * 2 ^ 10 := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons y l ih =>
      intro h
      have h1 := ih fun z hz ↦ h z (.tail _ hz)
      have h2 := h y (.head _)
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have h3 : (tableClaim v.chi y).2.length = y.cols.length := List.length_map _
      omega
  rw [transcriptRun_bind] at hr
  obtain ⟨⟨y, s1, b1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨z, s2, b2⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨rfl, rfl, rfl⟩ : z = _ ∧ s2 = sp1 ∧ b1 ++ b2 = bytes := by simpa using h4
  rw [transcriptRun_bind] at h3
  obtain ⟨⟨c, s3, b3⟩, h5, h7⟩ := Option.bind_eq_some_iff.mp h3
  have h7 : (y, c) = ((v.s, v.xi), v.chi, v.ts.flatMap fun t ↦ (tableClaim v.chi t).2) ∧ s3 = s2 ∧ b3 = b2 := by simpa [transcriptRun] using h7
  obtain ⟨e, rfl, rfl⟩ := h7
  have l1 : b1.length ≤ 24 * (2 + (6 * busDepth v.a.L + 12) * busDepth v.a.L + 30 + (0 + 0)) :=
    (((short_bus hB v.a.colsA).bind fun s _ ↦ short_sample.bind (m := 0) (Q' := fun _ ↦ True) fun xi _ ↦ .ret trivial) _ _ _ _ (show transcriptRun ((busAt v.a.L v.a.colsA 3).bind _) _ = _ from h1)).1
  have l2 := tableSumcheck_sent (n := 30) (hmax _ 0 (Nat.zero_le _) fun z hz ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz; exact (key t ht).1) h5
  have e2 : c.2 = v.ts.flatMap fun t ↦ (tableClaim v.chi t).2 := congrArg (·.2.2) e
  have l3 := hevals v.ts fun t ht ↦ (key t ht).2
  have l4 : (6 * busDepth v.a.L + 12) * busDepth v.a.L ≤ 234 * 37 := Nat.mul_le_mul (by omega) hd
  rw [e2] at l2
  rw [h6] at l3
  rw [List.length_append, List.length_append]
  omega

end ProverX64V3Clmul.Shim.ProveJoin.BusTables

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.BusTables.draws_short
