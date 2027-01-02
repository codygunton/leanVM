import ProverX64V3Clmul.Runtime.Witness.Joint.States.ReductionBack
import ProverAsm.Heavy

/-!
# The values at the call of `pcs::open`, for the cut's state

- `col_size`: a column that is not virtual has a placement in the witness's layout, of the column's own size;
- `claims_sliced`: **each claim of the opening has as many coordinates as its column has variables**, for the bus's claims, the tables' and the public input's;
- `open_pos`: there is a claim;
- `ring_vars`, `ring_off`: `q_keccak` has 15 variables, and its block is in the stack.
-/

namespace ProverAsm.Witness.OpeningCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Bus (tableClaim)
open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open ProverAsm.Witness.BusTwo ProverAsm.Witness.CommitTwo ProverAsm.Witness.BusCut ProverAsm.Witness.TablesCut ProverAsm.Witness.RebuildCut ProverAsm.Witness.SmallInput
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverAsm.Statement.Whir (Sliced pointOf ringBlock)

set_option maxRecDepth 100000

section
variable {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {s : BusState} {xi : E} {chi : List E} {r : E} {o : ProverAsm.Model.Orch.OutputClaim} {sp4 : Sponge} {bytes : List UInt8}

theorem not_spare {c : Nat} (hc : c < 210) (hv : c ∉ keccakVirtualColumns) : ¬ (116 ≤ c ∧ c < 179) := fun h ↦ hv ((spare_kaps c hc).2 h).2

/-- **A column that is not virtual has its own size in the layout.** -/
theorem col_size (h : Honest W) {c : Nat} (hc : c < 210) (hv : c ∉ keccakVirtualColumns) : (W.layout.placement c).variableCount = kaps.getD c 0 := by
  unfold Layout.placement
  rcases hp : W.layout.placements.getD c none with _ | p
  · exact absurd ((spare_iff h hc).1 hp) (not_spare hc hv)
  · exact (place_size h hp).2

theorem kaps_le : ∀ c < 210, kaps.getD c 0 ≤ 16 := by decide +kernel
theorem kaps_bus : ∀ p ∈ [(memory0, 2), (memory1, 2), (memory2, 2), (memoryFinalCounters, 2), (bytecodeFinalCounters, 1)], p.1 < 210 ∧ p.2 = kaps.getD p.1 0 ∧ p.1 ∉ keccakVirtualColumns := by decide +kernel
theorem kaps_tab : ∀ t < 6, ∀ i < widthOf t, kaps.getD (globalColumnBases.getD t 0 + i) 0 = [0, 0, 0, 0, 0, 9].getD t 0 := by decide +kernel
theorem bases_len : globalColumnBases.length = 6 := by decide +kernel
theorem heights_le : ∀ t, [0, 0, 0, 0, 0, 9].getD t 0 ≤ 9 := fun t ↦ by
  rcases Nat.lt_or_ge t 6 with h | h
  · interval_cases t <;> decide
  · rw [List.getD_eq_default _ _ (by simpa using h)]; decide

/-- The sizes of the claims' points. -/
theorem claim_size (V : RVals W z ps sp q s xi chi r o sp4 bytes) {c : ColumnClaim}
    (hc : c ∈ (lateV W z ps sp s xi chi).busClaims ++ tableColumnClaims (lateV W z ps sp s xi chi).evals ++ ProverAsm.Model.Orch.publicClaimsAt W.layout (LeanVM.publicInputDigest sInput.input) r) :
    c.column < 210 ∧ c.point.length = kaps.getD c.column 0 := by
  have h := V.base.honest
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · have hc : c ∈ [(⟨memory0, s.point.take W.layout.logMemory, _⟩ : ColumnClaim), ⟨memory1, s.point.take W.layout.logMemory, _⟩, ⟨memory2, s.point.take W.layout.logMemory, _⟩,
        ⟨memoryFinalCounters, s.point.take W.layout.logMemory, _⟩, ⟨bytecodeFinalCounters, s.point.take W.layout.logBytecode, _⟩] := hc
      have l2 : (s.point.take W.layout.logMemory).length = 2 := by rw [h.memory, List.length_take, V.point]; rfl
      have l1 : (s.point.take W.layout.logBytecode).length = 1 := by rw [h.code.2, List.length_take, V.point]; rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · have k := kaps_bus (memory0, 2) (by simp); exact ⟨k.1, l2.trans k.2.1⟩
      · have k := kaps_bus (memory1, 2) (by simp); exact ⟨k.1, l2.trans k.2.1⟩
      · have k := kaps_bus (memory2, 2) (by simp); exact ⟨k.1, l2.trans k.2.1⟩
      · have k := kaps_bus (memoryFinalCounters, 2) (by simp); exact ⟨k.1, l2.trans k.2.1⟩
      · have k := kaps_bus (bytecodeFinalCounters, 1) (by simp); exact ⟨k.1, l1.trans k.2.1⟩
    · obtain ⟨⟨b, pt, vs⟩, hz, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨⟨v, j⟩, hj, rfl⟩ := List.mem_map.1 hc
      obtain ⟨n, hn, e⟩ := List.getElem_of_mem hz
      have hn6 : n < 6 := by rw [List.length_zip, bases_len] at hn; omega
      rw [List.getElem_zip] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have ev : (lateV W z ps sp s xi chi).evals = (List.range 6).map fun t ↦ tableClaim chi (tabP (argsE W ps sp) s xi t) := rfl
      have e3 : (lateV W z ps sp s xi chi).evals[n]'(by rw [List.length_zip] at hn; omega) = tableClaim chi (tabP (argsE W ps sp) s xi n) :=
        (List.getElem_of_eq ev _).trans (by rw [List.getElem_map, List.getElem_range])
      rw [e3] at e2
      obtain ⟨e4, e5⟩ := Prod.mk.inj e2
      have hw : j < widthOf n := by
        have h1 := (List.mem_zipIdx hj).2.1
        rw [← e5, List.length_map, (tab_col (xi := xi) (s := s) h (colsA_E W ps sp) hn6).1] at h1
        omega
      have hb : b = globalColumnBases.getD n 0 := by rw [← e1, List.getD_eq_getElem]
      have hk := (widths_ok n hn6).2.1
      have ht : (tabP (argsE W ps sp) s xi n).tau = [0, 0, 0, 0, 0, 9].getD n 0 := by
        show W.layout.tableLogHeights.getD n 0 = _
        rw [h.heights]
      refine ⟨by show b + j < 210; omega, ?_⟩
      show pt.length = kaps.getD (b + j) 0
      rw [hb, kaps_tab n hn6 j hw, ← e4, List.length_take, ht, V.chiLen]
      exact Nat.min_eq_left (heights_le n)
  · have k0 := kaps_bus (memory0, 2) (by simp)
    have l2 : (r :: List.replicate ((W.layout.placement memory0).variableCount - 1) (0 : E)).length = 2 := by
      have hv : (W.layout.placement memory0).variableCount = 2 := (col_size h k0.1 k0.2.2).trans k0.2.1.symm
      rw [List.length_cons, List.length_replicate, hv]
    unfold ProverAsm.Model.Orch.publicClaimsAt at hc
    simp only [List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨k0.1, l2.trans k0.2.1⟩
    · have k := kaps_bus (memory1, 2) (by simp); exact ⟨k.1, l2.trans k.2.1⟩
    · have k := kaps_bus (memory2, 2) (by simp); exact ⟨k.1, l2.trans k.2.1⟩

/-- **Each claim has its column's number of coordinates.** -/
theorem claims_sliced (V : RVals W z ps sp q s xi chi r o sp4 bytes) : ∀ d ∈ openingClaims sInput (lateV W z ps sp s xi chi) r, Sliced W.layout.stackLog d := by
  have h := V.base.honest
  intro d hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
  obtain ⟨hc, hv⟩ := List.mem_filter.1 hc
  have hv := of_decide_eq_true hv
  obtain ⟨h1, h2⟩ := claim_size V hc
  have e := col_size h h1 hv
  exact ⟨h2.trans e.symm, by rw [e, (mu_of h).1]; exact kaps_le _ h1, rfl⟩

theorem open_pos : 0 < (openingClaims sInput (lateV W z ps sp s xi chi) r).length := by
  unfold openingClaims
  rw [List.length_map]
  refine List.length_pos_of_mem (a := ⟨memory0, s.point.take W.layout.logMemory, mleK ((argsE W ps sp).colsA.getD memory0 #[]) (s.point.take W.layout.logMemory)⟩) (List.mem_filter.2 ⟨?_, decide_eq_true (kaps_bus (memory0, 2) (by simp)).2.2⟩)
  exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

theorem ring_vars (h : Honest W) : (W.layout.placement qkeccak).variableCount = 15 := by
  have k := (by decide +kernel : qkeccak < 210 ∧ qkeccak ∉ keccakVirtualColumns)
  exact (col_size h k.1 k.2).trans kaps_mem.2.1

theorem ring_off (V : Vals W z ps sp q) : ringBlock W.layout.stackLog W.layout < 2 ^ 64 := by
  have hi : (W.layout.placement qkeccak).index ≤ 51200 := by
    unfold Layout.placement
    rcases hp : W.layout.placements.getD qkeccak none with _ | p
    · exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans (placed_col V hp).1
  unfold ringBlock LeanVM.Prover.blockOff
  refine Nat.lt_of_le_of_lt ((Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)) ?_
  exact Nat.lt_of_le_of_lt hi (by decide)

end

#guard_axioms claims_sliced
#guard_axioms open_pos

end ProverAsm.Witness.OpeningCut
