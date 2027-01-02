import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.ToOutput
import ProverAsm.Heavy

/-!
# The claims on the tables' columns, one by one

`colsAt bus ev t i`: the claims after the first `i` columns of table `t`, without those on the Keccak table's virtual columns (`isVirt`). `colsAt_all`: after the six tables they are the specification's (`tableColumnClaims`, less those on `keccakVirtualColumns`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open ProverX64V3Clmul.Shim.ProveJoin.BusTables (widths)

/-- A virtual column of the Keccak table. -/
def isVirt (c : Nat) : Bool := decide (116 ≤ c ∧ c < 179)

theorem isVirt_iff (c : Nat) : c ∈ keccakVirtualColumns ↔ isVirt c = true := by
  have e : keccakVirtualColumns = (List.range 63).map (116 + ·) := by decide +kernel
  rw [e, isVirt, decide_eq_true_eq]
  simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨a, h, e⟩ ↦ by omega, fun h ↦ ⟨c - 116, by omega, by omega⟩⟩

/-- The first global column of table `t`. -/
abbrev baseOf (t : Nat) : Nat := globalColumnBases.getD t 0

/-- The claims on table `t`'s columns. -/
def tabClaims (ev : List (List E × List E)) (t : Nat) : List ColumnClaim := (ev.getD t default).2.zipIdx.map fun (v, c) ↦ ⟨baseOf t + c, (ev.getD t default).1, v⟩

/-- **The claims after the first `i` columns of table `t`.** -/
def colsAt (bus : List ColumnClaim) (ev : List (List E × List E)) (t i : Nat) : List ColumnClaim := bus ++ ((List.range t).flatMap (tabClaims ev) ++ (tabClaims ev t).take i).filter fun c ↦ !isVirt c.column

variable {bus : List ColumnClaim} {ev : List (List E × List E)} {t i : Nat}

theorem tabClaims_length : (tabClaims ev t).length = (ev.getD t default).2.length := by simp [tabClaims]

theorem colsAt_zero : colsAt bus ev 0 0 = bus := by simp [colsAt]

theorem colsAt_next (h : (ev.getD t default).2.length ≤ i) : colsAt bus ev t i = colsAt bus ev (t + 1) 0 := by
  unfold colsAt
  rw [List.take_of_length_le (by rw [tabClaims_length]; exact h), List.take_zero, List.append_nil, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem colsAt_succ (h : i < (ev.getD t default).2.length) : colsAt bus ev t (i + 1) = colsAt bus ev t i ++ if isVirt (baseOf t + i) then [] else [⟨baseOf t + i, (ev.getD t default).1, (ev.getD t default).2[i]⟩] := by
  have hl : i < (tabClaims ev t).length := by rw [tabClaims_length]; exact h
  have e : (tabClaims ev t)[i] = ⟨baseOf t + i, (ev.getD t default).1, (ev.getD t default).2[i]⟩ := by simp [tabClaims]
  unfold colsAt
  rw [List.take_succ_eq_append_getElem hl, e, ← List.append_assoc, List.filter_append, List.append_assoc]
  refine congrArg (bus ++ ·) (congrArg (List.filter (fun c ↦ !isVirt c.column) ((List.range t).flatMap (tabClaims ev) ++ (tabClaims ev t).take i) ++ ·) ?_)
  cases hv : isVirt (baseOf t + i) <;> simp only [List.filter, hv, Bool.not_false, Bool.not_true] <;> rfl

section
variable (hw : ∀ t < 6, (ev.getD t default).2.length = widthOf t)
include hw

theorem flat_columns : ((List.range 6).flatMap (tabClaims ev)).map (·.column) = (List.range 6).flatMap fun t ↦ (List.range (widthOf t)).map (baseOf t + ·) := by
  rw [List.map_flatMap]
  refine List.flatMap_congr fun t ht ↦ ?_
  have e : (tabClaims ev t).map (·.column) = ((ev.getD t default).2.zipIdx.map (·.2)).map (baseOf t + ·) := by
    unfold tabClaims
    rw [List.map_map, List.map_map]
    rfl
  rw [e, List.zipIdx_map_snd, hw t (List.mem_range.mp ht), List.range_eq_range']

/-- After the six tables there are 141 more claims. -/
theorem colsAt_count : (colsAt bus ev 6 0).length = bus.length + 141 := by
  unfold colsAt
  rw [List.length_append, List.take_zero, List.append_nil]
  congr 1
  have h : ((((List.range 6).flatMap (tabClaims ev)).filter fun c ↦ !isVirt c.column).map (·.column)).length = 141 := by
    rw [show (fun c : ColumnClaim ↦ !isVirt c.column) = (fun n ↦ !isVirt n) ∘ (·.column) from rfl, ← List.filter_map, flat_columns hw]
    decide +kernel
  rwa [List.length_map] at h

/-- There are never more. -/
theorem colsAt_length (ht : t < 6) : (colsAt bus ev t i).length ≤ bus.length + 141 := by
  rw [← colsAt_count (bus := bus) hw]
  unfold colsAt
  rw [List.length_append, List.length_append, List.take_zero, List.append_nil]
  refine Nat.add_le_add_left (List.Sublist.length_le (List.Sublist.filter _ ?_)) _
  have h1 : ((List.range t).flatMap (tabClaims ev) ++ (tabClaims ev t).take i).Sublist ((List.range (t + 1)).flatMap (tabClaims ev)) := by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact List.Sublist.append_left (List.take_sublist _ _) _
  refine h1.trans ?_
  rw [show 6 = t + 1 + (5 - t) by omega, List.range_add (n := t + 1), List.flatMap_append]
  exact List.sublist_append_left _ _

end

/-- **After the six tables** the claims are the specification's. -/
theorem colsAt_all (h6 : ev.length = 6) (hb : ∀ c ∈ bus, isVirt c.column = false) : colsAt bus ev 6 0 = (bus ++ tableColumnClaims ev).filter fun c ↦ decide (c.column ∉ keccakVirtualColumns) := by
  have hf : (fun c : ColumnClaim ↦ decide (c.column ∉ keccakVirtualColumns)) = fun c ↦ !isVirt c.column := by
    funext c
    have := isVirt_iff c.column
    cases h : isVirt c.column <;> simp_all
  have e : tableColumnClaims ev = (List.range 6).flatMap (tabClaims ev) := by
    match ev, h6 with
    | [_, _, _, _, _, _], _ => rfl
  unfold colsAt
  rw [List.take_zero, List.append_nil, hf, e, List.filter_append bus, show bus.filter (fun c ↦ !isVirt c.column) = bus from List.filter_eq_self.mpr fun c hc ↦ by rw [hb c hc]; rfl]

/-- The bus's claims are on columns of the framework. -/
theorem bus_columns {a : ProverAsm.Contract.Bus.Balance.BalanceArgs} {s : ProverAsm.Model.Bus.Stages.BusState} : (ProverAsm.Bus.X64.Stages.busProofOf a s).claims.length = 5 ∧ ∀ c ∈ (ProverAsm.Bus.X64.Stages.busProofOf a s).claims, c.column < 5 := by
  refine ⟨rfl, fun c hc ↦ ?_⟩
  obtain rfl | rfl | rfl | rfl | rfl : c = _ ∨ c = _ ∨ c = _ ∨ c = _ ∨ c = _ := by simpa using (show c ∈ [_, _, _, _, _] from hc)
  exacts [show 0 < 5 by decide, show 1 < 5 by decide, show 2 < 5 by decide, show 3 < 5 by decide, show 4 < 5 by decide]

#guard_axioms colsAt_all
#guard_axioms colsAt_count
#guard_axioms colsAt_length
#guard_axioms bus_columns

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
