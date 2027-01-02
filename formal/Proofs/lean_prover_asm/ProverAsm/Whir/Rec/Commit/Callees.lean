module

public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Contract.Whir.RecCut

/-!
# The functions that the recursive prover calls, by their directive
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit

public section

/-- The function that directive `i` calls is one of `recCallees`. -/
theorem callee_mem (i : Nat) {l : Label} (h : (recCode[i]?).bind callee? = some (some l)) (hl : l ∉ stopEntries ∧ '@' ∉ l.toList) : l ∈ recCallees := by
  obtain ⟨d, hd, hc⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  unfold recCallees
  rw [List.mem_dedup, List.mem_filter]
  refine ⟨List.mem_filterMap.mpr ⟨(i, some l), ?_, rfl⟩, decide_eq_true hl⟩
  unfold callsIn
  refine List.mem_filterMap.mpr ⟨(recCode[i], i), ?_, by simp only [hc, Option.map_some]⟩
  rw [List.drop_zero, Nat.sub_zero, List.take_length, List.mk_mem_zipIdx_iff_getElem?]
  exact hd

/-- The call at directive `i`. -/
theorem site_mem (i : Nat) {l : Label} (h : (recCode[i]?).bind callee? = some (some l)) : (i, some l) ∈ callsIn recCode 0 recCode.length := by
  obtain ⟨d, hd, hc⟩ := Option.bind_eq_some_iff.mp h
  unfold callsIn
  refine List.mem_filterMap.mpr ⟨(d, i), ?_, by simp only [hc, Option.map_some]⟩
  rw [List.drop_zero, Nat.sub_zero, List.take_length, List.mk_mem_zipIdx_iff_getElem?]
  exact hd

end

end ProverAsm.Whir.Rec.Commit
