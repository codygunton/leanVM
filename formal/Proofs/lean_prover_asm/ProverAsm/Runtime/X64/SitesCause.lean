module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverAsm.Contract.Prove.Cut

/-!
# The stops at the allocations read from the code, for each cause

`sites_cause`: the stops at the calls `sitesOf` (`allocsOf`), for each cause of a refused request.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Contract.Prove.Cut

public section

variable [H : Host]

/-- Each of the calls `sitesOf` ends in the allocator's failure. -/
theorem sites_exits {k : Nat} {calls : List (Nat × Label)} : AllocExits (sitesOf k calls) := fun s hs st h _ ↦ by
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 hs
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hc
  exact h.elim FailStop.alloc fun h ↦ ⟨.inl h.1, h.2⟩

/-- **The stops at the calls `sitesOf`, for each cause.** -/
theorem sites_cause {k : Nat} {calls : List (Nat × Label)} : CauseStops (fun short ↦ nullN (fun h ↦ @sitesOf h k calls) (Host.because short)) (ClaimNull (sitesOf k calls)) :=
  .null (calls := fun h ↦ @sitesOf h k calls) (fun h ↦ @sites_exits h k calls) fun short hs ↦ by
    induction calls with
    | nil => exact .nil
    | cons c cs ih =>
      unfold sitesOf at ih ⊢
      obtain ⟨i, l⟩ := c
      rw [List.filterMap_cons, List.filterMap_cons]
      dsimp only
      cases allocOf.lookup l with
      | none => exact ih
      | some f => exact .cons ⟨rfl, fun _ h ↦ h, fun _ (h : @RefusedExit (Host.because short) _) ↦ h.imp (fun h ↦ ⟨h.1, h.2.1, hs h.2.2⟩) fun h ↦ ⟨h.1, hs h.2⟩⟩ ih

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.sites_cause
