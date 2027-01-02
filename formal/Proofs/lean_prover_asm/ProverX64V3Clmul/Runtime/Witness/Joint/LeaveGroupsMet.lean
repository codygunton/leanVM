import ProverX64V3Clmul.Runtime.Witness.Joint.ProductsTwo
import ProverAsm.Bus.X64.LeaveGroups.SpecTarget
import ProverAsm.Heavy

/-!
# The premises of C8.04 hold at the state of `prove_balance`'s two-thread call

`leave_groups_met`: the host, runtime and budget of `ProductsTwo.products_return_met` (a pool of two threads, one call of `prove_products_with`) place `leave_groups` and have `malloc`'s, `memset`'s and `free`'s
contracts at the library's stack `Sr`, with `Sr + 256` bytes for `leave_groups`: `LeaveGroupsBody` applies and gives `LeaveGroupsSpec` there.

**What it does not show**: that a run of the prover comes to this state.
-/

namespace ProverAsm.Witness.ProductsTwo

open NativeRustcX64 ProverAsm.Runtime

/-- **C8.04's premises hold together, and its contract follows**, at the state of `products_return_met`. -/
theorem leave_groups_met : ∃ (_ : Host) (rt : Runtime) (k Sr : Nat),
    Placed ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups.code k ∧ MallocSpec rt Sr ∧ MemsetSpec rt Sr ∧ FreeSpec rt Sr ∧
      ProverAsm.Contract.Bus.Callees.LeaveGroupsSpec rt (Sr + 256) := by
  obtain ⟨hH, rt, S0, Sw, tb, cell, offS, k, S, σ, T, pool, wp, sc, g, m0, -, -, hB, -⟩ := products_return_met
  obtain ⟨-, -, -, -, hset, -, hmal, -, -, -, hfree, -⟩ := hB.contracts.1
  have at_ : ∀ (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun _ _ _ l F ha hb ↦ hB.list (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  obtain ⟨k, hk⟩ := at_ 0 (b := 82) (F := ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups.code) rfl rfl
  exact ⟨hH, rt, k, S0, hk, hmal, hset, hfree, Deployment.C8.Target.LeaveGroupsBody_holds k rt _ S0 hk hmal hset hfree (Nat.le_refl _)⟩

#guard_axioms leave_groups_met

end ProverAsm.Witness.ProductsTwo
