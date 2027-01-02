module

public import ProverAsm.Bus.X64.BodyKit.EqTable
public import ProverAsm.Contract.Bus.Rows.Kit
public import ProverX64V3Clmul.Mle.EvalPar.Closed
import ProverX64V3Clmul.Mle.EvalPar.Named
import ProverAsm.Heavy

/-!
# `eq_table` from the placed code

`eq_table_abort`: the library's contracts and the placed code give `EqTableAbort`, the contract of `eq_table` that `eq_table_step` uses: for few threads its one other end is a refused allocation.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Mle.EvalPar (calleeStack claimStack)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Contract.Bus.Rows (BusCalls)

public section

variable [Host] {rt : Runtime} {tb cell : BitVec 64}

/-- **`eq_table` from the placed code and the library's contracts.** -/
theorem eq_table_abort {S0 Sw off : Nat} (hB : BusCalls rt S0 Sw tb cell off) (hb : rt.budget = S0) : EqTableAbort rt (calleeStack S0) tb cell off := by
  intro X htb hcell hoff hT S σ lines D r m hm
  have hl := hB.list
  have hC := hB.contracts
  have hw := hB.worker
  obtain ⟨-, -, -, -, -, -, hmal, -, -, -, hfree, -, htls, hplt, -⟩ := hC.1
  have at_ : ∀ (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun _ _ _ l F ha hb ↦ hl (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  obtain ⟨ke, he⟩ := at_ 3 (b := 24) (F := ProverX64V3Clmul.Field.MultilinearEqTable.code) rfl rfl
  obtain ⟨kf, hf⟩ := at_ 3 (b := 27) (F := ProverX64V3Clmul.Field.MultilinearFillEqTable.code) rfl rfl
  obtain ⟨kd, hd⟩ := at_ 3 (b := 26) (F := ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code) rfl rfl
  obtain ⟨kj, hj⟩ := at_ 8 (b := 4) (F := ProverX64V3Clmul.Pool.Closure0Closure02.code) rfl rfl
  have hdr := hC.2.1 (claimStack S0) (by unfold claimStack; omega) (by unfold claimStack; omega)
  refine (ProverX64V3Clmul.Mle.EvalPar.eqTable_named_libc he hf hd hj (by omega) hmal hfree htls hplt hdr htb hcell hoff S σ lines D r m hm).mono fun st h ↦ h.imp_right fun h ↦ ?_
  cases h.named hT with
  | lib mem at_ _ =>
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp mem
    exact .of_raw at_.1 at_.2.1 at_.2.2
  | sub mem => exact absurd mem List.not_mem_nil
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

end

#guard_axioms eq_table_abort

end ProverAsm.Bus.X64.BodyKit
