module

public import ProverAsm.Bus.X64.Products.Round.LastCuts
public import ProverAsm.Bus.X64.Products.Round.LeaveWalks
public import ProverAsm.Bus.X64.Products.Kit.Stops
public import ProverAsm.Bus.X64.Products.Round.Step
import ProverAsm.Heavy

/-!
# The last round leaves a tree's groups: the call
-/

namespace ProverAsm.Bus.X64.Products.Round.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Bus.X64.Products.Kit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverAsm.Contract.Bus.Callees

set_option Elab.async false

public section

/-- What a call of `leave_groups` at 5493 has in its registers. -/
@[expose] def LeaveAt (t : Nat) (S : SState) : Prop := S.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ S.reg .rbp = some (.var 18) ∧ S.reg .r13 = some (.var 19) ∧ S.reg .rdi = some (.ptr 0 ((1808 + 104 * t + 8 : Nat) : Int)) ∧
  writesWithin S [(0, 0, 8)] = true ∧ S.reg .rbx = some (.reg .rbx) ∧ S.reg .r14 = some (.reg .r14)

instance (t : Nat) (S : SState) : Decidable (LeaveAt t S) := by unfold LeaveAt; infer_instance

theorem leave_ok : ∀ t < 3, (match run code Leave.jt [] (Leave.cut 5493 5495 [] [(.rdi, at0 (1808 + 104 * t))]).i (Leave.cut 5493 5495 [] [(.rdi, at0 (1808 + 104 * t))]).S with
    | some [lf] => lf.conds.isEmpty && decide (lf.stop = .call leaveGroupsLabel 5495) && decide (LeaveAt t lf.S)
    | _ => false) = true := by decide +kernel

theorem leave_run {t : Nat} (ht : t < 3) : ∃ S1, run code Leave.jt [] (Leave.cut 5493 5495 [] [(.rdi, at0 (1808 + 104 * t))]).i (Leave.cut 5493 5495 [] [(.rdi, at0 (1808 + 104 * t))]).S = some [⟨[], S1, .call leaveGroupsLabel 5495⟩] ∧ LeaveAt t S1 := by
  have h := leave_ok t ht
  cases hr : run code Leave.jt [] (Leave.cut 5493 5495 [] [(.rdi, at0 (1808 + 104 * t))]).i (Leave.cut 5493 5495 [] [(.rdi, at0 (1808 + 104 * t))]).S with
  | none => rw [hr] at h; cases h
  | some l =>
    rw [hr] at h
    match l, h with
    | [⟨c, S1, e⟩], h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      exact ⟨S1, rfl, h⟩

end

end ProverAsm.Bus.X64.Products.Round.Last
