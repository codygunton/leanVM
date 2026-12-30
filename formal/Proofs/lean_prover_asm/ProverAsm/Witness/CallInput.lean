module

public import ProverAsm.Witness.EntryLoaded
import ProverAsm.Model.Execute.Decode
import ProverAsm.Model.Execute.GInj

/-!
# The input of the witnesses is valid, and the executor halts on it

`wInput` is a program of one `XOR`, with no hint and no stream. Its first `pc` is its last one, so the executor halts
before a step.
-/

namespace ProverAsm.Witness.CallInput

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Witness.EntryLoaded (wInput wProg)

public section

theorem decode_w (i : Fin (2 ^ wProg.logSize)) : Exec.decode (wProg.instructions i) = some (.xor 0 0 0) := by
  have h : Exec.offOf (g ^ 0) = some 0 := ProverAsm.Model.Execute.offOf_pow ProverAsm.Model.Execute.gInj (by decide)
  show Exec.decode (.xor (g ^ 0) (g ^ 0) (g ^ 0)) = _
  simp only [Exec.decode, h]
  rfl

/-- **The input is valid.** -/
theorem valid_input : ProverAsm.Statement.ValidInput wInput :=
  ⟨show 0 < 30 by decide, fun i ↦ by rw [show wInput.prog.instructions i = wProg.instructions i from rfl, decode_w i]; rfl,
    fun _ h ↦ absurd h List.not_mem_nil, List.nodup_nil, List.nodup_nil⟩

theorem rate_ok : 1 ≤ wInput.rho ∧ wInput.rho ≤ 4 := ⟨Nat.le_refl 1, by decide⟩

theorem ctx_w : ∃ C, Exec.Ctx.of wInput.prog wInput.adv = .ok C ∧ C.ops.size = 1 := by
  have h : (List.finRange (2 ^ wInput.prog.logSize)).mapM (fun i ↦
      (Exec.decode (wInput.prog.instructions i)).elim (throw (i.val, Exec.Fault.badInstruction)) pure) =
      (.ok [.xor 0 0 0] : Except (Nat × Exec.Fault) (List Exec.Op)) := by
    have e : (fun i : Fin (2 ^ wInput.prog.logSize) ↦
        ((Exec.decode (wInput.prog.instructions i)).elim (throw (i.val, Exec.Fault.badInstruction)) pure :
          Except (Nat × Exec.Fault) Exec.Op)) = fun _ ↦ .ok (.xor 0 0 0) := funext fun i ↦ by
      rw [show wInput.prog.instructions i = wProg.instructions i from rfl, decode_w i]
      rfl
    rw [e]
    rfl
  unfold Exec.Ctx.of
  rw [h]
  exact ⟨_, rfl, rfl⟩

theorem mem_w (u : Nat) : ∃ m, ((Exec.Mem.mk #[] #[] #[] #[] u).put 0 wInput.input.word0).bind
    (·.put 1 wInput.input.word1) = .ok m := by
  generalize wInput.input.word0 = a
  generalize wInput.input.word1 = b
  exact ⟨_, rfl⟩

/-- At the last `pc` in `main`'s frame the loop ends. -/
theorem loop_end (C : Exec.Ctx) (n : Nat) (s : Exec.St) (h : s.pc = C.ops.size - 1 ∧ s.fp = 0) :
    Exec.loop C n s = .ok s := by
  unfold Exec.loop
  simp only [h, and_self, ↓reduceIte]
  rfl

/-- **The statement's executor halts on the input.** -/
theorem executes : ∃ ex, Exec.execute wInput.prog wInput.input wInput.adv = .ok ex := by
  obtain ⟨C, hC, hs⟩ := ctx_w
  obtain ⟨m, hm⟩ := mem_w (max wInput.adv.mainFrame 2)
  unfold Exec.execute
  rw [hC]
  simp only [bind, Except.bind] at hm ⊢
  rw [ite_eq_right (show ¬ Exec.maxCells ≤ wInput.adv.mainFrame by decide)]
  simp only [pure, Except.pure]
  simp only [hm, Except.mapError]
  rw [loop_end C _ _ ⟨by rw [hs], rfl⟩]
  exact ⟨_, rfl⟩

end

#guard_axioms valid_input
#guard_axioms executes

end ProverAsm.Witness.CallInput
