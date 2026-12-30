module

public import ProverGuest.Table
public import Spec.Guest.Prover
import ProverAsm.Heavy

/-!
# The aggregation guest's input to the prover is valid

`guestInput s w ρ`: what the prover's C entry is called on to prove the node `s` with the witness `w` at the rate `2 ^ -ρ`: the guest's program, its advice (`guestAdvice`: the compiler's hints and the streams made from
the witness) and the statement's digest. **`validInput_guest`**: it is a `ValidInput` for each node whose execution the statement's executor completes. The parts:

- the hints: `guestHints_shaped`, `guestHints_pc`, `guestHints_nodup`, from the table itself;
- the streams' names are distinct, for any pushes (`group_nodup`);
- each instruction decodes, as the executor decodes the whole program before its first step (`decode_of_execute`).

`validInput_guest_of` is the same for any input with this program and this advice.

**Not said**: that a caller passes this input. That is a premise on the caller's memory (`InputAt`).

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Prover LeanVM.Node LeanVM.Guest ProverAsm.Statement
open LeanVM.Prover.Exec (Advice Ctx Fault Op decode)

theorem names_nodup : ∀ (ps : List (String × LeanVM.Guest.Prover.Entry)) (ns : List String), ns.Nodup →
    (ps.foldl (fun ns p ↦ if ns.contains p.1 then ns else ns ++ [p.1]) ns).Nodup
  | [], _, h => h
  | p :: ps, ns, h => by
    refine names_nodup ps _ ?_
    show (if ns.contains p.1 then ns else ns ++ [p.1]).Nodup
    split
    · exact h
    · rename_i hc
      refine List.nodup_append.2 ⟨h, List.pairwise_singleton _ _, fun a ha b hb e ↦ hc ?_⟩
      rw [List.mem_singleton.1 hb] at e
      exact List.contains_iff_mem.2 (e ▸ ha)

/-- **The streams have distinct names**, whatever is pushed. -/
public theorem group_nodup (ps : List (String × LeanVM.Guest.Prover.Entry)) : ((LeanVM.Guest.Prover.group ps).map (·.1)).Nodup := by
  unfold LeanVM.Guest.Prover.group
  rw [List.map_map]
  exact (List.map_id _).symm ▸ names_nodup ps [] .nil

theorem mapM_ok {ε α β : Type} {f : α → Except ε β} : ∀ {l : List α} {ys : List β}, l.mapM f = .ok ys → ∀ a ∈ l, ∃ b, f a = .ok b
  | [], _, _, _, h => absurd h List.not_mem_nil
  | x :: l, ys, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok zs =>
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨y, hx⟩
        · exact mapM_ok hl a ha

/-- **An execution decodes each instruction of the program**, those too that it does not run. -/
theorem decode_of_execute {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice} {ex : Execution prog} (h : Exec.execute prog input adv = .ok ex)
    (i : Fin (2 ^ prog.logSize)) : (decode (prog.instructions i)).isSome := by
  cases hC : Ctx.of prog adv with
  | error e => rw [Exec.execute, hC] at h; cases h
  | ok C =>
    unfold Ctx.of at hC
    cases ho : (List.finRange (2 ^ prog.logSize)).mapM fun i ↦ (decode (prog.instructions i)).elim (throw (i.val, Fault.badInstruction) : Except (Nat × Fault) Op) pure with
    | error e => rw [ho] at hC; cases hC
    | ok ops =>
      obtain ⟨op, h1⟩ := mapM_ok ho i (List.mem_finRange i)
      cases hd : decode (prog.instructions i) with
      | none => rw [hd] at h1; cases h1
      | some _ => rfl

@[expose] public section

/-- **The input of the prover for the node `s` with the witness `w`** at the rate `2 ^ -ρ`: the guest's program and advice, and the statement's digest under the guest's IV. -/
def guestInput (s : NodeStatement) (w : NodeWitness) (ρ : Nat) : Input :=
  ⟨guestProgram, guestAdvice (bytecodeWords guestProgram) (deployedIv guestProgram) s w, PublicInput.ofDigest (statementDigest (deployedIv guestProgram) s), ρ⟩

end

public section

/-- The specification's execution of the guest is the executor's on this input. -/
theorem execute_guestInput (s : NodeStatement) (w : NodeWitness) (ρ : Nat) :
    Exec.execute (guestInput s w ρ).prog (guestInput s w ρ).input (guestInput s w ρ).adv = guestExecution guestProgram s w := rfl

/-- **An input with the guest's program and advice is valid**, if its execution completes. -/
theorem validInput_guest_of {x : Input} {bc : List LeanVM.Parameters.K} {iv : LeanVM.Protocol.Digest256} {s : NodeStatement} {w : NodeWitness}
    (hp : x.prog = guestProgram) (ha : x.adv = guestAdvice bc iv s w) {ex : Execution x.prog} (hex : Exec.execute x.prog x.input x.adv = .ok ex) : ValidInput x := by
  have hl : x.prog.logSize = 19 := by rw [hp]; rfl
  have hh : x.adv.hints = LeanVM.Guest.Data.adviceHints := by rw [ha]; rfl
  refine ⟨by omega, decode_of_execute hex, fun e he ↦ ?_, ?_, ?_⟩
  · rw [hh] at he
    exact ⟨by rw [hl]; exact guestHints_pc e he, guestHints_shaped e he⟩
  · rw [hh]
    exact guestHints_nodup
  · rw [ha]
    exact group_nodup _

/-- **The guest's input is valid.** -/
theorem validInput_guest {s : NodeStatement} {w : NodeWitness} {ρ : Nat} {ex : Execution guestProgram} (hex : guestExecution guestProgram s w = .ok ex) :
    ValidInput (guestInput s w ρ) :=
  validInput_guest_of (x := guestInput s w ρ) rfl rfl hex

end

#guard_axioms validInput_guest_of
#guard_axioms validInput_guest

end ProverGuest
