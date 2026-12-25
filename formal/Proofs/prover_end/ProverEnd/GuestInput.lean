module

public import Bridge.ProverAsm.Statement.Prove
public import Spec.Guest.Prover
import all Spec.Data.AdviceHints
import LeanVM.Guest.ListK
public import LeanVM.Guest.Mode.Hints
import LeanVM.Guest.Mode.HintsCtx
import LeanVM.Guest.EndExecY
import LeanVM.Guest.Bytecode
import LeanVM.Prover.ExecuteKeccak
import LeanVM.Prover.ExecuteMem

/-!
# The deployed guest's input is valid

`ProveCorrect` asks its input to be valid (`ProverAsm.Statement.ValidInput`). This module proves
that for the guest's input built from the specification's streams: the guest program
`guestProgram` and the advice `guestAdvice` (the hints export `Data.adviceHints` by `pc`, generated
from the pinned guest, and the witness streams `guestStreams`, the honest pushes grouped by name in
the witness's order, repeats included), at any public input and rate. The deployed host sorts and
deduplicates the signatures before it builds its streams; that its streams are `guestStreams` is
checked empirically (`guest-diff`, `Spec/Guest/Prover.lean`), not proved, so these theorems cover
the input built from `guestStreams`, not the host's own. Its clauses:

* fewer than `2^30` instructions: `guestProgram` has `2^19` (`guest_logSize`);
* every instruction decodes: `decode_isSome_of_ctx`, from `Exec.Ctx.of` returning a context, as it
  does on every execution `Exec.execute` gives (`ctx_of_execute`);
* every hint at a pc inside the program and of a compiled shape: `adviceHints_shaped`, one kernel
  check over the pinned export (`shapedB` decides `Hint.Shaped`);
* one hint list per pc: `nodup_of_pcsIncr`, from the export's pcs increasing
  (`Mode.adviceHints_incr`);
* streams of distinct names: `group_names_nodup`, from `EndExec.names_spec`.

`validInput_guestExecution` puts them together on every node whose guest execution
(`guestExecution`) succeeds, as `GuestExecutionComplete` gives on the nodes within the deployed
limits. The hints' facts are of the pinned guest's data (kind (b)), not of the compiler's source.
-/

namespace ProverEnd.GuestInput

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Node

@[expose] public section

/-! ## Decoding -/

/-- A list mapped without error: every element maps to some value. -/
private theorem forall₂_exists {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ (fun a b ↦ f a = .ok b) l l' →
      ∀ a ∈ l, ∃ b, f a = .ok b
  | _, _, .nil, _, ha => by cases ha
  | _, _, .cons hab hl, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, hab⟩
    · exact forall₂_exists hl a ha

/-- **A program with a context decodes**: `Exec.Ctx.of` decodes every instruction, and fails on
one that does not decode. -/
theorem decode_isSome_of_ctx {prog : LeanIsaProgram} {adv : Exec.Advice} {C : Exec.Ctx}
    (h : Exec.Ctx.of prog adv = .ok C) (i : Fin (2 ^ prog.logSize)) :
    (Exec.decode (prog.instructions i)).isSome := by
  simp only [Exec.Ctx.of, Exec.bind_ok, Exec.pure_ok] at h
  obtain ⟨ops, hops, -⟩ := h
  obtain ⟨op, hop⟩ := forall₂_exists (Exec.exMapM_ok _ _ _ hops) i (List.mem_finRange i)
  cases hd : Exec.decode (prog.instructions i) with
  | none => simp [hd] at hop
  | some _ => rfl

/-- An execution `Exec.execute` gives comes with a context. -/
theorem ctx_of_execute {prog : LeanIsaProgram} {input : PublicInput} {adv : Exec.Advice}
    {t : Execution prog} (h : Exec.execute prog input adv = .ok t) :
    ∃ C, Exec.Ctx.of prog adv = .ok C := by
  simp only [Exec.execute, Exec.bind_ok] at h
  obtain ⟨C, hC, -⟩ := h
  exact ⟨C, hC⟩

/-! ## The hints export -/

/-- `Hint.Shaped`, decided. -/
def shapedB : Exec.Hint → Bool
  | .log2Ceil _ _ nbits _ => Nat.ble nbits 64
  | .bitDecompose _ _ nbits => Nat.ble nbits 192
  | .bitDecomposeExp _ _ nbits => Nat.ble nbits 64
  | .digitDecomposeExp _ _ nbits _ digitBits _ _ => Nat.ble nbits 64 && Nat.ble digitBits 64
  | .windowsExp _ _ _ start width count => Nat.ble width 64 && Nat.ble (start + width * count) 192
  | .fieldLimbs _ _ len => Nat.ble 1 len && Nat.ble len 3
  | _ => true

theorem shaped_of_shapedB {h : Exec.Hint} (hb : shapedB h = true) :
    ProverAsm.Statement.Hint.Shaped h := by
  cases h <;> simp_all [shapedB, ProverAsm.Statement.Hint.Shaped]

/-- The export's check, one kernel walk: every pc below `2^19`, every hint of a compiled shape. -/
private theorem adviceHints_shapedK :
    Guest.ListK.allK Guest.Data.adviceHints
      (fun p ↦ Nat.blt p.1 524288 && Guest.ListK.allK p.2 shapedB) = true := by
  decide +kernel

/-- **The hints export is in the program and of compiled shapes**: every entry's pc is below
`2^19`, and each of its hints is `Shaped`. -/
theorem adviceHints_shaped :
    ∀ e ∈ Guest.Data.adviceHints, e.1 < 2 ^ 19 ∧ ∀ h ∈ e.2, ProverAsm.Statement.Hint.Shaped h := by
  have hk := adviceHints_shapedK
  simp only [Guest.ListK.allK_eq, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at hk
  intro e he
  obtain ⟨h1, h2⟩ := hk e he
  exact ⟨by simpa using h1, fun x hx ↦ shaped_of_shapedB (h2 x hx)⟩

/-- **Increasing pcs are distinct.** -/
theorem nodup_of_pcsIncr :
    ∀ {l : List (ℕ × List Exec.Hint)}, Guest.Mode.pcsIncr l = true → (l.map (·.1)).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, nodup_of_pcsIncr (Guest.Mode.pcsIncr_tail h)⟩
    obtain ⟨p, hp, hpa⟩ := List.mem_map.1 hm
    have hlt := Guest.Mode.pcsIncr_lt h p hp
    rw [show p.1 = a.1 from hpa] at hlt
    exact Nat.lt_irrefl _ hlt

/-! ## The witness streams -/

/-- **Grouped pushes have distinct names.** -/
theorem group_names_nodup (ps : List (String × List E)) :
    ((LeanVM.Guest.Prover.group ps).map (·.1)).Nodup := by
  have e : (LeanVM.Guest.Prover.group ps).map (·.1) =
      ps.foldl (fun ns p ↦ if ns.contains p.1 then ns else ns ++ [p.1]) [] := by
    simp only [LeanVM.Guest.Prover.group, List.map_map]
    exact (List.map_congr_left (g := id) fun _ _ ↦ rfl).trans (List.map_id _)
  rw [e]
  exact (Guest.EndExec.names_spec ps [] List.nodup_nil).1

/-! ## The guest's input -/

/-- **The guest's input is valid** wherever its advice makes a context: the guest program, the
advice `guestAdvice`, at every public input and rate. -/
theorem validInput_guest {b iv s w} {input : PublicInput} {rho : Nat} {C : Exec.Ctx}
    (hC : Exec.Ctx.of Guest.guestProgram (Guest.guestAdvice b iv s w) = .ok C) :
    ProverAsm.Statement.ValidInput
      ⟨Guest.guestProgram, Guest.guestAdvice b iv s w, input, rho⟩ := by
  refine ⟨?_, decode_isSome_of_ctx hC, fun e he ↦ adviceHints_shaped e he,
    nodup_of_pcsIncr Guest.Mode.adviceHints_incr, group_names_nodup _⟩
  show Guest.guestProgram.logSize < 30
  rw [Guest.guest_logSize]
  decide

/-- **The guest's input of a node is valid** wherever the guest's execution on it succeeds
(`GuestExecutionComplete` gives that on every node within the deployed limits): the guest program,
its advice `guestAdvice` on the node (the streams `guestStreams`, in the witness's order), the
statement's digest as the public input, at every rate. -/
theorem validInput_guestExecution {s w} {t : Execution Guest.guestProgram} {rho : Nat}
    (he : Guest.guestExecution Guest.guestProgram s w = .ok t) :
    ProverAsm.Statement.ValidInput
      ⟨Guest.guestProgram,
        Guest.guestAdvice (bytecodeWords Guest.guestProgram) (deployedIv Guest.guestProgram) s w,
        PublicInput.ofDigest (statementDigest (deployedIv Guest.guestProgram) s), rho⟩ := by
  obtain ⟨C, hC⟩ := ctx_of_execute he
  exact validInput_guest hC

end

end ProverEnd.GuestInput
