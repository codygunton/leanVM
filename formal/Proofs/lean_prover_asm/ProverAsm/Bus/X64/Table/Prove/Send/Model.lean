module

public import ProverAsm.Bus.X64.Table.Prove.ClaimKeep
import ProverAsm.Model.Gkr.Products.Rounds
import ProverAsm.Heavy

/-!
# The values of a table in the transcript

- `run_sendList`: what a list of scalars does to the sponge and the proof.
- `sent_next`, `sent_last`: one value more, and the last of a table.
- `Entry.evals_len`: a table has as many values as columns: at least one and fewer than `2 ^ 52`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Send

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Model.Table
open ProverAsm.Statement.Transcript (observed)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

public section

theorem run_sendList : ∀ (xs : List E) (sp : Sponge), transcriptRun (Script.sendList xs) sp = some ((), xs.foldl observed sp, xs.flatMap E.toBytes)
  | [], _ => rfl
  | x :: xs, sp => by
    show (transcriptRun (Script.sendList xs) (observed sp x)).map _ = _
    rw [run_sendList xs]
    rfl

variable {a : TableArgs} {i j : Nat} {sp sp' : Sponge} {d : Driver} {bytes : List UInt8}

/-- **A run to a place of the claims**, in parts: the rounds, and the values sent since. -/
theorem sent_parts : transcriptRun (sentAt a i j) sp = some (d, sp', bytes) ↔ ∃ sp1 b1, transcriptRun (driverAt a a.n) sp = some (d, sp1, b1) ∧
    sp' = ((d.tables.take i).flatMap (evalsOf d.chi) ++ (evalsAt d i).take j).foldl observed sp1 ∧ bytes = b1 ++ ((d.tables.take i).flatMap (evalsOf d.chi) ++ (evalsAt d i).take j).flatMap E.toBytes := by
  rw [sentAt, transcriptRun_bind]
  rcases hd : transcriptRun (driverAt a a.n) sp with _ | ⟨d', sp1, b1⟩
  · simp
  · rw [Option.bind_some, transcriptRun_bind, run_sendList]
    simp only [transcriptRun, Option.bind_some, Option.map_some, List.append_nil, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨sp1, b1, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨_, _, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩

/-- **One value more.** -/
theorem sent_next (h : transcriptRun (sentAt a i j) sp = some (d, sp', bytes)) (hj : j < (evalsAt d i).length) :
    transcriptRun (sentAt a i (j + 1)) sp = some (d, observed sp' (evalsAt d i)[j], bytes ++ (evalsAt d i)[j].toBytes) := by
  obtain ⟨sp1, b1, h1, rfl, rfl⟩ := sent_parts.mp h
  refine sent_parts.mpr ⟨sp1, b1, h1, ?_, ?_⟩
  all_goals rw [List.take_succ_eq_append_getElem hj, ← List.append_assoc]
  · rw [List.foldl_append (l' := [(evalsAt d i)[j]])]
    rfl
  · rw [List.flatMap_append (ys := [(evalsAt d i)[j]]), List.append_assoc]
    simp

/-- **The last value of a table**: the next table's are next. -/
theorem sent_last (h : transcriptRun (sentAt a i (evalsAt d i).length) sp = some (d, sp', bytes)) (hi : i < d.tables.length) : transcriptRun (sentAt a (i + 1) 0) sp = some (d, sp', bytes) := by
  obtain ⟨sp1, b1, h1, h2, h3⟩ := sent_parts.mp h
  have e : (d.tables.take (i + 1)).flatMap (evalsOf d.chi) ++ (evalsAt d (i + 1)).take 0 = (d.tables.take i).flatMap (evalsOf d.chi) ++ (evalsAt d i).take (evalsAt d i).length := by
    rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.take_zero, List.append_nil, List.take_length]
    unfold evalsAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp
  exact sent_parts.mpr ⟨sp1, b1, h1, by rw [e]; exact h2, by rw [e]; exact h3⟩

section
variable [Kraken.Labels] {c : TCall}

/-- **A table has as many values as columns.** -/
theorem Entry.evals_len (he : Entry c) (hi : i < 6) {sp' : Sponge} (h : transcriptRun (driverAt c.a c.a.n) c.a.ps.sponge = some (d, sp', bytes)) : 0 < (evalsAt d i).length ∧ (evalsAt d i).length < 2 ^ 52 := by
  obtain ⟨st, hR⟩ := he.rel le_rfl h
  have h6 := he.pre.2.2.2.2.2.1
  have hc := (hR.table i hi).cols
  have hm : c.a.ts.getD i default ∈ c.a.ts := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  obtain ⟨h1, h2⟩ := he.pre.2.2.2.2.2.2.2.2.2.1 _ hm
  have e : (evalsAt d i).length = (c.a.ts.getD i default).cols.length := by
    unfold evalsAt evalsOf
    rw [List.length_map, hc]
    exact List.length_map _
  rw [e]
  exact ⟨List.length_pos_of_ne_nil h1, h2⟩

end

end

#guard_axioms sent_next
#guard_axioms Entry.evals_len

end ProverAsm.Bus.X64.Table.Prove.Send
