module

public import ProverAsm.Bus.X64.Table.Prove.CutState
import ProverAsm.Contract.Bus.Equiv
import ProverAsm.Model.Gkr.Products.Rounds
import ProverAsm.Heavy

/-!
# Sizes of the model's driver at a cut

- `Entry.rel`: after `r` rounds the driver is related to the specification's state (`Rel`). `Entry.sizes`: it has six tables and a point of `n` coordinates.
- `drawnAt_driver`: a run to the challenge of a round has a run to the driver before it.
- `Entry.small`: fewer than 56 rounds, as the tables have few words.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus ProverAsm.Model.Table
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

public section

/-- A run to the challenge has a run to the driver before the round. -/
theorem drawnAt_driver {a : TableArgs} {r : Nat} {sp sp' : Sponge} {d : Driver} {rk : E} {bytes : List UInt8} (h : transcriptRun (drawnAt a r) sp = some ((d, rk), sp', bytes)) :
    ∃ sp1 b1, transcriptRun (driverAt a r) sp = some (d, sp1, b1) := by
  rw [drawnAt, transcriptRun_bind] at h
  rcases hd : transcriptRun (driverAt a r) sp with _ | ⟨d', sp1, b1⟩
  · rw [hd] at h; cases h
  refine ⟨sp1, b1, ?_⟩
  rw [hd, Option.bind_some, transcriptRun_bind] at h
  dsimp only at h
  cases h1 : transcriptRun (Script.sendList ((roundPoly a.zeta (varAt a r) d').eraseIdx 1)) sp1 with
  | none => rw [h1] at h; cases h
  | some x =>
    rw [h1, Option.bind_some, transcriptRun_bind] at h
    cases h2 : transcriptRun Script.sampleE x.2.1 with
    | none => rw [h2] at h; cases h
    | some y =>
      rw [h2] at h
      simp only [transcriptRun, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1.1]

section
variable [Kraken.Labels] {c : TCall}

/-- **The driver after `r` rounds is related to the specification's state.** -/
theorem Entry.rel (he : Entry c) {r : Nat} (hr : r ≤ c.a.n) {sp' : Sponge} {d : Driver} {bytes : List UInt8} (h : transcriptRun (driverAt c.a r) c.a.ps.sponge = some (d, sp', bytes)) :
    ∃ st, Rel (setupOf c.a.zeta c.a.ts) (c.a.n - r) d st := by
  obtain ⟨-, -, -, -, -, h6, -, -, h1, -, -, -, hn, -⟩ := he.pre
  exact driverAt_rel h6 (fun t ht ↦ ⟨(h1 t ht).2.2.1, (h1 t ht).2.2.2⟩) hn hr h

/-- **Six tables, and a point of `n` coordinates.** -/
theorem Entry.sizes (he : Entry c) {r : Nat} (hr : r ≤ c.a.n) {sp' : Sponge} {d : Driver} {bytes : List UInt8} (h : transcriptRun (driverAt c.a r) c.a.ps.sponge = some (d, sp', bytes)) :
    d.tables.length = 6 ∧ d.chi.length = c.a.n := by
  obtain ⟨st, hR⟩ := he.rel hr h
  exact ⟨hR.length, hR.chi⟩

omit [Kraken.Labels] in
/-- A table's height is at most the number of rounds. -/
theorem tau_le {a : TableArgs} {t : TableInputData} (ht : t ∈ a.ts) : t.tau ≤ a.n := by
  unfold TableArgs.n
  have key : ∀ (l : List Nat) (b x : Nat), x ∈ l ∨ x ≤ b → x ≤ l.foldl max b := fun l ↦ by
    induction l with
    | nil => exact fun b x h ↦ h.resolve_left List.not_mem_nil
    | cons y l ih =>
      refine fun b x h ↦ ih _ _ ?_
      rcases h with h | h
      · exact (List.mem_cons.mp h).elim (fun e ↦ .inr (e ▸ Nat.le_max_right _ _)) .inl
      · exact .inr (Nat.le_trans h (Nat.le_max_left _ _))
  exact key _ _ _ (.inl (List.mem_map.mpr ⟨t, ht, rfl⟩))

omit [Kraken.Labels] in
/-- A bound of each height is one of their greatest. -/
theorem n_lt {a : TableArgs} {b : Nat} (hb : 0 < b) (h : ∀ t ∈ a.ts, t.tau < b) : a.n < b := by
  unfold TableArgs.n
  have key : ∀ (l : List Nat) (x : Nat), x < b → (∀ y ∈ l, y < b) → l.foldl max x < b := fun l ↦ by
    induction l with
    | nil => exact fun x h _ ↦ h
    | cons y l ih => exact fun x hx hl ↦ ih _ (Nat.max_lt.mpr ⟨hx, hl y (.head _)⟩) fun z hz ↦ hl z (.tail _ hz)
  refine key _ _ hb fun y hy ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  exact h t ht

/-- **Fewer than 56 rounds.** -/
theorem Entry.small (he : Entry c) : c.a.n < 56 := by
  refine n_lt (by decide) fun t ht ↦ ?_
  have h1 := he.size t ht
  have h2 : 0 < t.cols.length := List.length_pos_of_ne_nil (he.pre.2.2.2.2.2.2.2.2.2.1 t ht).1
  have h3 : 2 ^ t.tau < 2 ^ 56 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h2) h1
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp h3

end

end

#guard_axioms Entry.sizes
#guard_axioms Entry.small

end ProverAsm.Bus.X64.Table.Prove
