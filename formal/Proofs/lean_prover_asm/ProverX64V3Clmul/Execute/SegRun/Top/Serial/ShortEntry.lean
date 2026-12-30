module

public import ProverAsm.Model.End.StartStreams
public import ProverX64V3Clmul.Execute.ExecOnce.CallModel
public import ProverX64V3Clmul.Execute.ExecOnce.CallsFrom
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.ShortBy

/-!
# The streams' lengths at `execute_once`'s call of `segments::run` (x86-64)

The table of streams holds the witness's lists alone, so the bound on the witness's streams is one on the first state's:

- `ShortBy.call`, `ShortBy.seed`: the state at the call (`callState`, `seedState`) has `ShortBy`, where no stream of the witness is longer;
- `ShortBy.start`: it has, for the program that `start` returns on a valid input (`StartProgram.streams`: fewer than `2 ^ 32` entries).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open ProverAsm.Model.Execute
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (streamLen)
open ProverAsm.Statement
open ProverX64V3Clmul.Execute.ExecOnce (PCx callState seedState modelAt planFold)
open LeanVM.Parameters (E)

public section

/-- From the bound on each stream. -/
theorem ShortBy.of_streams {x : WalkState GPow} (h : ∀ t ∈ x.2.1.streams, ∀ es, t.entries = some es → es.size ≤ 2 ^ 47) : ShortBy x := by
  intro mk
  unfold streamLen
  cases hs : x.2.1.streams[mk]? with
  | none => exact Nat.zero_le _
  | some t =>
    cases he : t.entries with
    | none => simp [he]
    | some es => simpa [he] using h t (Array.mem_of_getElem? hs) es he

variable {wit : List (String × List (List E))}

/-- One name keeps each stream's entries the witness's. -/
private theorem rename_ent (st : List String × List Stream × List Nat × List Nat) (h : ∀ t ∈ st.2.1, ∃ s, t.entries = entriesOf wit s)
    (p : String × Nat) : ∀ t ∈ (renameStep wit st p).2.1, ∃ s, t.entries = entriesOf wit s := by
  obtain ⟨a, b, c, d⟩ := st
  obtain ⟨n, m⟩ := p
  unfold renameStep
  dsimp only
  by_cases hc : a.findIdx (· == n) < a.length
  · simp only [hc, ↓reduceIte]
    exact h
  · simp only [hc, ↓reduceIte]
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h t ht
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨n, rfl⟩

private theorem names_ent : ∀ (ns : List (String × Nat)) (st : List String × List Stream × List Nat × List Nat),
    (∀ t ∈ st.2.1, ∃ s, t.entries = entriesOf wit s) → ∀ t ∈ (ns.foldl (renameStep wit) st).2.1, ∃ s, t.entries = entriesOf wit s
  | [], _, h => h
  | p :: ns, st, h => names_ent ns _ (rename_ent st h p)

/-- The parts' fold keeps it. -/
private theorem parts_ent {α : Type} (f : α → List (String × Nat) × List Nat × Bool) : ∀ (l : List α) (st : RenState),
    (∀ t ∈ st.2.1, ∃ s, t.entries = entriesOf wit s) →
      ∀ t ∈ (l.foldl (fun st q ↦ renumberStep wit st (f q)) st).2.1, ∃ s, t.entries = entriesOf wit s
  | [], _, h => h
  | q :: l, (a, b, c, _, _), h => parts_ent f l _ (names_ent (f q).1 (a, b, c, []) h)

/-- The entries of a name are a list of the witness. -/
private theorem ent_le (h : ∀ w ∈ wit, w.2.length ≤ 2 ^ 47) {l : List Stream} (hl : ∀ t ∈ l, ∃ s, t.entries = entriesOf wit s) :
    ∀ t ∈ l.toArray, ∀ es, t.entries = some es → es.size ≤ 2 ^ 47 := by
  intro t ht es he
  obtain ⟨s, hs⟩ := hl t (List.mem_toArray.mp ht)
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp (hs.symm.trans he)
  exact h w (List.mem_of_find?_eq_some hw)

/-- **`execute_once`'s call has short streams**, from the witness's. -/
theorem ShortBy.call {x : PCx} {mf nc : Nat} {v0 v1 : E} (h : ∀ w ∈ x.wit, w.2.length ≤ 2 ^ 47) : ShortBy (callState x mf nc v0 v1) :=
  .of_streams (ent_le h (l := (modelAt x x.T).2.1) (parts_ent x.part _ _ fun _ ht ↦ absurd ht List.not_mem_nil))

/-- **The run's first state has short streams**, from the witness's. -/
theorem ShortBy.seed {cp : Compiled} {mf : Nat} {v0 v1 : E} (h : ∀ w ∈ wit, w.2.length ≤ 2 ^ 47) : ShortBy (seedState cp wit mf v0 v1) :=
  .of_streams (ent_le h (l := (planFold cp wit).2.1) (parts_ent id _ _ fun _ ht ↦ absurd ht List.not_mem_nil))

/-- **The run's first state has short streams**, for the program that `start` returns on a valid input. -/
theorem ShortBy.start {x : Input} {program : ProverAsm.Model.Shim.Program} (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program)
    {cp : Compiled} {mf : Nat} {v0 v1 : E} : ShortBy (seedState cp program.decoded.witness mf v0 v1) :=
  .seed fun w hw ↦ (hsp.streams hv w hw).le.trans (Nat.pow_le_pow_right (by decide) (by decide))

end

#guard_axioms ShortBy.call
#guard_axioms ShortBy.start

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
