module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Body
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Model

/-!
# `Mem::spread` (x86-64): the outer loop

`Mem::spread`'s loop on the machine follows the model's loop without a bound (`Mem.SpreadsTo`):
from the loop's head (`Head`, directive `29`) with the stack `todo`, a stack not empty goes to the
pop (`Top`, `34`, `TopStep`), where a pass pops the top `p`, takes its links out of the table and
stores `v` in each (`Mem.spreadTo`); an empty stack ends the run. The entry comes to the pop first.

`head_loop`: given the step to the pop (`TopStep`), a pass's run to the next head (`PassOk`), to the
end when it fails (`PassErr`), and the end of an empty stack (`Done`), the machine at the head
reaches the end `Post r` of the model's result `r`, or a stop; `top_loop`, the same from the pop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Fault)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host]

/-- The machine at the loop's head (directive `29` of `code` placed at `k`) with the `Mem` `x` and
the stack `todo`. -/
def AtHead (c : SCtx) (k : Nat) (x : Mem GPow) (todo : List Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 29) ∧ ∃ s th, s.x = x ∧ Head c s th todo st.data

/-- The machine at the pop (directive `34` of `code` placed at `k`) with the `Mem` `x` and the
stack `todo`. -/
def AtTop (c : SCtx) (k : Nat) (x : Mem GPow) (todo : List Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 34) ∧ ∃ s th, s.x = x ∧ Top c s th todo st.data

/-- **To the pop**: from the head with a stack not empty, the machine reaches the pop, or a stop. -/
def TopStep (c : SCtx) (k : Nat) : Prop :=
  ∀ (x : Mem GPow) p todo (st : MachineState), AtHead c k x (p :: todo) st →
    Eventually (step1 Host.exe) (fun st' ↦ AtTop c k x (p :: todo) st' ∨ AllocAbort st') st

/-- **A pass that succeeds**: from the pop with the stack `p :: todo`, `spreadTo` storing into the
cells linked to `p` ending in the stack `todo'` and the `Mem` `x'`, the machine reaches the head
with them, or a stop. -/
def PassOk (c : SCtx) (k : Nat) : Prop :=
  ∀ (x : Mem GPow) p todo todo' (x' : Mem GPow) (st : MachineState) (u : Nat), (∀ q ∈ x.links p, q < u) →
    todo.length + ProverAsm.Model.Execute.linkedCount x.cells u < 2 ^ 60 →
    Mem.spreadTo c.v (x.links p) (todo, x.setLinks p []) = .ok (todo', x') →
    AtTop c k x (p :: todo) st →
    Eventually (step1 Host.exe) (fun st' ↦ AtHead c k x' todo' st' ∨ AllocAbort st') st

/-- **A pass that fails**: as `PassOk`, `spreadTo` failing with `e`; the machine reaches the end of
the error. -/
def PassErr (c : SCtx) (k : Nat) (Post : Except Fault (Mem GPow) → MachineState → Prop) : Prop :=
  ∀ (x : Mem GPow) p todo (e : Fault) (st : MachineState) (u : Nat), (∀ q ∈ x.links p, q < u) →
    todo.length + ProverAsm.Model.Execute.linkedCount x.cells u < 2 ^ 60 →
    Mem.spreadTo c.v (x.links p) (todo, x.setLinks p []) = .error e →
    AtTop c k x (p :: todo) st → Eventually (step1 Host.exe) (Post (.error e)) st

/-- **The end of an empty stack**: from the head with no cell, the end of `Ok`. -/
def Done (c : SCtx) (k : Nat) (Post : Except Fault (Mem GPow) → MachineState → Prop) : Prop :=
  ∀ (x : Mem GPow) (st : MachineState), AtHead c k x [] st →
    Eventually (step1 Host.exe) (Post (.ok x)) st

end

public section

variable [Host] {c : SCtx} {k : Nat} {Post : Except Fault (Mem GPow) → MachineState → Prop}

/-- **The loop**: from the head with the stack `todo` and the `Mem` `x`, the model's loop from them
ending in `r`, the machine reaches the end of `r`, or a stop. -/
theorem head_loop (htop : TopStep c k) (hok : PassOk c k) (herr : PassErr c k Post)
    (hdone : Done c k Post) (hstop : ∀ r st, AllocAbort st → Post r st) {todo : List Nat}
    {x : Mem GPow} {r : Except Fault (Mem GPow)} (hs : Mem.SpreadsTo c.v todo x r) {u : Nat} :
    (∀ c, ∀ q ∈ x.links c, q < u) → todo.length + ProverAsm.Model.Execute.linkedCount x.cells u < 2 ^ 60 →
    ∀ st, AtHead c k x todo st → Eventually (step1 Host.exe) (Post r) st := by
  induction hs with
  | done x => exact fun _ _ st h ↦ hdone x st h
  | fail he =>
    intro hl hb st h
    exact (htop _ _ _ st h).bind fun st1 h1 ↦
      h1.elim (fun h1 ↦ herr _ _ _ _ st1 u (hl _) (by rw [List.length_cons] at hb; omega) he h1) fun hs ↦ .done _ (hstop _ _ hs)
  | step he _ ih =>
    intro hl hb st h
    obtain ⟨hl', hb'⟩ := pass_count hl hb he
    refine (htop _ _ _ st h).bind fun st1 h1 ↦ h1.elim (fun h1 ↦ ?_) fun hs ↦ .done _ (hstop _ _ hs)
    exact (hok _ _ _ _ _ st1 u (hl _) (by rw [List.length_cons] at hb; omega) he h1).bind fun st' h' ↦ h'.elim (ih hl' hb' st') fun hs ↦ .done _ (hstop _ _ hs)

/-- **The loop from the pop**: as `head_loop`, from the pop with the stack `p :: todo`. -/
theorem top_loop (htop : TopStep c k) (hok : PassOk c k) (herr : PassErr c k Post)
    (hdone : Done c k Post) (hstop : ∀ r st, AllocAbort st → Post r st) {p : Nat} {todo : List Nat}
    {x : Mem GPow} {r : Except Fault (Mem GPow)} (hs : Mem.SpreadsTo c.v (p :: todo) x r) {u : Nat}
    (hl : ∀ c, ∀ q ∈ x.links c, q < u) (hb : (p :: todo).length + ProverAsm.Model.Execute.linkedCount x.cells u < 2 ^ 60) :
    ∀ st, AtTop c k x (p :: todo) st → Eventually (step1 Host.exe) (Post r) st := by
  intro st h
  cases hs with
  | fail he => exact herr _ _ _ _ st u (hl _) (by rw [List.length_cons] at hb; omega) he h
  | step he hs' =>
    obtain ⟨hl', hb'⟩ := pass_count hl hb he
    exact (hok _ _ _ _ _ st u (hl _) (by rw [List.length_cons] at hb; omega) he h).bind fun st' h' ↦
      h'.elim (head_loop htop hok herr hdone hstop hs' hl' hb' st') fun hs ↦ .done _ (hstop _ _ hs)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
