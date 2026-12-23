module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Body
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Model

/-!
# `Mem::spread` (x86-64): the outer loop

`Mem::spread`'s loop on the machine follows the model's loop without a bound (`Mem.SpreadsTo`):
from the loop's head (`Head`, directive `29`) with the stack `todo`, a pass pops the top `p`, takes
its links out of the table and stores `v` in each (`Mem.spreadTo`); an empty stack ends the run.

`head_loop`: given a pass's run to the next head (`PassOk`), to the end when it fails (`PassErr`),
and the end of an empty stack (`Done`), the machine at the head reaches the end `Post r` of the
model's result `r`, or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Fault)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host]

/-- The machine at the loop's head (directive `29` of `code` placed at `k`) with the `Mem` `x` and
the stack `todo`. -/
def AtHead (c : SCtx) (k : Nat) (x : Mem GPow) (todo : List Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 29) ∧ ∃ s th, s.x = x ∧ Head c s th todo st.data

/-- **A pass that succeeds**: from the head with the stack `p :: todo`, `spreadTo` storing into the
cells linked to `p` ending in the stack `todo'` and the `Mem` `x'`, the machine reaches the head
with them, or a stop. -/
def PassOk (c : SCtx) (k : Nat) : Prop :=
  ∀ (x : Mem GPow) p todo todo' (x' : Mem GPow) (st : MachineState),
    Mem.spreadTo c.v (x.links p) (todo, x.setLinks p []) = .ok (todo', x') →
    AtHead c k x (p :: todo) st →
    Eventually (step1 Host.exe) (fun st' ↦ AtHead c k x' todo' st' ∨ AtStop st') st

/-- **A pass that fails**: as `PassOk`, `spreadTo` failing with `e`; the machine reaches the end of
the error. -/
def PassErr (c : SCtx) (k : Nat) (Post : Except Fault (Mem GPow) → MachineState → Prop) : Prop :=
  ∀ (x : Mem GPow) p todo (e : Fault) (st : MachineState),
    Mem.spreadTo c.v (x.links p) (todo, x.setLinks p []) = .error e →
    AtHead c k x (p :: todo) st → Eventually (step1 Host.exe) (Post (.error e)) st

/-- **The end of an empty stack**: from the head with no cell, the end of `Ok`. -/
def Done (c : SCtx) (k : Nat) (Post : Except Fault (Mem GPow) → MachineState → Prop) : Prop :=
  ∀ (x : Mem GPow) (st : MachineState), AtHead c k x [] st →
    Eventually (step1 Host.exe) (Post (.ok x)) st

end

public section

variable [Host] {c : SCtx} {k : Nat} {Post : Except Fault (Mem GPow) → MachineState → Prop}

/-- **The loop**: from the head with the stack `todo` and the `Mem` `x`, the model's loop from them
ending in `r`, the machine reaches the end of `r`, or a stop. -/
theorem head_loop (hok : PassOk c k) (herr : PassErr c k Post) (hdone : Done c k Post)
    (hstop : ∀ r st, AtStop st → Post r st) {todo : List Nat} {x : Mem GPow}
    {r : Except Fault (Mem GPow)} (hs : Mem.SpreadsTo c.v todo x r) :
    ∀ st, AtHead c k x todo st → Eventually (step1 Host.exe) (Post r) st := by
  induction hs with
  | done x => exact fun st h ↦ hdone x st h
  | fail he => exact fun st h ↦ herr _ _ _ _ st he h
  | step he _ ih =>
    intro st h
    exact (hok _ _ _ _ _ st he h).bind fun st' h' ↦ h'.elim (ih st') fun hs ↦ .done _ (hstop _ _ hs)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
