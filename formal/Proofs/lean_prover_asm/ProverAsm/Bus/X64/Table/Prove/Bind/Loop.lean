module

public import ProverAsm.Bus.X64.Table.Prove.Bind.SmallCall
public import ProverAsm.Bus.X64.Table.Prove.Bind.Sum
import ProverAsm.Bus.X64.Table.Prove.Bind.Pair
import ProverAsm.Bus.X64.Table.Prove.Bind.Lane
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Runtime.X64.NullFrom
import ProverAsm.Heavy

/-!
# The loop that binds the challenge (3499 to 4697)

- `LargeFold`: the fold of an active table from sixteen rows a half (3785 to 4489), which a dispatch of the pool does, up to the sum of the workers' slots.
- `bind_turn`: one table, from the head of the loop back to it or to its end. `bind_loop`: all tables, given `LargeFold`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The fold of an active table from sixteen rows a half** (3785 to 4489), with the workers' slots added up and freed. Not proved here: `bind_loop` takes it as a premise. -/
def LargeFold [Host] (c : TCall) (k r : Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) : Prop :=
  ∀ (i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat), Stretch k 3785 (fun m ↦ Ready c r i σ' lines P d rk sp bytes pv m ∧ 4 ≤ varAt c.a r)
    (At k 4489 fun m ↦ ∃ X σ'' lines', Summed c r i X σ'' lines' P d rk sp bytes pv m)

end

section
variable [Host] {c : TCall} {k i j r : Nat} {P Q : MachineData → Prop} {M R : MachineState → Prop}

/-- **A stretch, and what follows each of its ends.** -/
theorem stretch_then (h1 : Stretch k i P M) (h2 : ∀ st, M st → Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ TableRefused k st st') st) : Stretch k i P R := fun m hm ↦
  (eventually_reaches (h1 m hm)).bind fun st ⟨hst, hr⟩ ↦ hst.elim (fun h ↦ (h2 st h).mono fun _ h ↦ h.imp_right fun h ↦ h.up hr (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h) fun h ↦ .done _ (.inr h)

/-- A stretch from the place where the run is. -/
theorem from_at (h : Stretch k j Q R) {st : MachineState} (hst : At k j Q st) : Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ TableRefused k st st') st := by
  obtain ⟨hpc, hq⟩ := hst
  have e : (⟨st.data, Host.addrOf (k + j)⟩ : MachineState) = st := by cases st; exact congrArg _ hpc.symm
  have := h st.data hq
  rwa [e] at this

theorem stretch_end {st : MachineState} (h : R st) : Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ TableRefused k st st') st := .done _ (.inl h)

variable {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {Pt : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}

/-- **One table.** -/
theorem bind_turn {Sm : Nat} (he : Entry c) (hp : Placed tableCode k) (hms : SmallMsg c.rt Sm) (hSm : Sm + 3840 + 128 ≤ c.S) (hS : 4016 ≤ c.S) (hL : LargeFold c k r Pt d rk sp bytes pv) :
    Stretch k 3499 (BindCut c r i σ' lines Pt d rk sp bytes pv) fun st ↦
      At k 3499 (fun m ↦ ∃ σ'' lines', BindCut c r (i + 1) σ'' lines' Pt d rk sp bytes pv m) st ∨ At k 4697 (fun m ↦ ∃ σ'' lines', BoundCut c r σ'' lines' Pt d rk sp bytes pv m) st := by
  have hS' : 3952 ≤ c.S := by omega
  let Done : MachineState → Prop := fun st ↦
    At k 3499 (fun m ↦ ∃ σ'' lines', BindCut c r (i + 1) σ'' lines' Pt d rk sp bytes pv m) st ∨ At k 4697 (fun m ↦ ∃ σ'' lines', BoundCut c r σ'' lines' Pt d rk sp bytes pv m) st
  have t1 : ∀ σ1 l1, Stretch k 3495 (fun m ↦ Held c r i (rowsAt c.a (r + 1)) (bound c r i d rk) σ1 l1 Pt d rk sp bytes pv m ∧ Regs i Pt m) Done := fun σ1 l1 ↦
    stretch_then (turn he hp hS') fun st h ↦ stretch_end (h.imp (fun h ↦ ⟨h.1, σ1, l1, h.2⟩) fun h ↦ ⟨h.1, σ1, l1, h.2⟩)
  have t2 : Stretch k 4560 (fun m ↦ ∃ X σ1 l1, Folded c r i X σ1 l1 Pt d rk sp bytes pv m) Done := fun m ⟨X, σ1, l1, h⟩ ↦
    stretch_then (store he hp hS' (X := X)) (fun st h ↦ from_at (t1 σ1 l1) h) m h
  have t3 : Stretch k 4135 (fun m ↦ ∃ X v, SmallAt c r i X v σ' lines Pt d rk sp bytes pv m) Done := fun m ⟨X, v, h⟩ ↦
    stretch_then (message he hp hms hSm hS (X := X) (v := v)) (fun st h ↦ from_at t2 ⟨h.1, h.2.imp' (fun _ ↦ X) fun σ1 h ↦ ⟨σ1, lines, h⟩⟩) m h
  have t4 : Stretch k 4489 (fun m ↦ ∃ X σ1 l1, Summed c r i X σ1 l1 Pt d rk sp bytes pv m) Done := fun m ⟨X, σ1, l1, h⟩ ↦
    stretch_then (reduce_sum he hp hS' (X := X)) (fun st h ↦ from_at t2 ⟨h.1, X, σ1, l1, h.2⟩) m h
  refine stretch_then (weight he hp hS') fun st h ↦ h.elim (from_at (t1 σ' lines)) (from_at (stretch_then (ready he hp hS') fun st h ↦ ?_))
  rcases h with h | h | h
  · exact from_at (stretch_then (hL i σ' lines) fun st h ↦ from_at t4 h) h
  · exact from_at (stretch_then (pair he hp hS') fun st h ↦ from_at t3 h) h
  · exact from_at (stretch_then (lane he hp hS') fun st h ↦ from_at t3 h) h

/-- **All tables.** -/
public theorem bind_loop {Sm : Nat} (he : Entry c) (hp : Placed tableCode k) (hms : SmallMsg c.rt Sm) (hSm : Sm + 3840 + 128 ≤ c.S) (hS : 4016 ≤ c.S) (hL : LargeFold c k r Pt d rk sp bytes pv) :
    Stretch k 3499 (BindCut c r i σ' lines Pt d rk sp bytes pv) (At k 4697 fun m ↦ ∃ σ'' lines', BoundCut c r σ'' lines' Pt d rk sp bytes pv m) := by
  have key : ∀ e i, i + e = 6 → Stretch k 3499 (fun m ↦ ∃ σ1 l1, BindCut c r i σ1 l1 Pt d rk sp bytes pv m) (At k 4697 fun m ↦ ∃ σ'' lines', BoundCut c r σ'' lines' Pt d rk sp bytes pv m) := by
    intro e
    induction e with
    | zero => exact fun i hi m ⟨σ1, l1, h⟩ ↦ absurd h.lt (by omega)
    | succ e ih => exact fun i hi m ⟨σ1, l1, h⟩ ↦ stretch_then (bind_turn he hp hms hSm hS hL) (fun st h ↦ h.elim (from_at (ih (i + 1) (by omega))) stretch_end) m h
  exact fun m h ↦ key (6 - i) i (by have := h.lt; omega) m ⟨σ', lines, h⟩

end

#guard_axioms bind_loop

end ProverAsm.Bus.X64.Table.Prove.Bind
