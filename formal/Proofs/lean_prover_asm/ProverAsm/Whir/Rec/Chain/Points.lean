module

public import ProverAsm.Whir.Rec.Return.NoNonce
public import ProverAsm.Whir.Rec.Last.Opened
public import ProverAsm.Whir.Rec.Rounds.Stretch
public import ProverAsm.Whir.Rec.Weights.Fold
public import ProverAsm.Whir.Rec.Kit.Stage
import ProverAsm.Heavy

/-!
# The chain of the levels: the points, and the run over them (x86-64)

Each point is a directive of `recursive_prover_with_prepared_basis` with the cut that holds there in level `i`, in the model's state (`Contract/Whir/RecCut.lean`).

| Point | Directive | Cut |
|---|---|---|
| `Starts` | 2246 | `AtLevel`, `i ≥ 1` |
| `Commits` | 2456 | `AtCommit` |
| `Grinds` | 3209 | `AtGrind` |
| `Queries` | 3244 | `AtQueried` |
| `Opens` | 4367 | `AtOpened` |
| `Folds` | 4641 | `AtFolded` |
| `Induces` | 6264 | `AtInduced` |

`Links` are the runs from a point to the next. `levels_return`: with them, from level `0`'s commitment the function returns (`RecEnd`), or an allocation was refused.
-/

namespace ProverAsm.Whir.Rec.Chain

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Whir.Recursive (LevelState levelAt roundsAt commitAt queriesAt openedAt lastSent finalAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

section
variable [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m0 : MachineData)

/-- **The function returned**, as the specification's prover ends: with 0 in AL and the prover's last transcript (`finalAt`); or, where a level finds no nonce, with 1 and the transcript of its call of `grind`. -/
def RecEnd (st : MachineState) : Prop :=
  match finalAt keccakF1600 a.levels (recStart a W) with
  | some ps => RecReturned rt S σ T pool wp tb cell sc a m0 ps 0 st
  | none => (∃ j < a.levels.length - 1, ∃ s z, commitAt keccakF1600 a.levels (recStart a W) j = some (s, z) ∧ s.ps.grind keccakF1600 Whir.queryGrindingBits = none ∧ RecReturned rt S σ T pool wp tb cell sc a m0 s.ps 1 st) ∨
      ∃ s, lastSent keccakF1600 a.levels (recStart a W) (a.levels.length - 1) = some s ∧ s.ps.grind keccakF1600 Whir.queryGrindingBits = none ∧ RecReturned rt S σ T pool wp tb cell sc a m0 s.ps 1 st

variable (k : Nat) (s0 : MachineState) (i : Nat) (st : MachineState)

/-- The model's state at the start of level `i`, and the level's parameters. -/
structure InLevel (level : Whir.Level) (before : LevelState) : Prop where
  level : a.levels[i]? = some level
  before : levelAt keccakF1600 a.levels (recStart a W) i = some before

def Starts : Prop := Reaches s0 st ∧ st.pc = Host.addrOf (k + 2246) ∧ ∃ level before, InLevel a W i level before ∧ ∃ σ' own, AtLevel rt S σ T pool wp tb cell sc a m0 σ' own i level before st.data

def Commits : Prop := Reaches s0 st ∧ ∃ level before, InLevel a W i level before ∧ Rounds.RoundsDone k rt S σ T pool wp tb cell sc a W m0 i level before st

def Grinds : Prop := Reaches s0 st ∧ st.pc = Host.addrOf (k + 3209) ∧ ∃ level before, InLevel a W i level before ∧ ∃ next s z σ' own, a.levels[i + 1]? = some next ∧
  commitAt keccakF1600 a.levels (recStart a W) i = some (s, z) ∧ AtGrind rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z st.data

def Queries : Prop := Reaches s0 st ∧ st.pc = Host.addrOf (k + 3244) ∧ ∃ level before, InLevel a W i level before ∧ ∃ next s z qs lam σ' own, a.levels[i + 1]? = some next ∧
  queriesAt keccakF1600 a.levels (recStart a W) i = some (s, z, qs, lam) ∧ AtQueried rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam st.data

def Opens : Prop := Reaches s0 st ∧ st.pc = Host.addrOf (k + 4367) ∧ ∃ level before, InLevel a W i level before ∧ ∃ next s z qs lam rows σ' own, a.levels[i + 1]? = some next ∧
  openedAt keccakF1600 a.levels (recStart a W) i = some (s, z, qs, lam) ∧ AtOpened rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam rows st.data

def Folds : Prop := Reaches s0 st ∧ st.pc = Host.addrOf (k + 4641) ∧ ∃ level before, InLevel a W i level before ∧ ∃ next s z qs lam σ' own, a.levels[i + 1]? = some next ∧
  openedAt keccakF1600 a.levels (recStart a W) i = some (s, z, qs, lam) ∧ AtFolded rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam st.data

def Induces : Prop := Reaches s0 st ∧ st.pc = Host.addrOf (k + 6264) ∧ ∃ level before, InLevel a W i level before ∧ ∃ next s z qs lam σ' own, a.levels[i + 1]? = some next ∧
  openedAt keccakF1600 a.levels (recStart a W) i = some (s, z, qs, lam) ∧ AtInduced rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam st.data

end

/-- **The runs from a point to the next**, from the call `s0`. Each may end at a refused allocation. -/
structure Links [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m0 : MachineData) (k : Nat) (s0 : MachineState) : Prop where
  rounds : ∀ i st, i ≠ 0 → Starts rt S σ T pool wp tb cell sc a W m0 k s0 i st → Eventually (step1 Host.exe) (fun st' ↦ Commits rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st
  commit : ∀ i st, i + 1 < a.levels.length → Commits rt S σ T pool wp tb cell sc a W m0 k s0 i st →
    Eventually (step1 Host.exe) (fun st' ↦ Grinds rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st
  query : ∀ i st, Grinds rt S σ T pool wp tb cell sc a W m0 k s0 i st →
    Eventually (step1 Host.exe) (fun st' ↦ Queries rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ RecEnd rt S σ T pool wp tb cell sc a W m0 st' ∨ StageStop (recStage k) s0 st') st
  openings : ∀ i st, Queries rt S σ T pool wp tb cell sc a W m0 k s0 i st → Eventually (step1 Host.exe) (fun st' ↦ Opens rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st
  fold : ∀ i st, Opens rt S σ T pool wp tb cell sc a W m0 k s0 i st → Eventually (step1 Host.exe) (fun st' ↦ Folds rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st
  induce : ∀ i st, Folds rt S σ T pool wp tb cell sc a W m0 k s0 i st → Eventually (step1 Host.exe) (fun st' ↦ Induces rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st
  glue : ∀ i st, Induces rt S σ T pool wp tb cell sc a W m0 k s0 i st → Eventually (step1 Host.exe) (fun st' ↦ Starts rt S σ T pool wp tb cell sc a W m0 k s0 (i + 1) st' ∨ StageStop (recStage k) s0 st') st
  last : ∀ i st, 1 ≤ i → i + 1 = a.levels.length → Commits rt S σ T pool wp tb cell sc a W m0 k s0 i st →
    Eventually (step1 Host.exe) (fun st' ↦ RecEnd rt S σ T pool wp tb cell sc a W m0 st' ∨ StageStop (recStage k) s0 st') st

end

public section

/-- A ladder has at least two levels. -/
theorem ladder_two {μ ρ : Nat} {levels : List Whir.Level} (h : Whir.ladder μ ρ = some levels) : 2 ≤ levels.length := by
  obtain ⟨h1, -, h2⟩ := ProverAsm.Model.Whir.Recursive.ladder_range h
  have t : ∀ μ < 31, ∀ ρ < 5, ((Whir.ladder μ ρ).all fun l ↦ Nat.ble 2 l.length) = true := by decide +kernel
  have := t μ h1 ρ h2
  rw [h] at this
  exact Nat.le_of_ble_eq_true this

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData} {k : Nat} {s0 st : MachineState}

/-- **The levels from `i` on**: by induction on the levels left. -/
theorem levels_return (L : Links rt S σ T pool wp tb cell sc a W m0 k s0) (h2 : 2 ≤ a.levels.length) : ∀ (n i : Nat) (st : MachineState), i + n + 1 = a.levels.length → Commits rt S σ T pool wp tb cell sc a W m0 k s0 i st →
    Eventually (step1 Host.exe) (fun st' ↦ RecEnd rt S σ T pool wp tb cell sc a W m0 st' ∨ StageStop (recStage k) s0 st') st := by
  intro n
  induction n with
  | zero => exact fun i st hi h ↦ L.last i st (by omega) hi h
  | succ n ih =>
    intro i st hi h
    refine (L.commit i st (by omega) h).bind fun s1 h1 ↦ h1.elim (fun h1 ↦ ?_) fun h ↦ .done _ (.inr h)
    refine (L.query i s1 h1).bind fun s2 h2 ↦ h2.elim (fun h2 ↦ ?_) fun h ↦ .done _ h
    refine (L.openings i s2 h2).bind fun s3 h3 ↦ h3.elim (fun h3 ↦ ?_) fun h ↦ .done _ (.inr h)
    refine (L.fold i s3 h3).bind fun s4 h4 ↦ h4.elim (fun h4 ↦ ?_) fun h ↦ .done _ (.inr h)
    refine (L.induce i s4 h4).bind fun s5 h5 ↦ h5.elim (fun h5 ↦ ?_) fun h ↦ .done _ (.inr h)
    refine (L.glue i s5 h5).bind fun s6 h6 ↦ h6.elim (fun h6 ↦ ?_) fun h ↦ .done _ (.inr h)
    exact (L.rounds (i + 1) s6 (Nat.succ_ne_zero i) h6).bind fun s7 h7 ↦ h7.elim (fun h7 ↦ ih (i + 1) s7 (by omega) h7) fun h ↦ .done _ (.inr h)

end

#guard_axioms levels_return

end

end ProverAsm.Whir.Rec.Chain
