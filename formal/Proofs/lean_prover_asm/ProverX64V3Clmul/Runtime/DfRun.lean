module

public import Elf.X64.Sym.Walk
public import Elf.X64.Frame
import ProverAsm.Heavy

/-!
# The direction flag along a run of our own code

The symbolic executor does not run `cld` or `std` (`noDf_of_exec`), and `Match` says that the machine's direction flag is the
environment's. So a run of a placed block that the executor accepts keeps the flag, in any host: also in one that has `std`
elsewhere. No premise on the host's other instructions is needed.

- `noDf_of_exec`: a block that the executor runs has no `cld` and no `std`.
- `Match.df_then`: the continuation of a block's run may use the flag as at the run's start.
- `walk_keeps_df`: a walk's leaves, the flag kept.
-/

namespace NativeRustcX64.Sym

public section

/-- **The executor refuses `cld` and `std`**: a directive that it runs is neither. -/
theorem noDf_of_stepD {d : Directive} {S S' : SState} {x : Exit} (h : stepD d S = some (S', x)) : noDf d = true := by
  unfold noDf
  split
  · rename_i aw _
    cases aw <;> simp [stepD, stepOp] at h
  · rename_i aw _
    cases aw <;> simp [stepD, stepOp] at h
  · rfl

/-- **A block that the executor runs has no `cld` and no `std`.** -/
theorem noDf_of_exec {ds : List Directive} : ∀ {S S' : SState} {x : Exit}, exec ds S = some (S', x) → ds.all noDf = true := by
  induction ds with
  | nil => intros; rfl
  | cons d ds ih =>
    intro S S' x h
    cases hd : stepD d S with
    | none => simp [exec, hd] at h
    | some r =>
      obtain ⟨S₁, x₁⟩ := r
      rw [List.all_cons, noDf_of_stepD hd, Bool.true_and]
      cases x₁ with
      | fall => exact ih (by simpa only [exec, hd] using h)
      | _ =>
        cases ds with
        | nil => rfl
        | cons _ _ => simp [exec, hd] at h

/-- Two states that one environment describes have the same direction flag. -/
theorem Match.df_eq [Kraken.Labels] {env : Env} {S S' : SState} {m m' : MachineData} (h : Match env S m)
    (h' : Match env S' m') : m'.df = m.df := h'.df.trans h.df.symm

variable [Host] {env : Env}

/-- **The direction flag along a run of our own code**: where one environment describes the run's start and its end, the
continuation may use the flag as at the start. -/
theorem Match.df_then {S S' : SState} {X R : MachineState → Prop} {s : MachineState} (hm : Match env S s.data)
    (h : Eventually (step1 Host.exe) (fun st ↦ Match env S' st.data ∧ X st) s)
    (cont : ∀ st, Match env S' st.data ∧ X st → st.data.df = s.data.df → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R s :=
  Eventually.bind h fun st hq ↦ cont st hq (hm.df_eq hq.1)

/-- **A walk's leaves**, with the direction flag kept. -/
theorem walk_keeps_df {k : Nat} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match env S st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ st'.data.df = st.data.df) st :=
  walk_cases hp hw hwf hret hpc hm fun lf hlf _ h ↦ .done _ ⟨lf, hlf, h, hm.df_eq h.1⟩

end

#guard_axioms noDf_of_exec
#guard_axioms Match.df_then
#guard_axioms walk_keeps_df

end NativeRustcX64.Sym
