module

public import ProverAsm.Layout.FillJob.Keccak.RowLook
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts
public meta import ProverAsm.Layout.FillJob.Block.Cut

/-!
# `KECCAK`'s rows: the panics

The rows' panic blocks (`stops`), each walked from `Block.stopS`: each calls a stop entry (`row_stop`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Layout.FillJob.Block ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (runRows)

set_option Elab.async false

public section

sym_walk wS2598 := run code jt [] 2598 stopS
sym_walk wS2605 := run code jt [] 2605 stopS
sym_walk wS2619 := run code jt [] 2619 stopS
sym_walk wS2704 := run code jt [] 2704 stopS
sym_walk wS2711 := run code jt [] 2711 stopS

/-- **What a run may stop at** (`Stp`) for the rows' two panics: one is refuted by each row's `pc` below the program's
length, the other by its instruction a `KECCAK` (its flags are valid by their type). The rows' other checks never
fail.
-/
structure StopsTo [Host] (J : Job) (Stp : MachineState → Prop) : Prop where
  pc : ∀ j < J.n, J.a.prog.size ≤ (J.kr j).pc → ∀ st, AtStop st → Stp st
  op : ∀ j < J.n, (¬ ∃ mm tail b8 cap out x f, J.a.prog.getD (J.kr j).pc default = .keccak mm tail b8 cap out x f) →
    ∀ st, AtStop st → Stp st

/-- The rows' instructions refute both panics, or the block's stops hold every stop entry. -/
theorem StopsTo.of [Host] {J : Job} (hJ : Start J) : StopsTo J J.Stp :=
  hJ.stops.ok.elim (fun h =>
      have hr : ∀ j < J.n, (J.kr j).pc < J.a.prog.size ∧
          ∃ mm tail b8 cap out x f, J.a.prog.getD (J.kr j).pc default = .keccak mm tail b8 cap out x f := fun j hj =>
        h .keccak (J.t * runRows + j) (by
          have h1 : J.n ≤ J.nR - J.st := Nat.min_le_left _ _
          show J.st + j < J.nR
          omega)
      ⟨fun j hj hle => absurd hle (Nat.not_le_of_lt (hr j hj).1), fun j hj hn => absurd (hr j hj).2 hn⟩)
    fun h => ⟨fun _ _ _ => h, fun _ _ _ => h⟩

/-- **The rows' panic blocks** reach a stop entry. -/
theorem row_stop [Host] {k : Nat} {J : Job} (hp : Placed code k) : ∀ d ∈ stops, StopAt shape J k d := by
  intro d hd
  simp only [stops, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact stopAt hp wS2598 fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩
  · exact stopAt hp wS2605 fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩
  · exact stopAt hp wS2619 fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩
  · exact stopAt hp wS2704 fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩
  · exact stopAt hp wS2711 fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩

end

end ProverAsm.Layout.FillJob.Keccak
