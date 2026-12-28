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
open ProverAsm.Runtime ProverAsm.Layout.FillJob.Block

set_option Elab.async false

public section

sym_walk wS2598 := run code jt [] 2598 stopS
sym_walk wS2605 := run code jt [] 2605 stopS
sym_walk wS2619 := run code jt [] 2619 stopS
sym_walk wS2704 := run code jt [] 2704 stopS
sym_walk wS2711 := run code jt [] 2711 stopS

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
