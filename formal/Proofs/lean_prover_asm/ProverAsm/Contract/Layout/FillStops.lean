module

public import ProverAsm.Contract.Layout.Build

/-!
# What the tables' fills may stop at

A fill panics only at a trace row whose `pc` is past the program or whose instruction is not the table's: every other
check of its code is refuted by the fill's own precondition. `OpsFit` says that no row is such, and `FillStop` what a
set of stops `Stp` must hold for a fill's run to end there: every stop entry, unless the rows are right.
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Witness.Tables (TableKind Trace Op)

@[expose] public section

/-- The instruction is the table's. -/
def OpOf : TableKind → Op → Prop
  | .arith isXor, op => ∃ a b c, op = if isXor then .xor a b c else .mul a b c
  | .set, op => ∃ o k, op = .set o k
  | .deref, op => ∃ o1 o2 o3 mode, op = .deref o1 o2 o3 mode
  | .jump, op => ∃ c d f, op = .jump c d f
  | .keccak, op => ∃ mm tail b8 cap out x f, op = .keccak mm tail b8 cap out x f

/-- Row `i`'s `pc` in a table's trace. -/
def rowPc (kind : TableKind) (tr : Trace) (i : Nat) : Nat :=
  match kind with
  | .arith isXor => ((if isXor then tr.xor else tr.mul).getD i default).pc
  | .set => (tr.set.getD i default).pc
  | .deref => (tr.deref.getD i default).pc
  | .jump => (tr.jump.getD i default).pc
  | .keccak => (tr.keccak.getD i default).pc

/-- **Every trace row's instruction is its table's**: its `pc` is in the program, and the instruction there is one of
the table. Writer: the run (`RunRows.trace`). -/
def OpsFit (tr : Trace) (prog : Array Op) : Prop :=
  ∀ kind, ∀ i < fillRows kind tr, rowPc kind tr i < prog.size ∧ OpOf kind (prog.getD (rowPc kind tr i) default)

/-- **What the stops `Stp` of a fill's run hold**: every stop entry, unless the rows refute the panics. -/
class FillStop [Kraken.Labels] (tr : Trace) (prog : Array Op) (Stp : MachineState → Prop) : Prop where
  ok : OpsFit tr prog ∨ ∀ st, AtStop st → Stp st

/-- Every stop entry is a stop. -/
instance FillStop.atStop [Kraken.Labels] (tr : Trace) (prog : Array Op) : FillStop tr prog AtStop := ⟨.inr fun _ h => h⟩

/-- Where the rows are right, no stop is needed. -/
theorem OpsFit.stop [Kraken.Labels] {tr : Trace} {prog : Array Op} (h : OpsFit tr prog) (Stp : MachineState → Prop) :
    FillStop tr prog Stp := ⟨.inl h⟩

/-- **Stops that a dispatch may have**: a fill's run ends at stops `Stp'` that a dispatch's claims may reach
(`StopsOk`), each of them in `Stp`: none, or every stop entry. -/
theorem FillStop.dispatch [Kraken.Labels] {tr : Trace} {prog : Array Op} {Stp : MachineState → Prop}
    (h : FillStop tr prog Stp) : ∃ Stp', StopsOk Stp' ∧ FillStop tr prog Stp' ∧ ∀ st, Stp' st → Stp st :=
  h.ok.elim (fun h => ⟨fun _ => False, ⟨fun _ h => h.elim, .inl fun _ h => h.elim⟩, h.stop _, fun _ h => h.elim⟩)
    fun h => ⟨AtStop, ⟨fun _ h => h, .inr fun _ h => ⟨resumeUnwindLabel, by simp [resumeUnwindLabel, stopEntries], h⟩⟩,
      inferInstance, h⟩

end

end ProverAsm.Contract.Layout
