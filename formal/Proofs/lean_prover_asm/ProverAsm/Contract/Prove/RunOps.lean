module

public import ProverAsm.Contract.Prove.RunRows
public import ProverAsm.Contract.Layout.FillStops
import ProverAsm.Model.Witness.Tables.Equiv
import ProverAsm.Heavy

/-!
# A run's trace rows are at their tables' instructions

`opsFit_of_run`: in a run (`RunRows`) every trace row's `pc` is in the program, and the instruction there is one of the
row's table (`OpsFit`), so no fill panics (`FillStop`). Each recorded row has the step's `pc` and instruction
(`RecordsEntry`), and a table's entries are the steps with its opcode (`entriesOf_opcode`).
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout
open ProverAsm.Model.Trace (RecordsEntry insAt)
open ProverAsm.Model.Witness.Tables (Op TableKind Entry entriesOf entriesOf_opcode)

/-- The instruction's table is the one of its opcode. -/
theorem opOf_of_idx {op : Op} {kind : TableKind} (h : opTableIdx op.toIns.opcode = kind.index) : OpOf kind op := by
  cases kind with
  | arith isXor =>
    cases isXor <;> cases op <;> simp [Op.toIns, LeanIsaInstruction.opcode, opTableIdx, TableKind.index] at h <;>
      exact ⟨_, _, _, rfl⟩
  | set =>
    cases op <;> simp [Op.toIns, LeanIsaInstruction.opcode, opTableIdx, TableKind.index] at h
    exact ⟨_, _, rfl⟩
  | deref =>
    cases op <;> simp [Op.toIns, LeanIsaInstruction.opcode, opTableIdx, TableKind.index] at h
    exact ⟨_, _, _, _, rfl⟩
  | jump =>
    cases op <;> simp [Op.toIns, LeanIsaInstruction.opcode, opTableIdx, TableKind.index] at h
    exact ⟨_, _, _, rfl⟩
  | keccak =>
    cases op <;> simp [Op.toIns, LeanIsaInstruction.opcode, opTableIdx, TableKind.index] at h
    exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- Row `i` of a recorded table, from the entries it records. -/
theorem row_of {α β : Type} [Inhabited β] {R : α → Entry → Prop} {l : List α} {es : List Entry}
    (h : List.Forall₂ R l es) (f : α → β) {i : Nat} (hi : i < (l.map f).toArray.size) :
    ∃ r, ∃ e ∈ es, R r e ∧ (l.map f).toArray.getD i default = f r := by
  have hl : i < l.length := by simpa using hi
  have he : i < es.length := h.length_eq ▸ hl
  refine ⟨l[i], es[i], List.getElem_mem he, h.get hl he, ?_⟩
  simp [Array.getD_eq_getD_getElem?, hl]

public section

variable {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}

/-- **A run's trace rows are at their tables' instructions.** -/
theorem opsFit_of_run (h : RunRows prog img steps a) : OpsFit a.trace a.prog := by
  obtain ⟨rs, ht, h0, h1, h2, h3, h4, h5⟩ := h.trace
  have key : ∀ {pc : UInt32} {fp bc : UInt32} {cs : List UInt32} {e : Entry} {kind : TableKind},
      RecordsEntry κ prog a.prog pc fp bc cs e →
      e ∈ ((entriesOf (powIndex κ) img prog.logSize steps).tabs.getD kind.index #[]).toList →
      pc.toNat < a.prog.size ∧ OpOf kind (a.prog.getD pc.toNat default) := fun hr he => by
    refine ⟨h.size ▸ hr.pcLt, opOf_of_idx ?_⟩
    rw [h.code _ hr.pcLt, hr.ins]
    exact entriesOf_opcode _ _ _ _ _ _ (Array.mem_toList_iff.mp he)
  rw [ht]
  intro kind i hi
  cases kind with
  | arith isXor =>
    cases isXor
    · obtain ⟨r, e, he, hr, hg⟩ := row_of h1 ProverAsm.Model.Trace.Xrow.toTables hi
      have hp : rowPc (.arith false) rs.toTables i = r.pc.toNat := congrArg (·.pc) hg
      rw [hp]
      exact key hr he
    · obtain ⟨r, e, he, hr, hg⟩ := row_of h0 ProverAsm.Model.Trace.Xrow.toTables hi
      have hp : rowPc (.arith true) rs.toTables i = r.pc.toNat := congrArg (·.pc) hg
      rw [hp]
      exact key hr he
  | set =>
    obtain ⟨r, e, he, hr, hg⟩ := row_of h2 ProverAsm.Model.Trace.Srow.toTables hi
    have hp : rowPc .set rs.toTables i = r.pc.toNat := congrArg (·.pc) hg
    rw [hp]
    exact key hr he
  | deref =>
    obtain ⟨r, e, he, hr, hg⟩ := row_of h3 ProverAsm.Model.Trace.Drow.toTables hi
    have hp : rowPc .deref rs.toTables i = r.pc.toNat := congrArg (·.pc) hg
    rw [hp]
    exact key hr he
  | jump =>
    obtain ⟨r, e, he, hr, hg⟩ := row_of h4 ProverAsm.Model.Trace.Jrow.toTables hi
    have hp : rowPc .jump rs.toTables i = r.pc.toNat := congrArg (·.pc) hg
    rw [hp]
    exact key hr he
  | keccak =>
    obtain ⟨r, e, he, hr, hg⟩ := row_of h5 ProverAsm.Model.Trace.Krow.toTables hi
    have hp : rowPc .keccak rs.toTables i = r.pc.toNat := congrArg (·.pc) hg
    rw [hp]
    exact key hr.1 he

end

#guard_axioms opsFit_of_run

end ProverAsm.Contract.Prove
