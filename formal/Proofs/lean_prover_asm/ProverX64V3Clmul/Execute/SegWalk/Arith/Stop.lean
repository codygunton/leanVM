module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `walk::<Segment>`'s bounds panic (x86-64)

Every array index the handlers check (a page in the page table, the rows' chunks) fails to
`.LBB520_898` (directive 9665), which calls `Option::expect_failed`, a stop entry. A walk stops at
9665 (its calls' return addresses differ from the panic's), and `stop898` finishes it: from 9665,
with the 8 bytes below RSP data memory (where the call pushes its return address), the machine
reaches the stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.SegmentsSegment
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (AtStop stopEntries)

@[expose] public section

/-- The bounds panic's directive (`.LBB520_898`). -/
abbrev panicAt : Nat := 9665

/-- A call's template: the 8 bytes below RSP. -/
def stT : Tpl where
  sizes := [8]
  regs := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk wPanic := run code [] [] panicAt stT.S

public section

theorem panic_walk : ∃ l S' j, l ∈ stopEntries ∧
    run code [] [] panicAt stT.S = some [⟨[], S', .call l j⟩] :=
  ⟨_, _, _, by simp [stopEntries], wPanic⟩

variable [Host] {k : Nat}

/-- **The bounds panic**: at `.LBB520_898`, with the 8 bytes below RSP data memory that does not
wrap around, the machine reaches the stop entry. -/
theorem stop898 (hp : Placed code k) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + panicAt)⟩ := by
  obtain ⟨l, S', j, hl, hw⟩ := panic_walk
  let env := stT.env m [(rspOf m - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Tpl.wf_of (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; exact ⟨hmap, hnw⟩)
    (fun r r' b b' n n' _ hne hb hb' ↦ by
      rcases r with _ | r <;> rcases r' with _ | r'
      · exact absurd rfl hne
      all_goals simp at hb hb')
  have hm : Match env stT.S m := by
    refine Tpl.match_of (by simp [RegionsOk, stT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [stT] at hp)
      (fun p hp ↦ by simp [stT] at hp) (fun p hp ↦ by simp [stT] at hp)
      (fun w hw ↦ by simp [stT] at hw) (fun p hp ↦ by simp [stT] at hp)
    simp only [stT, List.mem_singleton] at hp
    subst hp
    show rspOf m = rspOf m - 8#64 + BitVec.ofInt 64 8
    exact (BitVec.sub_add_cancel _ _).symm
  refine walk_then hp hw hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st hl' ↦ ?_, trivial⟩
  exact .done _ ⟨l, hl, hl'.2.2.1⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith
