module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the unplaced write's bounds panic

The unplaced write's page lookups (`put`'s, 7397, and `bump`'s, 7477) fail to `.LBB520_1682`
(directive 10575), a copy of `.LBB520_898` (`Arith.stop898`): it calls `Option::expect_failed`, a
stop entry. `stop1682` finishes a walk there. The site is dead (decision 14 (c)): the page table
covers every cell below `MAX_CELLS`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.SegmentsSegment
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (AtStop stopEntries)

@[expose] public section

/-- The unplaced write's bounds panic's directive (`.LBB520_1682`). -/
abbrev panicAt1682 : Nat := 10575

/-- A call's template: the 8 bytes below RSP. -/
def stT : Tpl where
  sizes := [8]
  regs := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk wPanic1682 := run code [] [] panicAt1682 stT.S

public section

theorem panic_walk1682 : ∃ l S' j, l ∈ stopEntries ∧
    run code [] [] panicAt1682 stT.S = some [⟨[], S', .call l j⟩] :=
  ⟨_, _, _, by simp [stopEntries], wPanic1682⟩

variable [Host] {k : Nat}

/-- **The bounds panic**: at `.LBB520_1682`, with the 8 bytes below RSP data memory that does not
wrap around, the machine reaches the stop entry. -/
theorem stop1682 (hp : Placed code k) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + panicAt1682)⟩ := by
  obtain ⟨l, S', j, hl, hw⟩ := panic_walk1682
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

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
