module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s allocation failure (x86-64)

A chunk's `malloc` that returns null goes to `.LBB520_1699` (directive 10657), which calls
`handle_alloc_error`, a stop entry. `stop10657` finishes a walk there, as `stop898` the bounds
panic's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.SegmentsSegment
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (AtStop stopEntries)
open ProverX64V3Clmul.Execute.SegWalk.Arith (stT)

set_option Elab.async false

sym_walk wAllocErr := run code [] [] 10657 stT.S

public section

theorem allocErr_walk : ∃ l S' j, l ∈ stopEntries ∧
    run code [] [] 10657 stT.S = some [⟨[], S', .call l j⟩] :=
  ⟨_, _, _, by simp [stopEntries], wAllocErr⟩

variable [Host] {k : Nat}

/-- **The allocation failure**: at `.LBB520_1699`, with the 8 bytes below RSP data memory that
does not wrap around, the machine reaches the stop entry. -/
theorem stop10657 (hp : Placed code k) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + 10657)⟩ := by
  obtain ⟨l, S', j, hl, hw⟩ := allocErr_walk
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

end ProverX64V3Clmul.Execute.SegWalk.RowKit
