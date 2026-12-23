module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Cuts

/-!
# `walk::<Segment>`'s witness hints' stream bounds panic (x86-64)

A stream id past the streams' count fails to a bounds panic: `WitnessStack`'s `.LBB520_1701`
(directive 10663, `panicI`) stores the index and the location at `184(%rsp)` and `776(%rsp)` and
calls `panic_bounds_check`, a stop entry; `WitnessHeap`'s `.LBB520_1702` (10667) joins it.
`PanicWalk`: the walk from a panic's directive ends in a call of a stop entry; `stopAt`: from
there, with the frame (`2808` bytes from `RSP - 8`) data memory that does not wrap, the machine
reaches the stop entry; `stop1701` the instance at 10663.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.SegmentsSegment
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (AtStop stopEntries)

@[expose] public section

/-- The panic's template: the frame from `RSP - 8`. -/
def stF : Tpl where
  sizes := [2808]
  regs := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk wPanic := run code jt [] panicI stF.S

@[expose] public section

/-- **A bounds panic at `i`**: the walk from it, `jt` its jumps, ends in a call of a stop
entry. -/
def PanicWalk (jt : List (Nat × Nat)) (i : Nat) : Prop :=
  ∃ l S' j, l ∈ stopEntries ∧ run code jt [] i stF.S = some [⟨[], S', .call l j⟩]

end

public section

theorem panic_walk : PanicWalk jt panicI :=
  ⟨_, _, _, by simp [stopEntries], wPanic⟩

variable [Host] {k : Nat}

/-- **A bounds panic**: at its directive `i`, with the frame from `RSP - 8` data memory that does
not wrap around, the machine reaches the stop entry. -/
theorem stopAt (hp : Placed code k) {jt : List (Nat × Nat)} {i : Nat} (hw : PanicWalk jt i)
    {m : MachineData} (hmap : Mapped m.dmem (rspOf m - 8#64) 2808)
    (hnw : NoWrap (rspOf m - 8#64) 2808) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨l, S', j, hl, hw⟩ := hw
  let env := stF.env m [(rspOf m - 8#64, 2808)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Tpl.wf_of (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; exact ⟨hmap, hnw⟩)
    (fun r r' b b' n n' _ hne hb hb' ↦ by
      rcases r with _ | r <;> rcases r' with _ | r'
      · exact absurd rfl hne
      all_goals simp at hb hb')
  have hm : Match env stF.S m := by
    refine Tpl.match_of (by simp [RegionsOk, stF]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [stF] at hp)
      (fun p hp ↦ by simp [stF] at hp) (fun p hp ↦ by simp [stF] at hp)
      (fun w hw ↦ by simp [stF] at hw) (fun p hp ↦ by simp [stF] at hp)
    simp only [stF, List.mem_singleton] at hp
    subst hp
    show rspOf m = rspOf m - 8#64 + BitVec.ofInt 64 8
    exact (BitVec.sub_add_cancel _ _).symm
  refine walk_then hp hw hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st hl' ↦ ?_, trivial⟩
  exact .done _ ⟨l, hl, hl'.2.2.1⟩

/-- **The stream's bounds panic** at `.LBB520_1701`. -/
theorem stop1701 (hp : Placed code k) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 2808) (hnw : NoWrap (rspOf m - 8#64) 2808) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + panicI)⟩ :=
  stopAt hp panic_walk hmap hnw

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
