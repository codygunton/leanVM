module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s allocation failure (x86-64)

A chunk's `malloc` that returns null goes to `.LBB520_1699` (directive 10657), which calls
`handle_alloc_error`. `stop10657` finishes a walk there, as `stop898` the bounds
panic's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.SegmentsSegment
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (RunCfg walkE)
open ProverAsm.Statement (allocFailureEntries)
open ProverX64V3Clmul.Execute.SegWalk.Arith (stT)

set_option Elab.async false

sym_walk wAllocErr := run code [] [] 10657 stT.S

public section

theorem allocErr_walk : ∃ l S' j, l ∈ allocFailureEntries ∧ (l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ ∃ v : Nat, S'.reg .rdi = some (.lit v) ∧ BitVec.ofNat 64 v ≠ 0#64) ∧
    run code [] [] 10657 stT.S = some [⟨[], S', .call l j⟩] :=
  ⟨_, _, _, by simp [allocFailureEntries, ProverAsm.Runtime.rawVecHandleErrorLabel], ⟨rfl, _, rfl, by decide⟩, wAllocErr⟩

variable [Host] {E : RunCfg} {k : Nat}

/-- **The allocation failure**: at `.LBB520_1699`, with the 8 bytes below RSP data memory that
does not wrap around, on a host that refuses, the machine reaches the allocation failure's entry. -/
theorem stop10657 (hR : E.Ok) (hp : Placed code k) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8)
    (hs : ∀ q, InRange (rspOf m - 8#64) 8 q → E.Stk q) (href : Host.refuses) :
    Eventually E.tr E.Stp ⟨m, Host.addrOf (k + 10657)⟩ := by
  obtain ⟨l, S', j, hl, ha, hw⟩ := allocErr_walk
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
  have hrg : ∀ (j : Nat) (b : BitVec 64) (n : Nat), env.regions[j]? = some (b, n) → ∀ i < n, E.Rd m.dmem (b + BitVec.ofNat 64 i) ∧ E.Wr m.dmem (b + BitVec.ofNat 64 i) := by
    intro j b n hb i hi
    have hb' : ([(rspOf m - 8#64, 8)] : List (BitVec 64 × Nat))[j]? = some (b, n) := hb
    match j with
    | 0 =>
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hb'
      exact hR.stk _ _ (hs _ (ProverAsm.Runtime.inRange_at _ hi))
    | j + 1 => simp at hb'
  refine walkE hR hp hw hwf ⟨rfl, trivial⟩ (fun j b n h i hi ↦ (hrg j b n h i hi).1) (fun j b n h _ i hi ↦ (hrg j b n h i hi).2) rfl hm ⟨fun st hl' ↦ ?_, trivial⟩
  exact .done _ (hR.stop _ ⟨l, hl, hl'.2.2.1⟩ ⟨.inr ⟨by rw [← ha.1]; exact hl'.2.2.1, by
    obtain ⟨-, v, hr, hv⟩ := ha
    rw [show reg st.data .rdi = BitVec.ofNat 64 v from hl'.1.regs .rdi (.lit v) hr]; exact hv⟩, href⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
