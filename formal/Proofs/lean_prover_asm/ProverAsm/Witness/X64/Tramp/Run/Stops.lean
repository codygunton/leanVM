module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Runtime.X64.FailStop
public import ProverAsm.Runtime.X64.ClaimEnds

/-!
# `run`'s trampoline's calls after a failed allocation

A failed allocation ends in a direct call of `handle_error`, which never returns. `stop_at`: at such a call
(`stopSites`), with the 8 bytes below RSP data memory (where the call pushes its return address), the machine reaches
`FailStop`. The trampoline's other checks do not fail (`head_step`, `Tramp.slot_checks`).

`runCalls`: the trampoline's calls of `calloc`, whose failures are the claims' only stops.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (FailStop rawVecHandleErrorLabel LibSite AllocExits VecExit ClaimNull)

@[expose] public section

/-- A call's template: the 8 bytes below RSP. -/
def stT : Tpl where
  sizes := [8]
  regs := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

public section

-- The calls of `handle_error` (the two allocations').
sym_walk wS919 := run code (jumpTable code) [] 919 stT.S
sym_walk wS924 := run code (jumpTable code) [] 924 stT.S

end

/-- The calls after a failed allocation. -/
@[expose] public def stopSites : List Nat := [919, 924]

theorem stop_walk : ∀ i ∈ stopSites, ∃ S' j n, S'.reg .rdi = some (.lit n) ∧ BitVec.ofNat 64 n ≠ 0 ∧
    run code (jumpTable code) [] i stT.S = some [⟨[], S', .call rawVecHandleErrorLabel j⟩] := by
  intro i hi
  simp only [stopSites, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact ⟨_, _, _, rfl, by decide, wS919⟩
  · exact ⟨_, _, _, rfl, by decide, wS924⟩

section
variable [Host] {k : Nat}

/-- **A call after a failed allocation**: at one of `stopSites`, with the 8 bytes below RSP data memory that
does not wrap around, the machine reaches `FailStop`; it writes only the return address there. -/
public theorem stop_at (href : Host.refuses) {Rd Wr : BitVec 64 → Prop} (hp : Placed code k) {i : Nat} (hi : i ∈ stopSites) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8)
    (hin : ∀ i < 8, Rd (rspOf m - 8#64 + BitVec.ofNat 64 i) ∧ Wr (rspOf m - 8#64 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) FailStop ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨S', j, n, hn, h0, hw⟩ := stop_walk i hi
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
  refine ProverAsm.Runtime.walk_thenIn hp hw hwf (.of ⟨ProverAsm.Runtime.rwIn hin, trivial⟩) ⟨rfl, trivial⟩ rfl hm
      ⟨fun st hl' ↦ ?_, trivial⟩
  refine .done _ ⟨hl'.2.2.1, ?_, href⟩
  rw [show NativeRustcX64.reg st.data .rdi = _ from hl'.1.regs .rdi _ hn]
  exact h0

/-- **The trampoline's calls of `calloc`**, placed at `k`: a block task's two buffers. Their failures end at `handle_error`. -/
@[expose] public def runCalls (k : Nat) : List LibSite :=
  [88, 94].map fun i ↦ .c "calloc" (Host.addrOf (k + i)) VecExit

/-- A claim's stop is at `handle_error`. -/
public theorem runCalls_fail {st : MachineState} (h : ClaimNull (runCalls k) st) : FailStop st := by
  obtain ⟨s, hs, _, _, _, _, he, hr⟩ := h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨he.1, he.2, hr⟩

public theorem runCalls_exits : AllocExits (runCalls k) := fun s hs st h hr ↦ by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
  exact FailStop.alloc ⟨h.1, h.2, hr⟩

end

end ProverAsm.Witness.X64.Tramp.Run
