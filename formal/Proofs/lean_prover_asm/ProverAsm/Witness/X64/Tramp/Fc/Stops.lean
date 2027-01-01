module

public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import ProverAsm.Runtime.X64.ClaimEnds

/-!
# `from_committed`'s trampoline's calls after a failed allocation

A failed allocation ends in a direct call of `handle_error`, which never returns. `stop_at`: at such a call
(`stopSites`), with the 8 bytes below RSP data memory (where the call pushes its return address) and the layout's
alignment in RDI, the machine reaches `FailStop`. The trampoline's other checks do not fail (`gather_spec`, `c120_step`).

`fcCalls`: the trampoline's calls of `calloc`, whose failures are the claims' only stops.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (FailStop rawVecHandleErrorLabel LibSite AllocExits VecExit)

@[expose] public section

/-- A call's template: the 8 bytes below RSP. -/
def stT : Tpl where
  sizes := [8]
  regs := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

public section

-- The calls of `handle_error` (the three allocations').
sym_walk wS949 := run code (jumpTable code) [] 949 stT.S
sym_walk wS957 := run code (jumpTable code) [] 957 stT.S
sym_walk wS962 := run code (jumpTable code) [] 962 stT.S

end

/-- The calls after a failed allocation. -/
@[expose] public def stopSites : List Nat := [949, 957, 962]

theorem stop_walk : ∀ i ∈ stopSites, ∃ S', S'.reg .rdi = some (.reg .rdi) ∧
    run code (jumpTable code) [] i stT.S = some [⟨[], S', .call rawVecHandleErrorLabel (i + 1)⟩] := by
  intro i hi
  simp only [stopSites, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨_, rfl, wS949⟩
  · exact ⟨_, rfl, wS957⟩
  · exact ⟨_, rfl, wS962⟩

section
variable [Host] {k : Nat}

/-- **A call after a failed allocation**: at one of `stopSites`, RDI not `0`, with the 8 bytes below RSP data memory that
does not wrap around, the machine reaches `FailStop`; it writes only the return address there. -/
public theorem stop_at (href : Host.refuses) {Rd Wr : BitVec 64 → Prop} (hp : Placed code k) {i : Nat} (hi : i ∈ stopSites) {m : MachineData}
    (hdi : NativeRustcX64.reg m .rdi ≠ 0) (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8)
    (hin : ∀ i < 8, Rd (rspOf m - 8#64 + BitVec.ofNat 64 i) ∧ Wr (rspOf m - 8#64 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) FailStop ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨S', hr, hw⟩ := stop_walk i hi
  let env := stT.env m [(rspOf m - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + (i + 1))).toBitVec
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
  refine ProverAsm.Runtime.walk_thenIn hp hw hwf (.of ⟨ProverAsm.Runtime.rwIn hin, trivial⟩) ⟨rfl, trivial⟩ rfl hm ⟨fun st hl' ↦ ?_, trivial⟩
  refine .done _ ⟨hl'.2.2.1, ?_, href⟩
  rw [show NativeRustcX64.reg st.data .rdi = _ from hl'.1.regs .rdi _ hr]
  exact hdi

/-- **The trampoline's calls of `calloc`**, placed at `k`: the inputs, the state and `u`. Their failures end at `handle_error`. -/
@[expose] public def fcCalls (k : Nat) : List LibSite :=
  [49, 141, 147].map fun i ↦ .c "calloc" (Host.addrOf (k + i)) VecExit

public theorem fcCalls_exits : AllocExits (fcCalls k) := fun s hs st h hr ↦ by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
  exact FailStop.alloc ⟨h.1, h.2, hr⟩

end

end ProverAsm.Witness.X64.Tramp.Fc
