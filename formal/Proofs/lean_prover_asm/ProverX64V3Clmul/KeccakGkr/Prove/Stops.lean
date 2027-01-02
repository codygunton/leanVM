module

public import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public import ProverAsm.Runtime.X64.FailStop
public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `Witness::prove`'s calls of stop entries (x86-64)

The function's failed checks and allocations end in a direct call of a panic entry, of
`handle_error` or of `resume_unwind` (`stopEntries`), which never returns. `stop_at`: at such a
call or at a block that only loads such a call's arguments (`stopSites`), with the 8 bytes below RSP
data memory (where the call pushes its return address), the machine reaches the stop entry.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (AtStop stopEntries FailStop)

@[expose] public section

/-- A call's template: the 8 bytes below RSP. -/
def stT : Tpl where
  sizes := [8]
  regs := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

public section

sym_walk wS79 := run code jt [] 79 stT.S
sym_walk wS646 := run code jt [] 646 stT.S
sym_walk wS716 := run code jt [] 716 stT.S
sym_walk wS872 := run code jt [] 872 stT.S
sym_walk wS896 := run code jt [] 896 stT.S
sym_walk wS1141 := run code jt [] 1141 stT.S
sym_walk wS1296 := run code jt [] 1296 stT.S
sym_walk wS1808 := run code jt [] 1808 stT.S
sym_walk wS2086 := run code jt [] 2086 stT.S
sym_walk wS2093 := run code jt [] 2093 stT.S
sym_walk wS2100 := run code jt [] 2100 stT.S
sym_walk wS2106 := run code jt [] 2106 stT.S
sym_walk wS2135 := run code jt [] 2135 stT.S
sym_walk wS2157 := run code jt [] 2157 stT.S
sym_walk wS2162 := run code jt [] 2162 stT.S
sym_walk wS2168 := run code jt [] 2168 stT.S
sym_walk wS2185 := run code jt [] 2185 stT.S
sym_walk wS2191 := run code jt [] 2191 stT.S
sym_walk wS2222 := run code jt [] 2222 stT.S
sym_walk wS2229 := run code jt [] 2229 stT.S
sym_walk wS2252 := run code jt [] 2252 stT.S
sym_walk wS2289 := run code jt [] 2289 stT.S
sym_walk wS2304 := run code jt [] 2304 stT.S
sym_walk wS2352 := run code jt [] 2352 stT.S
sym_walk wS2360 := run code jt [] 2360 stT.S
sym_walk wS2383 := run code jt [] 2383 stT.S
sym_walk wS2390 := run code jt [] 2390 stT.S
sym_walk wS2424 := run code jt [] 2424 stT.S
sym_walk wS2479 := run code jt [] 2479 stT.S
sym_walk wS2487 := run code jt [] 2487 stT.S
sym_walk wS2510 := run code jt [] 2510 stT.S
sym_walk wS2533 := run code jt [] 2533 stT.S
sym_walk wS2543 := run code jt [] 2543 stT.S
sym_walk wS2559 := run code jt [] 2559 stT.S
sym_walk wS2563 := run code jt [] 2563 stT.S
sym_walk wS2568 := run code jt [] 2568 stT.S
sym_walk wS2580 := run code jt [] 2580 stT.S
sym_walk wS2601 := run code jt [] 2601 stT.S
sym_walk wS2609 := run code jt [] 2609 stT.S
sym_walk wS2614 := run code jt [] 2614 stT.S
sym_walk wS2619 := run code jt [] 2619 stT.S
sym_walk wS2633 := run code jt [] 2633 stT.S
sym_walk wS2742 := run code jt [] 2742 stT.S

end

theorem stop_walk : ∀ i ∈ stopSites, ∃ l S' j, l ∈ stopEntries ∧
    run code jt [] i stT.S = some [⟨[], S', .call l j⟩] := by
  intro i hi
  simp only [stopSites, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, by simp [stopEntries], wS79⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS646⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS716⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS872⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS896⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS1141⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS1296⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS1808⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2086⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2093⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2100⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2106⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2135⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2157⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2162⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2168⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2185⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2191⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2222⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2229⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2252⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2289⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2304⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2352⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2360⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2383⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2390⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2424⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2479⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2487⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2510⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2533⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2543⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2559⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2563⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2568⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2580⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2601⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2609⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2614⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2619⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2633⟩
  · exact ⟨_, _, _, by simp [stopEntries], wS2742⟩

section
variable [Host] {k : Nat}

/-- **A call at a site of the code**, with the 8 bytes below RSP data memory that does not wrap around: the run comes to the called entry, as the
walk from the site (`hw`) says. -/
theorem site_call (hp : Placed code k) {i j : Nat} {l : Label} {S' : SState} (hw : run code jt [] i stT.S = some [⟨[], S', .call l j⟩])
    {m : MachineData} (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8) {R : MachineState → Prop}
    (hR : ∀ st, Match (stT.env m [(rspOf m - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec) S' st.data → st.pc = Kraken.label! l → R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + i)⟩ := by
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
  exact walk_then hp hw hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st hl' ↦ .done _ (hR st hl'.1 hl'.2.2.1), trivial⟩

/-- **A call of a stop entry**: at one of `stopSites`, with the 8 bytes below RSP data memory that
does not wrap around, the machine reaches the stop entry. -/
public theorem stop_at (hp : Placed code k) {i : Nat} (hi : i ∈ stopSites) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨l, S', j, hl, hw⟩ := stop_walk i hi
  exact site_call hp hw hmap hnw fun _ _ h ↦ ⟨l, hl, h⟩

/-- The sites that come to `raw_vec::handle_error` after a failed allocation, with an alignment in RDI. -/
@[expose] public def failSites : List Nat := [79, 646, 716, 896, 1296, 1808, 2563, 2568, 2580, 2609, 2619, 2633]

/-- **A failed allocation's site** (`failSites`), with an alignment in RDI: the run comes to `raw_vec::handle_error` with it (`FailStop`). -/
public theorem fail_at (hp : Placed code k) {i : Nat} (hi : i ∈ failSites) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8) (hrdi : reg m .rdi ≠ 0) (href : Host.refuses) :
    Eventually (step1 Host.exe) FailStop ⟨m, Host.addrOf (k + i)⟩ := by
  simp only [failSites, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact site_call hp wS79 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩
  · exact site_call hp wS646 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩
  · exact site_call hp wS716 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩
  · exact site_call hp wS896 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩
  · exact site_call hp wS1296 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩
  · exact site_call hp wS1808 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩
  · exact site_call hp wS2563 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩
  · exact site_call hp wS2568 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩
  · exact site_call hp wS2580 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩
  · exact site_call hp wS2609 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩
  · exact site_call hp wS2619 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩
  · exact site_call hp wS2633 hmap hnw fun st h hpc ↦ ⟨hpc, (by
      rw [show reg st.data .rdi = _ from h.regs .rdi (.reg .rdi) (by decide +kernel)]; exact hrdi), href⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
