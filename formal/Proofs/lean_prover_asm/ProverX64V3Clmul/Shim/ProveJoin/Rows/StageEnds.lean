import ProverX64V3Clmul.Shim.ProveJoin.Rows.Opening
import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Heavy

/-!
# Each end of `prove_execution` for want of memory is at an entry that ends the process

`stage_abort`, `stageStop_abort`: an end of a stretch, or of a callee with its jobs, is `MemoryAbort`: the code is at the entry of `handle_alloc_error` or of `raw_vec::handle_error` with a layout, or the C library ended the process, for want of memory for a destructor's record. So no other panic is hidden in these ends.

`balance_dtors`, `products_dtors`, `table_dtors` and `keccak_dtors`: the bus, the product argument, the table sumcheck and the Keccak reduction call no function with the second end.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove.Cut
open ProverX64V3Clmul.Runtime (AllocAbort MemoryAbort)
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target

section
variable [Host]

theorem refusedExit_abort {st : MachineState} (h : RefusedExit st) : AllocAbort st := h.elim (fun h ↦ .of_raw h.1 h.2) .of_alloc

theorem sites_exit {k : Nat} {calls : List (Nat × Label)} {s : LibSite} (h : s ∈ sitesOf k calls) : s.exit = RefusedExit := by
  unfold sitesOf at h
  obtain ⟨⟨i, l⟩, -, h⟩ := List.mem_filterMap.1 h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

/-- **An end of `prove_execution`, of what it calls or of a job, is one for want of memory.** -/
theorem stageStop_abort {F : List Directive} {k lo hi : Nat} {a : Int64} {calls : List LibSite} {s0 st : MachineState} (hc : ∀ s ∈ calls, s.exit st → AllocAbort st) (h : StageStop { stageOf F k lo hi with disps := [⟨a, calls⟩] } s0 st) : MemoryAbort st := by
  cases h with
  | lib mem at_ _ => exact .inl (refusedExit_abort (sites_exit mem ▸ at_))
  | sub mem _ _ ends =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem
    exact .inl ends.2
  | claim mem _ _ _ at_ =>
    obtain rfl := List.mem_singleton.1 mem
    obtain ⟨s, hs, _, -, -, -, he⟩ := at_
    exact .inl (hc s hs he)
  | record _ _ _ _ at_ => exact .inr at_

/-- The same for a stage with no dispatch. -/
theorem stage_abort {F : List Directive} {k lo hi : Nat} {s0 st : MachineState} (h : StageStop (stageOf F k lo hi) s0 st) : MemoryAbort st := by
  cases h with
  | lib mem at_ _ => exact .inl (refusedExit_abort (sites_exit mem ▸ at_))
  | sub mem _ _ ends =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem
    exact .inl ends.2
  | claim mem _ _ _ _ => exact absurd mem List.not_mem_nil
  | record _ _ _ _ at_ => exact .inr at_

/-- The same for a stage with one callee more. -/
theorem stageMore_abort {F : List Directive} {k lo hi : Nat} {l : Label} {s0 st : MachineState} (h : StageStop { stageOf F k lo hi with subs := (stageOf F k lo hi).subs ++ [SubSite.place l AllocAbort] } s0 st) : MemoryAbort st := by
  cases h with
  | lib mem at_ _ => exact .inl (refusedExit_abort (sites_exit mem ▸ at_))
  | sub mem _ _ ends =>
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem
      exact .inl ends.2
    · obtain rfl := List.mem_singleton.1 mem
      exact .inl ends.2
  | claim mem _ _ _ _ => exact absurd mem List.not_mem_nil
  | record _ _ _ _ at_ => exact .inr at_

omit [Host] in
/-- `Witness::prove` calls no function in whose calls a claim registers a destructor. -/
theorem keccak_dtors : dtorsOf ProverX64V3Clmul.KeccakGkr.WitnessProve.code 0 ProverX64V3Clmul.KeccakGkr.WitnessProve.code.length = [] := by decide +kernel

/-! ## The exits of the jobs' allocations -/

/-- Each of these calls, if refused, ends at a handler for it. -/
def Aborts (calls : List LibSite) : Prop := ∀ s ∈ calls, ∀ st, s.exit st → AllocAbort st

theorem aborts_sites {k : Nat} {calls : List (Nat × Label)} : Aborts (sitesOf k calls) := fun _ hs _ h ↦ refusedExit_abort (sites_exit hs ▸ h)

theorem aborts_allocs {F : List Directive} {k lo hi : Nat} : Aborts (allocsOf F k lo hi) := aborts_sites

theorem aborts_regs {F : List Directive} {k : Nat} : Aborts (regAllocsOf F k) := aborts_sites

theorem Aborts.append {c1 c2 : List LibSite} (h1 : Aborts c1) (h2 : Aborts c2) : Aborts (c1 ++ c2) := fun s hs ↦ (List.mem_append.1 hs).elim (h1 s) (h2 s)

theorem aborts_codes {Fs : List (List Directive)} {ks : List Nat} {f : List Directive × Nat → List LibSite} (hf : ∀ y, Aborts (f y)) : Aborts ((List.zip Fs ks).flatMap f) := fun s hs ↦
  let ⟨y, _, h⟩ := List.mem_flatMap.1 hs
  hf y s h

theorem execJobs0_abort {calls : List LibSite} (h : execJobAllocs calls) : Aborts calls := by
  obtain ⟨_, kg, kc, _, _, _, h⟩ := h
  rw [h]
  exact aborts_regs.append fun s hs st hx ↦ ProverX64V3Clmul.Runtime.AllocAbort.of_stop (ProverAsm.Commit.X64.Keep.transformCalls_exits s hs st hx)

theorem leafJobs_abort {calls : List LibSite} (h : leafJobAllocs calls) : Aborts calls := by
  obtain ⟨_, _, h⟩ := h
  rw [h]
  exact aborts_allocs

theorem tableJobs_abort {calls : List LibSite} (h : tableJobAllocs calls) : Aborts calls := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  rw [h]
  exact ((aborts_allocs.append aborts_allocs).append aborts_allocs).append aborts_allocs

theorem keccakJobs_abort {calls : List LibSite} (h : keccakJobAllocs calls) : Aborts calls := by
  obtain ⟨_, _, h⟩ := h
  rw [h]
  exact aborts_codes fun _ ↦ aborts_allocs.append aborts_regs

theorem openingJobs_abort {calls : List LibSite} (h : jobAllocs calls) : Aborts calls := by
  obtain ⟨_, _, h⟩ := h
  rw [h]
  exact aborts_codes fun _ ↦ aborts_allocs

end

end ProverX64V3Clmul.Shim.ProveJoin.Rows
