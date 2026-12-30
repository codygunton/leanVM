module

public import ProverX64V3Clmul.Runtime.SetupStopIn
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# The refusal that a stop comes from (x86-64)

`AllocAbort st` says that the run is at the code that handles a failed allocation. `FreshRefusal rt Way s0 st` says why: in the run from `s0` one call of the C library's allocator met its contract's
precondition and returned with that contract's failure, and from this return to `st` the run stayed on `Way`.

- `Refuses`: the allocator's function at `e`, called at `m`, failed, with the return `m'`: the precondition and the failure arm of its contract in `Statement/Runtime/Alloc.lean`.
- `RefusedAt`: a state of the run from `s0` that is the return of such a call.
- `Way`: a set of addresses. A statement gives the instructions from one return of an allocator to the handler, so a reader sees that they are the branch for a failure, with no call but the handler's.
  A refusal from which the code went on to anything else left `Way`, and does not count, even if the run comes back to the handler later.

`not_fresh_of_recovered` shows the last point: a stop whose only step before it is off `Way` has no `FreshRefusal`, although an older refusal is in its run (`RefusedBefore`).

`calloc_refused` gives `RefusedAt` from `calloc`'s contract, and `way_step` builds the guarded run from single machine steps.

**Limits.** Between the call and its return the code is the C library's: that `s` is this call's return is what its address, RSP, and the contract's postcondition say, and the contracts do not exclude
an earlier pass through the return address. Nothing here says that an allocator refuses, that a run comes to a handler, or what a returned status means (`ALLOC_FAILED`, 4, is a return, no stop).
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

/-- **A call of the allocator at `e` from `m` that failed, with the return `m'`**, for the runtime at `σ` and `S` bytes of stack. -/
inductive Refuses [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Int64 → Prop
  | malloc (pre : RtPre rt S σ m) (size : 0 < (reg m .rdi).toNat)
      (post : ∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat)) (null : reg m' .rax = 0) :
      Refuses rt S σ m m' (Kraken.label! "malloc")
  | calloc (pre : RtPre rt S σ m) (size : 0 < (reg m .rdi).toNat * (reg m .rsi).toNat) (post : CallocPost rt S σ m m') (null : reg m' .rax = 0) :
      Refuses rt S σ m m' (Kraken.label! "calloc")
  | realloc (pre : RtPre rt S σ m) (size : 0 < (reg m .rsi).toNat) (post : ∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) (null : reg m' .rax = 0) :
      Refuses rt S σ m m' (Kraken.label! "realloc")
  | posixMemalign (pre : PosixMemalignPre rt S σ m) (post : PosixMemalignPost rt S σ m m') (code : (reg m' .rax).setWidth 32 ≠ 0) :
      Refuses rt S σ m m' (Kraken.label! "posix_memalign")

/-- **The state `s` of the run from `s0` is the return of a call of the allocator that failed.** -/
def RefusedAt [Host] (rt : Runtime) (s0 s : MachineState) : Prop :=
  ∃ (e : Int64) (m : MachineData) (S : Nat) (σ : RtState), Runs Host.exe s0 ⟨m, e⟩ ∧ Runs Host.exe ⟨m, e⟩ s ∧ s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
    Refuses rt S σ m s.data e

/-- Some refusal is in the run before `st`. The code can have recovered from it. -/
def RefusedBefore [Host] (rt : Runtime) (s0 st : MachineState) : Prop := AllocAbort st ∧ ∃ s, RefusedAt rt s0 s ∧ Runs Host.exe s st

/-- **The stop `st` comes from a refusal**: `st` is at the handler, and in the run from `s0` the return `s` of a call of the allocator that failed is on `Way`, and so is each state from `s` to `st`. -/
def FreshRefusal [Host] (rt : Runtime) (Way : Int64 → Prop) (s0 st : MachineState) : Prop :=
  AllocAbort st ∧ ∃ s, RefusedAt rt s0 s ∧ Way s.pc ∧ RunsBy Host.exe (fun x ↦ ¬ Way x.pc) s st

end

public section

section
variable {exe : Executable} {R : MachineState → Prop} {a b : MachineState}

/-- A run that avoids `R` is empty, or its last step is from a state off `R`. -/
theorem runsBy_last (h : RunsBy exe R a b) : a = b ∨ ∃ y, ¬ R y ∧ (∃ Q, step1 exe y Q) ∧ StepTo exe y b := by
  induction h with
  | refl => exact .inl rfl
  | step h1 h2 h3 _ ih =>
    rcases ih with rfl | h
    · exact .inr ⟨_, h1, h2, h3⟩
    · exact .inr h

end

section
variable [Host] {rt : Runtime} {Way Way' : Int64 → Prop} {s0 st : MachineState}

/-- With the way forgotten, only some earlier refusal is left. -/
theorem FreshRefusal.before (h : FreshRefusal rt Way s0 st) : RefusedBefore rt s0 st :=
  let ⟨h0, s, h1, _, h2⟩ := h
  ⟨h0, s, h1, h2.mono fun _ h ↦ h.elim⟩

/-- A larger way asks less. -/
theorem FreshRefusal.mono (h : FreshRefusal rt Way s0 st) (hw : ∀ a, Way a → Way' a) : FreshRefusal rt Way' s0 st :=
  let ⟨h0, s, h1, h2, h3⟩ := h
  ⟨h0, s, h1, hw _ h2, h3.mono fun _ h h' ↦ h (hw _ h')⟩

/-- **An older refusal does not count.** Let the run from `s0` have a refusal at `s`, then go on to `x`, off `Way`, so that the code recovered, and stop at `st`, one step after `x`. If no other state
steps to `st`, and `st` is not on `Way`, then the refusal is before `st`, but `st` does not come from it. -/
theorem not_fresh_of_recovered {s x : MachineState} (ha : AllocAbort st) (hs : RefusedAt rt s0 s) (hx : Runs Host.exe s x) (hoff : ¬ Way x.pc)
    (hstep : (∃ Q, step1 Host.exe x Q) ∧ StepTo Host.exe x st) (honly : ∀ y, (∃ Q, step1 Host.exe y Q) → StepTo Host.exe y st → y = x) (hst : ¬ Way st.pc) :
    RefusedBefore rt s0 st ∧ ¬ FreshRefusal rt Way s0 st := by
  refine ⟨⟨ha, s, hs, hx.trans (.step id hstep.1 hstep.2 (.refl _))⟩, fun ⟨_, s', _, h2, h3⟩ ↦ ?_⟩
  rcases runsBy_last h3 with rfl | ⟨y, h4, h5, h6⟩
  · exact hst h2
  · exact h4 (honly y h5 h6 ▸ hoff)

/-- If the run from `s0` has no refusal, no stop comes from one. -/
theorem not_fresh_of_none (h : ∀ s, ¬ RefusedAt rt s0 s) : ¬ FreshRefusal rt Way s0 st := fun ⟨_, s, h1, _⟩ ↦ h s h1

/-- **`calloc`'s contract for a call in the run from `s0`**, with the cause of a null. -/
theorem calloc_refused {S : Nat} (h : CallocSpec rt S) (σ : RtState) :
    Spec (Kraken.label! "calloc") (fun m ↦ (RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ m.df = false) ∧ Runs Host.exe s0 ⟨m, Kraken.label! "calloc"⟩)
      fun m m' ↦ (CallocPost rt S σ m m' ∧ m'.df = false) ∧ (reg m' .rax = 0 → RefusedAt rt s0 ⟨m', retOf m⟩) := fun m ⟨hm, hr⟩ ↦
  (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (h σ m hm)).mono fun st ⟨⟨h1, h2, h3⟩, h4⟩ ↦ by
    obtain ⟨d, pc⟩ := st
    obtain rfl : pc = _ := h1
    exact ⟨rfl, h2, h3, fun h0 ↦ ⟨_, m, S, σ, hr, h4, rfl, h2, .calloc hm.1 hm.2.1 h3.1 h0⟩⟩

/-- **One machine step on the way**: from `a` on `Way` to a state from which the run goes on so. -/
theorem way_step {Q P : MachineState → Prop} {a : MachineState} (ha : Way a.pc) (h : step1 Host.exe a Q)
    (k : ∀ b, Q b → Eventually (step1 Host.exe) (fun st ↦ P st ∧ RunsBy Host.exe (fun x ↦ ¬ Way x.pc) b st) b) :
    Eventually (step1 Host.exe) (fun st ↦ P st ∧ RunsBy Host.exe (fun x ↦ ¬ Way x.pc) a st) a :=
  .step _ (fun st ↦ Q st ∧ StepTo Host.exe a st) (all_meet h) fun b h' ↦
    (k b h'.1).mono fun _ h2 ↦ ⟨h2.1, .step (fun hn ↦ hn ha) ⟨_, h⟩ h'.2 h2.2⟩

end

end

#guard_axioms FreshRefusal.before
#guard_axioms not_fresh_of_recovered
#guard_axioms calloc_refused
#guard_axioms way_step

end ProverX64V3Clmul.Runtime
