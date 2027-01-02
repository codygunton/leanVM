module

public import ProverAsm.Runtime.X64.Reach

/-!
# A null answer as a fact of the state at the call's return

`NullFrom s0 l r`: at `r` the function `l` has just returned `0`, for a call that a possible run from `s0` makes. A proof carries it from
the call's return to the stop, where it is the cause that `StageStop` asks for (`NullFrom.answered`, `NullFrom.stop`).

`FailedFrom s0 l r` says the same of any allocation of the C library, by its own answers that tell of a failure (`allocFails`). `FailNames G Stp
calls`: a failed call of `calls`, told of by `G` at its return, makes the stop that the run reaches from there a stop of `Stp`. A proof about
code that allocates takes `FailNames` for its calls. `alloc_then` carries a failure from the return to the stop, and `FailNames.stage` gives `FailNames` for
the stage of these calls (`failStage`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

variable [Host] {s0 : MachineState}

/-- **At `r` the function `l` has just returned `0`** in RAX, for a call that a possible run from `s0` makes and that returns to `r`'s
program counter. -/
@[expose] def NullFrom (s0 : MachineState) (l : Label) (r : MachineState) : Prop :=
  ∃ c, CallsAt s0 l r.pc c ∧ Reaches c r ∧ rspOf r.data = rspOf c.data + 8#64 ∧ reg r.data .rax = 0

/-- **A null answer is the cause of a stop that the run reaches from it.** -/
theorem NullFrom.answered {l : Label} {r st : MachineState} (h : NullFrom s0 l r) (hr : Reaches r st) :
    AnsweredVia s0 l r.pc (· = 0) (fun _ _ ↦ True) st := by
  obtain ⟨c, hc, h1, h2, h3⟩ := h
  exact ⟨c, r, hc, h1, rfl, h2, h3, trivial, hr⟩

/-- **A named stop from a null answer**: the site is a call of the stage, and the run is at its exit. -/
theorem NullFrom.stop {l : Label} {r st : MachineState} {G : Stage} {exit : MachineState → Prop} (h : NullFrom s0 l r)
    (hs : LibSite.c l r.pc exit ∈ G.libs) (hr : Reaches r st) (he : exit st) : StageStop G s0 st :=
  .lib hs he (h.answered hr)

/-! ## The allocations of the C library -/

/-- **The answers in RAX by which the allocation `l` of the C library tells of a failure**: a code that is not `0` in EAX for
`posix_memalign`, the pointer `0` for the others. -/
@[expose] def allocFails (l : Label) (v : BitVec 64) : Prop := if l = "posix_memalign" then v.setWidth 32 ≠ 0 else v = 0

/-- **At `r` the allocation `l` has just told of a failure**, for a call that a possible run from `s0` makes and that returns to `r`'s program
counter. -/
@[expose] def FailedFrom (s0 : MachineState) (l : Label) (r : MachineState) : Prop :=
  ∃ c, CallsAt s0 l r.pc c ∧ Reaches c r ∧ rspOf r.data = rspOf c.data + 8#64 ∧ allocFails l (reg r.data .rax)

/-- **A failed call of `calls` makes the run's stop one of `Stp`**: from a return `r` of the call, where `G` tells of the failure, to
`raw_vec::handle_error` with a layout (`FailStop`). A call is its function and its return address. -/
@[expose] def FailNames (G : Label → MachineState → Prop) (Stp : MachineState → Prop) (calls : List (Label × Int64)) : Prop :=
  ∀ c ∈ calls, ∀ r st, r.pc = c.2 → G c.1 r → Reaches r st → FailStop st → Stp st

/-- **The stage of code whose only named ends are its failed allocations** `calls`, each before `raw_vec::handle_error`. -/
@[expose] def failStage (calls : List (Label × Int64)) : Stage where
  libs := calls.map fun c ↦ ⟨c.1, c.2, allocFails c.1, VecExit, fun _ _ ↦ True⟩
  subs := []

theorem NullFrom.failed {l : Label} {r : MachineState} (h : NullFrom s0 l r) (hl : l ≠ "posix_memalign") : FailedFrom s0 l r := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  exact ⟨c, h1, h2, h3, by unfold allocFails; rwa [ite_eq_right hl]⟩

theorem FailNames.stop {G : Label → MachineState → Prop} {Stp : MachineState → Prop} {calls : List (Label × Int64)} (h : FailNames G Stp calls)
    {l : Label} {e p : Int64} (hc : (l, e) ∈ calls) {r st : MachineState} (hpc : r.pc = e) (hp : p = e) (hG : G l ⟨r.data, p⟩)
    (hr : Reaches r st) (hs : FailStop st) : Stp st := by
  subst hp hpc
  exact h _ hc r st rfl hG hr hs

theorem FailNames.sub {G : Label → MachineState → Prop} {Stp : MachineState → Prop} {calls calls' : List (Label × Int64)} (h : FailNames G Stp calls)
    (hs : ∀ c ∈ calls', c ∈ calls) : FailNames G Stp calls' := fun c hc ↦ h c (hs c hc)

/-- **The stops of the stage of `calls`, each with its cause.** -/
theorem FailNames.stage {calls : List (Label × Int64)} {Stp : MachineState → Prop} (hS : ∀ st, StageStop (failStage calls) s0 st → Stp st) :
    FailNames (FailedFrom s0) Stp calls := fun _ hc r _ hpc ⟨c, h1, h2, h3, h4⟩ hr hs ↦
  hS _ (.lib (List.mem_map_of_mem hc) hs ⟨c, r, hpc ▸ h1, h2, hpc, h3, h4, trivial, hr⟩)

/-- **The run's stop from `s0`**: a named stop of the stage `G`, or any stop entry where `c` fails. `c` is a condition on the call's sizes, such
as those that the code asserts. -/
@[expose] def StopIf (G : Stage) (c : Prop) (s0 st : MachineState) : Prop := StageStop G s0 st ∨ (¬ c ∧ AtStop st)

theorem StopIf.named {G : Stage} {c : Prop} {st : MachineState} (h : StopIf G c s0 st) (hc : c) : StageStop G s0 st :=
  h.resolve_right fun h ↦ h.1 hc

theorem StopIf.weaken {G : Stage} {c c' : Prop} {st : MachineState} (h : StopIf G c s0 st) (hc : c' → c) : StopIf G c' s0 st :=
  h.imp_right fun h ↦ ⟨fun h' ↦ h.1 (hc h'), h.2⟩

/-- **A named stop of a later part of the run** is one of a stage that has the part's calls, callees and dispatches, and its callees of `dtors`. -/
theorem _root_.ProverAsm.Runtime.StageStop.up {G G' : Stage} {s1 st : MachineState} (h : StageStop G s1 st) (hr : Reaches s0 s1)
    (hl : ∀ x ∈ G.libs, x ∈ G'.libs) (hs : ∀ x ∈ G.subs, x ∈ G'.subs) (hd : ∀ x ∈ G.disps, x ∈ G'.disps)
    (ht : ∀ x ∈ G.dtors, x ∈ G'.dtors := by exact fun _ h ↦ h) : StageStop G' s0 st := by
  cases h with
  | lib mem at_ answered =>
    obtain ⟨c, r, h1, h2⟩ := answered
    exact .lib (hl _ mem) at_ ⟨c, r, ⟨hr.trans h1.1, h1.2⟩, h2⟩
  | sub mem call entry ends => exact .sub (hs _ mem) (hr.trans call) entry ends
  | claim mem arrives at_ run null => exact .claim (hd _ mem) (hr.trans arrives) at_ run null
  | record mem call entry run at_ => exact .record (ht _ mem) (hr.trans call) entry run at_

/-- **A contract with its stops named** (`StopIf`, from the call's entry). -/
@[expose] def SpecNamed (G : Stage) (c : Prop) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ StopIf G c ⟨m, entry⟩ st) ⟨m, entry⟩

/-- **The stops of a run from `s0` in `calls`, or where `c` fails, or off the runs from `s0`**: the run takes the last one away. -/
theorem StopIf.of_run {c : Prop} {calls : List (Label × Int64)} {P : MachineState → Prop}
    (h : Eventually (step1 Host.exe) (fun st ↦ P st ∨ (StopIf (failStage calls) c s0 st ∨ ¬ Reaches s0 st)) s0) :
    Eventually (step1 Host.exe) (fun st ↦ P st ∨ StopIf (failStage calls) c s0 st) s0 :=
  (eventually_reaches h).mono fun _ ⟨h, hr⟩ ↦ h.imp_right fun h ↦ h.resolve_right fun h ↦ h hr

/-- `FailNames` for a run whose stops are those of `StopIf`. -/
theorem FailNames.stopIf {c : Prop} {calls : List (Label × Int64)} :
    FailNames (FailedFrom s0) (fun st ↦ StopIf (failStage calls) c s0 st ∨ ¬ Reaches s0 st) calls :=
  FailNames.stage fun _ h ↦ .inl (.inl h)

/-- **From an allocation's return `r` to the end**: a run that may end at `raw_vec::handle_error` only when the call failed (`C`), and a name for
that end. -/
theorem alloc_then {C : Prop} {P : MachineState → Prop} {r : MachineState}
    (h : Eventually (step1 Host.exe) (fun s ↦ P s ∨ (C ∧ FailStop s)) r) (hn : C → ∀ s, Reaches r s → FailStop s → P s) :
    Eventually (step1 Host.exe) P r :=
  (eventually_reaches h).mono fun s ⟨h, hr⟩ ↦ h.elim id fun ⟨c, hs⟩ ↦ hn c s hr hs

/-- The part of the run after a call that did not fail. -/
theorem alloc_done {C : Prop} {P : MachineState → Prop} {r : MachineState} (h : Eventually (step1 Host.exe) P r) :
    Eventually (step1 Host.exe) (fun s ↦ P s ∨ (C ∧ FailStop s)) r := h.mono fun _ ↦ Or.inl

end

end ProverAsm.Runtime
