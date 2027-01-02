module

public import ProverAsm.Runtime.X64.FailStop
public import Bridge.ProverAsm.Statement.Runtime.SetupEnds

/-!
# The named stops of a stage, each with its cause

A stage of the prover (a run of `prove_execution` from one place to another, a callee, a setup) may stop only where a
call that it makes has failed. `StageStop G s0 st` says which: the stage `G` lists the calls that may fail
(`LibSite`: the function, the call's return address, the answers that are a failure, the named exit that the stage
then comes to, and why the answer failed), its callees with their own named ends (`SubSite`), its dispatches whose
claims may fail (`ClaimSite`), and its callees in which a claim may register the destructor of a thread-local (`dtors`). For a function of
the C library the failure is the answer itself; for one of our functions (`__rust_alloc`) it is a failed call of the
C library inside it (`Stage.FailedIn`). A cause is a call that a possible run from the stage's start makes, with the
answer that it returned, as `Answered` (`SetupEnds.lean`) says it of `POOL`'s setup.

A stop entry that is no `StageStop` (a panic, a capacity overflow, a claim's panic raised again) is not a named stop:
a statement with `StageStop` in the place of `AtStop` refutes it. A callee whose own ends are not given yet has the
ends `False` (`SubSite.none`): no stop inside it is a named stop until then.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **The function `l` answered `C` in RAX, for the reason `why`, on a possible run from `s0` to `st`**: the run makes
the call of `l` that returns to `e` at `c`, comes to its return `r` with an answer in RAX that meets `C`, `why c r`
holds, and the run goes on to `st`. RAX is read whole: a failed allocation answers the pointer `0`. -/
def AnsweredVia [Host] (s0 : MachineState) (l : Label) (e : Int64) (C : BitVec 64 → Prop)
    (why : MachineState → MachineState → Prop) (st : MachineState) : Prop :=
  ∃ c r, CallsAt s0 l e c ∧ Reaches c r ∧ r.pc = e ∧ rspOf r.data = rspOf c.data + 8#64 ∧ C (reg r.data .rax) ∧
    why c r ∧ Reaches r st

/-- **A call of a stage that may fail**: the function `callee`, the call's return address `ret`, the answers in RAX
that are a failure (`fails`), the named exit that the stage comes to after it (`exit`), and why the answer failed,
from the call's entry to its return (`why`): nothing more for a function of the C library. -/
structure LibSite where
  callee : Label
  ret : Int64
  fails : BitVec 64 → Prop
  exit : MachineState → Prop
  why : MachineState → MachineState → Prop

/-- **A callee of a stage with its own named ends** `Ends c st`, for the call entered at `c`. -/
structure SubSite where
  entry : Label
  Ends : MachineState → MachineState → Prop

/-- **A claim's stop after one of `calls` failed**: from a state `r` at the call's return, with an answer in RAX that is a failure, the code
runs to the call's exit `st`, and the host allows that a request for memory is refused. The call is named by its function and its return address.

**It does not say that the dispatch's run passed through `r`.** Other workers write between a claim's segments, and a call of the C library
is a step of its contract there. So no run of the machine's code links the dispatch's opening to `r`. `PoolInitEnd.start` has the same limit. -/
def ClaimNull [Host] (calls : List LibSite) (st : MachineState) : Prop :=
  ∃ s ∈ calls, ∃ r, r.pc = s.ret ∧ s.fails (reg r.data .rax) ∧ Reaches r st ∧ s.exit st ∧ Host.refuses

/-- **The stops of claims that may register the destructor of a thread-local**: one of `calls` failed, or the C library ended the process
(`LibAbort`), as it had no memory for the record. Both have their cause: a request got none (`Host.refuses`). -/
abbrev ClaimStop [Host] (calls : List LibSite) (st : MachineState) : Prop := ClaimNull calls st ∨ (LibAbort st ∧ Host.refuses)

/-- **A dispatch of a stage whose claims may fail**: `start`, a place that the stage's run to the dispatch passes, and the calls by which a
claim can fail. The claims run on the pool's workers or on the caller's own thread. -/
structure ClaimSite where
  start : Int64
  calls : List LibSite

/-- **A stage**: its calls that may fail, its callees with their own named ends, its dispatches whose claims may fail, and its callees `dtors` in which a claim may register the destructor of a
thread-local: there the C library ends the process if it has no memory for the record. -/
structure Stage where
  libs : List LibSite
  subs : List SubSite
  disps : List ClaimSite := []
  dtors : List Label := []

/-- **The named stops of the stage `G` entered at `s0`**, each with its cause:

- `lib`: a call of the stage answered a failure, for its reason (`AnsweredVia`), and the run is at that call's
  named exit;
- `sub`: a possible run from `s0` entered a callee of the stage at `c`, and `st` is a named end of that call;
- `claim`: a possible run from `s0` came to a dispatch of the stage at `c` and goes on to `st`, where one of the dispatch's claims stops
  after a call of its own failed (`ClaimNull`);
- `record`: a possible run from `s0` entered a callee of `dtors` at `c` and goes on to `st`, where the C library ends the process (`LibAbort`). That memory was refused is
  not part of it, as in `LibAbort`. -/
inductive StageStop [Host] (G : Stage) (s0 st : MachineState) : Prop
  | lib {c : LibSite} (mem : c ∈ G.libs) (at_ : c.exit st) (answered : AnsweredVia s0 c.callee c.ret c.fails c.why st)
  | sub {d : SubSite} {c : MachineState} (mem : d ∈ G.subs) (call : Reaches s0 c) (entry : c.pc = Kraken.label! d.entry)
      (ends : d.Ends c st)
  | claim {d : ClaimSite} {c : MachineState} (mem : d ∈ G.disps) (arrives : Reaches s0 c) (at_ : c.pc = d.start) (run : Reaches c st)
      (null : ClaimNull d.calls st)
  | record {l : Label} {c : MachineState} (mem : l ∈ G.dtors) (call : Reaches s0 c) (entry : c.pc = Kraken.label! l) (run : Reaches c st)
      (at_ : LibAbort st)

/-- **A call of `G` failed between `c` and `r`**: the failure inside a function of ours that answers a failure
in its turn (`LibSite.through`). -/
def Stage.FailedIn [Host] (G : Stage) (c r : MachineState) : Prop :=
  ∃ s ∈ G.libs, AnsweredVia c s.callee s.ret s.fails s.why r

/-- **A function of the C library that answers `0` on failure**, the stage then at `exit`. -/
def LibSite.c (callee : Label) (ret : Int64) (exit : MachineState → Prop) : LibSite :=
  ⟨callee, ret, (· = 0), exit, fun _ _ ↦ True⟩

/-- **A function of ours that answers `0` because a call of its stage `G` failed** (`__rust_alloc`, whose stage
lists its calls of `malloc` and `posix_memalign`), the stage then at `exit`. -/
def LibSite.through [Host] (callee : Label) (ret : Int64) (G : Stage) (exit : MachineState → Prop) : LibSite :=
  ⟨callee, ret, (· = 0), exit, G.FailedIn⟩

/-- **The exit of a failed allocation of a `Vec`**: `raw_vec::handle_error` with a layout in RDI (`FailStop`). -/
abbrev VecExit [Host] : MachineState → Prop := FailStop

/-- **The exit of a failed allocation of a `Box` or an `Arc`**: `alloc::handle_alloc_error`, in a host whose allocator may refuse. -/
def BoxExit [Host] (st : MachineState) : Prop := st.pc = Kraken.label! handleAllocErrorLabel ∧ Host.refuses

/-- **A callee whose stops are those of its own stage `G`.** -/
def SubSite.stage [Host] (entry : Label) (G : Stage) : SubSite := ⟨entry, StageStop G⟩

/-- **A callee whose own ends are not given yet**: no stop inside it is a named stop. -/
def SubSite.none (entry : Label) : SubSite := ⟨entry, fun _ _ ↦ False⟩

end

end ProverAsm.Runtime
