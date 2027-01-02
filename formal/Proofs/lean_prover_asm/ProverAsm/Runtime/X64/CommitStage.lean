module

public import ProverAsm.Runtime.X64.BuildStage
public import ProverAsm.Runtime.X64.ClaimEnds
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Contract.Layout.Build
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderNew
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Standard
import ProverAsm.Heavy

/-!
# The commitment's stage: its calls that may fail and its callees

`commitStage` is the stage (`StageStop`) of `prove_execution` from the build's end (2656) to the commitment's result
(3673), at the placements `cd` of its code and `kn`, `ks`, `kf` of `new`, `standard` and `finish`: the drop of the execution's trace, the start of the transcript, and `commit_keeping`.

- Its one `malloc` is the window's buffer (3496), before a `raw_vec::handle_error` (3487, `VecExit`).
- `new`, `standard` and `finish` stop only where one of their own allocations fails (`newStage`, `standardStage`, `finishStage`).
- The transcript's reserve has the ends `False` here (`SubSite.none`). The start of the transcript (2950 to 3267) calls it, and its allocation can fail: `transcriptStage` (`Commit/X64/Ood/StageNamed.lean`)
  names these stops.
- `transform` has no allocation of its own. Its stops are those of a refused allocation of `calls` in its claims, on the caller's thread or on
  a worker, and the C library's end where a claim registers a destructor (`ClaimStop calls`).
- `commitPlaces` is the same stage with any stop entry inside `transform` (`SubSite.place`). It names the callee, not the cause.

The code from 2656 to 3673 calls `free`, `memcpy`, `duplex` and the trace's drop too. They have no stop. Two calls of `syscall` (2788 and
3464) are on paths that no run with a ready `TOPOLOGY` takes. `commit_calls` is the list of the calls between the two directives, read from
the pinned code. The transcript's eight calls of the reserve are outside of these directives, as are the calls of the panics.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **A callee with the ends `Stp` that a run from its call reaches**: the place of the stop, without the call that failed. -/
def SubSite.place [Host] (entry : Label) (Stp : MachineState → Prop) : SubSite := ⟨entry, fun c st ↦ Reaches c st ∧ Stp st⟩

/-- The commitment's calls of `malloc` in `prove_execution`'s own code (2656 to 3673), by directive: the window's buffer. -/
def commitMallocs : List Nat := [3496]

/-- **The stage of calls of the C library's allocations** at the placement `k`, each with its function and its directive, before a
`raw_vec::handle_error`. Each call returns to the next directive. -/
def allocStage [Host] (k : Nat) (calls : List (Label × Nat)) : Stage where
  libs := calls.map fun c ↦ LibSite.c c.1 (Host.addrOf (k + (c.2 + 1))) VecExit
  subs := []

/-- `MerkleBuilder::new`'s allocations: the nodes, the counters' outer box, a level's counters, the top level's counters. -/
def newAllocs : List (Label × Nat) := [("malloc", 39), ("malloc", 127), ("calloc", 189), ("calloc", 153)]

/-- `AdditiveNttF64::standard`'s allocations: the basis, the rows, the tables. -/
def standardAllocs : List (Label × Nat) := [("malloc", 21), ("malloc", 114), ("malloc", 292)]

/-- `MerkleBuilder::finish`'s allocation: the nodes from the cut up. -/
def finishAllocs : List (Label × Nat) := [("realloc", 45)]

/-- **The stages of `new`, `standard` and `finish`**, each at its placement. -/
def newStage [Host] (k : Nat) : Stage := allocStage k newAllocs

def standardStage [Host] (k : Nat) : Stage := allocStage k standardAllocs

def finishStage [Host] (k : Nat) : Stage := allocStage k finishAllocs

/-- **The commitment's stage with `T` for `transform`**, at the placements `cd` of `prove_execution` and `kn`, `ks`, `kf` of `new`,
`standard` and `finish`. Its callees are the transcript's `do_reserve_and_handle`, whose calls are outside of 2656 to 3673; `new` (3313);
`standard` (3316); `transform` (3567); and `finish` (3633). -/
def commitWith [Host] (T : SubSite) (cd kn ks kf : Nat) : Stage where
  libs := commitMallocs.map fun d ↦ LibSite.c "malloc" (Host.addrOf (cd + (d + 1))) VecExit
  subs := [SubSite.none ProverAsm.Statement.TranscriptTier.reserveSym, SubSite.stage ProverAsm.Contract.Commit.Merkle.newLabel (newStage kn),
    SubSite.stage ProverAsm.Statement.Commit.X64.standardLabel (standardStage ks), T,
    SubSite.stage ProverAsm.Contract.Commit.Merkle.finishLabel (finishStage kf)]

/-- **The commitment's stage**, `calls` the allocations of `transform`'s claims. -/
def commitStage [Host] (calls : List LibSite) : (cd kn ks kf : Nat) → Stage :=
  commitWith (SubSite.place ProverAsm.Statement.Commit.X64.transformLabel (ClaimStop calls))

/-- **The commitment's stage with the place of `transform`'s stops**: inside `transform` any stop entry. -/
def commitPlaces [Host] : (cd kn ks kf : Nat) → Stage := commitWith (SubSite.place ProverAsm.Statement.Commit.X64.transformLabel AtStop)

/-- The function that a call names: directly, or by its GOT slot; `none` for a call by a register. -/
def callee? : Directive → Option (Option Label)
  | .instr (.regular _ _ (.call (.rel (.sub (.label l) _)))) => some (some l)
  | .instr (.regular _ _ (.call (.mem ⟨_, _, .sub (.label l) _, _⟩))) => some (some l)
  | .instr (.regular _ _ (.call _)) => some none
  | _ => none

/-- The calls of `code` from directive `lo` to `hi`, each with its directive. -/
def callsIn (code : List Directive) (lo hi : Nat) : List (Nat × Option Label) :=
  (((code.drop lo).take (hi - lo)).zipIdx lo).filterMap fun (d, i) ↦ (callee? d).map fun l ↦ (i, l)

end

public section

/-- **The calls of `prove_execution` from 2656 to 3673**, without those of `duplex`, which has no stop. -/
theorem commit_calls : ((callsIn ProverX64V3Clmul.Prove.CpuProveExecution.code 2656 3673).filter
    (·.2 ≠ some ProverAsm.Statement.TranscriptTier.duplexSym)) =
    [(2657, some ProverAsm.Contract.Layout.dropTraceLabel), (2788, none), (3313, some ProverAsm.Contract.Commit.Merkle.newLabel),
      (3316, some ProverAsm.Statement.Commit.X64.standardLabel), (3464, none), (3487, some rawVecHandleErrorLabel),
      (3496, some "malloc@GOTPCREL"), (3567, some ProverAsm.Statement.Commit.X64.transformLabel), (3614, some "free@GOTPCREL"),
      (3630, some "memcpy@GOTPCREL"), (3633, some ProverAsm.Contract.Commit.Merkle.finishLabel)] := by
  decide +kernel

/-- The allocations that the code of `c` calls, each with its directive. -/
@[expose] def allocsIn (c : List Directive) : List (Label × Nat) :=
  (callsIn c 0 c.length).filterMap fun (i, l) ↦ [("malloc@GOTPCREL", "malloc"), ("calloc@GOTPCREL", "calloc"), ("realloc@GOTPCREL", "realloc")].lookup
    (l.getD "") |>.map fun (n : Label) ↦ (n, i)

/-- **All calls of `malloc`, `calloc` and `realloc` in the three callees' code.** `new` has one more, a `realloc` that its runs do not
reach: the outer box has the length of its capacity. -/
theorem callee_allocs :
    allocsIn ProverX64V3Clmul.Commit.MerkleBuilderNew.code = [("malloc", 39), ("malloc", 127), ("calloc", 153), ("calloc", 189), ("realloc", 220)] ∧
      allocsIn ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code = standardAllocs ∧
      allocsIn ProverX64V3Clmul.Commit.MerkleBuilderFinish.code = finishAllocs := by
  decide +kernel

section
variable [Host] {T : SubSite} {cd kn ks kf : Nat}

/-- The window's `malloc` is a call of the stage. -/
theorem commitWith_malloc : LibSite.c "malloc" (Host.addrOf (cd + 3497)) VecExit ∈ (commitWith T cd kn ks kf).libs :=
  List.mem_cons_self

theorem commitWith_new : SubSite.stage ProverAsm.Contract.Commit.Merkle.newLabel (newStage kn) ∈ (commitWith T cd kn ks kf).subs := by
  simp only [commitWith, List.mem_cons, true_or, or_true]

theorem commitWith_standard : SubSite.stage ProverAsm.Statement.Commit.X64.standardLabel (standardStage ks) ∈ (commitWith T cd kn ks kf).subs := by
  simp only [commitWith, List.mem_cons, true_or, or_true]

theorem commitWith_transform : T ∈ (commitWith T cd kn ks kf).subs := by
  simp only [commitWith, List.mem_cons, true_or, or_true]

theorem commitWith_finish : SubSite.stage ProverAsm.Contract.Commit.Merkle.finishLabel (finishStage kf) ∈ (commitWith T cd kn ks kf).subs := by
  simp only [commitWith, List.mem_cons, true_or, or_true]

/-- **A named stop of the stage is one of `commitPlaces`.** -/
theorem StageStop.places {calls : List LibSite} (hc : AllocExits calls) {s0 st : MachineState} (h : StageStop (commitStage calls cd kn ks kf) s0 st) :
    StageStop (commitPlaces cd kn ks kf) s0 st := by
  cases h with
  | lib mem at_ ans => exact .lib mem at_ ans
  | sub mem call entry ends =>
    simp only [commitStage, commitWith, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ends.elim
    · exact .sub commitWith_new call entry ends
    · exact .sub commitWith_standard call entry ends
    · exact .sub commitWith_transform call entry ⟨ends.1, ends.2.atStop hc⟩
    · exact .sub commitWith_finish call entry ends
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

end

end

#guard_axioms commit_calls
#guard_axioms callee_allocs
#guard_axioms StageStop.places

end ProverAsm.Runtime
