module

public import ProverAsm.Runtime.X64.BuildStage
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Contract.Layout.Build
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy

/-!
# The commitment's stage: its calls that may fail and its callees

`commitStage cd` is the stage (`StageStop`) of `prove_execution` from the build's end (2656) to the commitment's result
(3673), at the placement `cd`: the drop of the execution's trace, the start of the transcript, and `commit_keeping`.

- Its one `malloc` is the window's buffer (3496), before a `raw_vec::handle_error` (3487, `VecExit`).
- Its callees are in `commitCallees`. Four of them can stop at a failed allocation: the transcript's reserve, `new`, `standard` and
  `finish`. `transform` can stop there too, and with a pool also at a panic of a claim that is raised again. No row names the calls of
  these five yet, so their ends are `False` (`SubSite.none`).
- `commitPlaces cd` has the same calls, and for the five callees the ends that are proved now: the entry of a stop that a run from the
  call reaches (`SubSite.place`). It names the callee, not the cause.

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

/-- **The commitment's callees that can stop**, with the ends that `E` gives them: the transcript's `do_reserve_and_handle`, whose calls
are outside of 2656 to 3673; `MerkleBuilder::new` (3313); `AdditiveNttF64::standard` (3316); `transform` (3567); and
`MerkleBuilder::finish` (3633). -/
def commitSubs (E : Label → SubSite) : List SubSite :=
  [E ProverAsm.Statement.TranscriptTier.reserveSym, E ProverAsm.Contract.Commit.Merkle.newLabel,
    E ProverAsm.Statement.Commit.X64.standardLabel, E ProverAsm.Statement.Commit.X64.transformLabel,
    E ProverAsm.Contract.Commit.Merkle.finishLabel]

/-- The callees, with no end named yet. -/
def commitCallees : List SubSite := commitSubs SubSite.none

/-- **The commitment's stage** at `prove_execution`'s placement `cd`. -/
def commitStage [Host] (cd : Nat) : Stage where
  libs := commitMallocs.map fun d ↦ LibSite.c "malloc" (Host.addrOf (cd + (d + 1))) VecExit
  subs := commitCallees

/-- **The commitment's stage with the places of the callees' stops**: inside `transform` any stop entry, inside the other callees the entry
of a failed allocation. -/
def commitPlaces [Host] (cd : Nat) : Stage where
  libs := (commitStage cd).libs
  subs := commitSubs fun l ↦ SubSite.place l (if l = ProverAsm.Statement.Commit.X64.transformLabel then AtStop else AllocStop)

/-- The function that a call names: directly, or by its GOT slot; `none` for a call by a register. -/
def callee? : Directive → Option (Option Label)
  | .instr (.regular _ _ (.call (.rel (.sub (.label l) _)))) => some (some l)
  | .instr (.regular _ _ (.call (.mem ⟨_, _, .sub (.label l) _⟩))) => some (some l)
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

/-- The window's `malloc` is a call of the stage. -/
theorem commitStage_malloc [Host] {cd : Nat} : LibSite.c "malloc" (Host.addrOf (cd + 3497)) VecExit ∈ (commitStage cd).libs :=
  List.mem_cons_self

/-- **A named stop of the stage is one of `commitPlaces`.** -/
theorem StageStop.places [Host] {cd : Nat} {s0 st : MachineState} (h : StageStop (commitStage cd) s0 st) : StageStop (commitPlaces cd) s0 st := by
  cases h with
  | lib mem at_ ans => exact .lib mem at_ ans
  | sub mem _ _ ends =>
    simp only [commitStage, commitCallees, commitSubs, SubSite.none, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> exact ends.elim

end

#guard_axioms commit_calls
#guard_axioms StageStop.places

end ProverAsm.Runtime
