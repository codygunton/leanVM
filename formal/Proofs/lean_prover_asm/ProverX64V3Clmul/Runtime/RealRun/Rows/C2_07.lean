module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.StartState
public import ProverAsm.Commit.X64.Absorb.CodePlaced

/-!
# C2.07: the commitment's real sink

`Deployment.C2.C207Sink`. One stop: directive 3267 of `prove_execution` (`commit_keeping`'s start, the state `m` of `CommitPre`, as C5.04 has it). The variables:

- `rt : Runtime`: free; `S = 40000`, `S0`, `Ss`: stacks of the model, chosen by the row; `σ`, `T`, `pool`, `wp`, `cell`, `sc`: of `Pool.lean`; `msg`: read off the frame (`Commit.lean`)
- the first claim's other variables (`pin`, `σ`, `d`, `cx`, `a`, the state `m` of a call of the walk, `first`, `xs`, `w`, `k`): the ghosts of the sink's job and the arguments of a claim that a worker makes. **No stop of the main thread is that call**, so
  the premises on them (`c1:…`) are `not checked`, with the reason; the premises on `m` at the commitment's start are checked. The second claim (`∃ k, Placed code k ∧ …`) is the conclusion.

-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

def rowC2_07 : Row :=
  let a := proveAt 3267
  { id := "C2.07", thm := "Deployment.C2.C207Sink", work := ["C2.07"], stops := [a]
    premises := List.flatten [
      [{ name := "CodePlaced", check := fun c ↦ c.onHost fun h ↦ letI : Host := h
        (verdictOf (ProverAsm.Commit.X64.Absorb.absorbCode.all placedB) "a function of absorbCode is not placed", s!"{ProverAsm.Commit.X64.Absorb.absorbCode.length} functions") }],
      [.notChecked "CallocSpec" "a contract over all states"],
      [.notChecked "MemsetSpec" "a contract over all states"],
      [.notChecked "MemcpySpec" "a contract over all states"],
      [.notChecked "le" "free: rt.budget and S0, chosen by the row"],
      [.notChecked "le#2" "free: Ss, chosen at least absorbStack S0"],
      commitPrePremises "CommitPre." a.id oodStack,
      [atStop a.id "le#3" (fun _ ↦ decide (8 ≤ oodStack)) (fun _ ↦ "") "S = 40000"],
      Start.readImage a.id,
      [.notChecked "c1:PinStart.DispatchRt" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:PinStart.KeptOff" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:PinStart.BuilderKe" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:PinStart.forall" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:PinStart.forall#2" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:PinStart.forall#3" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:PinStart.FreshK" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:PinStart.forall#4" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:PinStart.Or" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:PinStart.HoleKept" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread"],
      [.notChecked "c1:KeepCtx.hh" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:KeepCtx.hb" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:KeepCtx.hc" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:KeepCtx.hl" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:KeepCtx.hπ" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:KeepCtx.hword" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:KeepCtx.hlh" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:KeepCtx.hrows" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread"],
      [.notChecked "c1:FlagsGap.NoWrap" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread", .notChecked "c1:FlagsGap.forall" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread"],
      [.notChecked "c1:forall" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread"],
      [.notChecked "c1:c1:pre.SinkCallPre*" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread"],
      [.notChecked "c1:c2:lt" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread"],
      [.notChecked "c1:c2:le" "the state of a claim of the sink on a worker (the arguments of a call of the walk: its registers, the job's ghosts pin, cx, a and the runtime state the walk chooses), not a stop of the recorded main thread"] ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
