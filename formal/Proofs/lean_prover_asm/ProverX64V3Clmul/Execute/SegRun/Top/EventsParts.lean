module

public import ProverX64V3Clmul.Execute.SegRun.Top.EventsWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.EventsLaunch
public import ProverX64V3Clmul.Execute.SegRun.Top.ClaimsJoin
import ProverAsm.Heavy

/-!
# The three clauses of the completed events, in the forms that the proofs have (x86-64)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The three event clauses of P.06 in the forms that are proved.** This is NOT the frozen `completedEvents`, and P.06 is not closed by it: the frozen text is unchanged and separate.
Each line is a difference from the frozen text.
- All: `workerCode`, `PinnedCalleePlacement`, the alignments of `.LCPI195_0` and `TABLE` as in the frozen text; stops are main's `AllocAbort` (clause 1, 2) and `JoinStop` (clause 3, wider than the frozen `ClaimStop`).
- Clause 1: no premise on the direction flag; clauses 2 and 3: `LibDf` for the frozen `DfKept`, so `bcmp` and the two setups return with the flag clear.
- Clause 1: new premise `WalkMem.WalkIn stop x` (question I); `K.Held = EventsAt` dropped (unused).
- Clause 2: `SeedDispatchEnv c` replaced by `∃ W, c.E = topoEnv W` and `ReadsOff c` (`SeedDispatchEnv` contradicts `ReadsOff`: it writes `TOPOLOGY` and reads it).
- Clause 2: `StartPre c` for `SegRunPre`, `RoOff c`, `PoolRest` (entry arm only): the caller's entry facts; `LoopBy s` for `CountsBy s`; no `steps = 0`.
- Clause 2: `ScratchDtpoff off`, `NoWrap (addrOf topologyLabel) 20`, the alignments of `runRoData`, `lcpi0`, `lcpi1`: facts of the linked file; `extraCode ⊆ fns.map Prod.snd`: the inventory has the extra bodies.
- Clause 2: stack facts `libcStack + 6128 ≤ Sc`, `Sc + workerFrame ≤ workerStack`, `Sc + workerFrame + drainFrame + 232 ≤ c.S + walkFrame`, with `Sc` a claim's stack.
- Clause 2: a later pass is `Head c s es bl σ tb entry`, not `Base`, `GoOk`, `ObjsAt`; the conclusion also gives `PoolAt` at the launch.
- Clause 3: `extraCode ⊆ fns.map Prod.snd`; `IN_TASK` clear (warm arm); the scratch line written by the environment (cold arm); `ClaimRoom'` (160 bytes more) for `ClaimRoom`.
- Clause 3: still `SeedDispatchEnv`, for which the `PoolHeld` facts of `finish` cannot be asked (`not_readsOff`).
- Not covered: the three clauses are about one given call each; no theorem here links them to the actual caller or the released binary. -/
def EventsParts [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  WalkClause fns rt libcStack workerStack tls cell off ∧ LaunchClause fns rt libcStack workerStack tls cell off ∧ ClaimsJoin fns rt libcStack workerStack tls cell off

/-- **The three forms hold together.** See `EventsParts` for what they differ in from the frozen text. -/
theorem eventsParts [Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {libcStack workerStack off : Nat} {tls cell : BitVec 64} :
    EventsParts fns rt libcStack workerStack tls cell off :=
  ⟨walkClause, launchClause, claimsJoin⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.eventsParts
