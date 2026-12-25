module

public import ProverX64V3Clmul.Ntt.Transform.ValDpDefs
public import ProverX64V3Clmul.Ntt.Transform.ValDpLin
public import ProverX64V3Clmul.Ntt.Transform.ValHoTramp

/-!
# The deep pass's trampoline on the sink's route: its own code's part and the sink's part

With a sink (the plan fuses rows) the deep pass's job is dispatched on `drain`'s linearizable route, which asks that
the job's code realize the claims' steps (`StepsRealized`). As for the hand-over (`ValHoTramp`), `SinkTramp` splits
into the trampoline's own part (`TrampOwnPart`) and the sink's (`TrampSinkPart`).

- `Call.dpGuard`, `Call.dpReadyS`: the job's readiness: `SinkAdmissible`'s (`claimReady`) and a guard, the regions'
  words (`Deep.DArgs.E`), the sink's invariant, the window holding `Call.final`, the heap off the regions and the
  window;
- `Call.DpTrampOwn` (OPEN, producer: the code proof on `DeepDeepPassClosure0.code`, lane A's C4Own);
- `Call.DpTrampSink` (OPEN, producer: the sink's provider, the decision `Call.HoTrampSink` waits for);
- `Call.DpTramp.of_parts`: `SinkTramp` at the deep job from the two parts.

The sink's calls hand it the finished rows of blocks of `2^kL = 2^log_task` rows (`Call.kL_fuses`), so the witnesses
`x` and the sink's realization are the hand-over's.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime.StepsKit

@[expose] public section

section
variable [Host] (c : Call)

/-- **The readiness's guard**, for the job's table buffers `ev`, `tb`: the sink's invariant, the regions' words and
the window mapped (`Deep.DArgs.E`), the window holding `Call.final`, and the heap off the regions and the window. -/
def Call.dpGuard (ev tb : BitVec 64) (d : DataMem) : Prop :=
  c.j.Inv d ∧ ((c.dpArgs ev tb).E d ∧ c.WinAt c.final d) ∧
    ∀ p, ProverAsm.Statement.Commit.X64.HeapAt c.H d p →
      ¬ InRegions ((c.dpArgs ev tb).rs ++ [(c.dpArgs ev tb).win]) p

/-- **The deep job's readiness on the linearizable route**: `SinkAdmissible`'s and the guard. -/
def Call.dpReadyS (ev tb : BitVec 64) (cl : Claim) (d : DataMem) : Prop :=
  c.a.claimReady c.j c.kL cl d ∧ c.dpGuard ev tb d

/-- **The deep pass's trampoline's own part**, with `Sd` bytes of stack for the claims, the runtime and the
scratches at `σc` and `lines`, `drain` entered from `m`, for the own code `own w` of each realization `w` of the
sink's claims' steps: `TrampOwnPart` at the deep job. -/
def Call.DpTrampOwn (ev tb : BitVec 64) (Sd : Nat) (x : HoLinW) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) (own : SinkW x.Loc → Own x.Loc) : Prop :=
  ∀ w : SinkW x.Loc, SinkCodeSteps Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T (c.dpArgs ev tb).job.tasks
      c.a.firstRow c.kL (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS
      c.j.Same w.Rep w.Bl w.Rd w.Wr w.segs w.At →
    TrampOwnPart c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell x.L x.O x.steps x.l0 c.j.Same c.j.Inv
      ((c.dpArgs ev tb).bytes c.J) (c.dpReadyS ev tb) c.cellsF σc lines c.H m c.Ss c.a.sink c.j c.J c.a.firstRow
      c.kL (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) c.preS w (own w)

/-- **The deep pass's trampoline's sink part** (as `Call.HoTrampSink`): the route's own realization `w` of the sink's
claims' steps, with `TrampSinkPart` for the own code `own w`. -/
def Call.DpTrampSink (ev tb : BitVec 64) (Sd : Nat) (x : HoLinW) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) (own : SinkW x.Loc → Own x.Loc) : Prop :=
  ∃ w : SinkW x.Loc, SinkCodeSteps Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T (c.dpArgs ev tb).job.tasks
      c.a.firstRow c.kL (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS
      c.j.Same w.Rep w.Bl w.Rd w.Wr w.segs w.At ∧
    TrampSinkPart c.rt Sd c.T (c.dpArgs ev tb).job x.L x.O x.steps ((c.dpArgs ev tb).bytes c.J) c.cellsF σc lines
      c.H m c.J w (own w)

/-- **The deep pass's trampoline's part of `StepsRealized`**: `SinkTramp` at the deep job. -/
def Call.DpTramp (ev tb : BitVec 64) (Sd : Nat) (x : HoLinW) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  SinkTramp c.rt Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell x.L x.O x.steps x.l0 c.j.Same c.j.Inv
    ((c.dpArgs ev tb).bytes c.J) (c.dpReadyS ev tb) c.cellsF σc lines c.H m c.Ss c.a.sink c.j c.J c.a.firstRow
    c.kL (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) c.preS

variable {c}

/-- **The deep pass's claims' stacks are inside `drain`'s scratch stack** (`ClaimsPlaced` at its job, gap F3, as
`Call.HoClaimsPlaced`: what `CodeSteps.start` lacks, no fact that a caller can prove). -/
def Call.DpClaimsPlaced (c : Call) (ev tb : BitVec 64) (Sd : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop :=
  ClaimsPlaced Sd c.T c.sc.tbs c.sc.off (c.dpArgs ev tb).job c.cell ((c.dpArgs ev tb).bytes c.J) σc lines c.H m

/-- **`Call.DpTramp` from its two parts**, for the own code `own w` of the route's realization `w`. CONDITIONAL on
`Call.DpClaimsPlaced`. -/
theorem Call.DpTramp.of_parts {ev tb : BitVec 64} {Sd : Nat} {x : HoLinW} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {m : MachineData} {own : SinkW x.Loc → Own x.Loc}
    (ho : c.DpTrampOwn ev tb Sd x σc lines m own) (hs : c.DpTrampSink ev tb Sd x σc lines m own)
    (hpl : c.DpClaimsPlaced ev tb Sd σc lines m) :
    c.DpTramp ev tb Sd x σc lines m :=
  let ⟨w, sk, hw⟩ := hs
  ⟨w, own w, TrampSteps.of_parts sk (ho w sk) hw hpl, (ho w sk).heapOk⟩

end

#guard_axioms Call.DpTramp.of_parts

end

end ProverX64V3Clmul.Ntt.Transform
