import ProverX64V3Clmul.Execute.WalkMem.Handlers
import ProverX64V3Clmul.Execute.WalkMem.WalkRecord
import ProverX64V3Clmul.Execute.SegWalk.Worker
import ProverAsm.Heavy

/-!
# C6.01: the rows that the two walks leave

`RowEmission`: the serial walk leaves the rows of its recorded steps, from its code and its callees' contracts; the walk of a segment meets the worker's contract in the run
of one claim, from its code.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Pool.FinishCall (RowSetIn)
open ProverX64V3Clmul.Runtime

/-- C6.01 (`execute.rs`, `trace.rs`; `WalkMem.Contract`, `SegRun.Worker.OutRows`).
The completed serial events are computed by the walk, not supplied by a row witness.
`record` takes the pre-increment counters, preserves per-table order, and supplies all the
KECCAK counts/placed words/fill. `RowSetIn` checks initialized 24/16/176-byte rows,
including chunk crossings; `InsMatch` ties flags to the instruction at the source PC.
The segmented arm uses the private count/row relation before merge, not serial counters.
Both parts have the placed code and the callees' contracts as premises: without them they are false of a host that has
other code there. The second part is `SegWalk.walk_claim`: the walk in the run of one claim, from the states that the worker
has (`WalkIn`, `WalkModel`).
The first part's run returns or ends at a failed allocation. Where the model's walk gives an error it may also end at a capacity overflow (`FailStop`).
The first part takes three facts of the caller:
- `K.Held = RowsHeld`: the kit reads the rows and the lanes as memory has them (`SeedCallAt.held`; `fixedKit _ rowsHeld`, `tightKit`). Of a kit whose
  `Held` says nothing the end is false;
- the steps before the walk are of the program: none at the run's first walk (`es = []`, `AtFirstWalk`), and at each call from a state that a pass
  of `segments::run` reaches by `Frozen.P06.steps_at_walk`. The record has a count for each instruction only;
- `WalkMem.WalkIn stop x`: a `Stop::At` names one of the run's streams, and the run's lists are within its steps (`Serial.AtWalk.walkIn`, `walkIn_reached`). -/
def RowEmission [Host] (K : ProverX64V3Clmul.Execute.WalkMem.MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  (∀ kw, Placed ExecuteMem.code kw →
    (∀ H, (∀ p, H p → InHole p) → ProverX64V3Clmul.Execute.WalkMem.WalkMemCallees (rt.holed H) S) →
    K.Held = ProverX64V3Clmul.Execute.WalkMem.RowsHeld →
    ∀ σ plan prog x es stop bl tb, (∀ e ∈ es, e.pc.toNat < plan.prog.size) → ProverX64V3Clmul.Execute.WalkMem.WalkIn stop x →
    ProverX64V3Clmul.Runtime.SpecOrFail (Kraken.label! ExecuteMem.entryLabel)
      (ProverX64V3Clmul.Execute.WalkMem.WalkMemPre K rt S σ plan prog x es stop bl tb)
      (fun _ ↦ ∃ e, walk plan stop x.2.2 x.1 x.2.1 = .error e)
      (fun m m' ↦ ProverX64V3Clmul.Execute.WalkMem.WalkMemPost K rt S σ plan prog x es stop bl m m' ∧
        ∀ b m1 r1 ks1, walk plan stop x.2.2 x.1 x.2.1 = .ok (b, m1, r1, ks1) →
          let recd := ProverAsm.Model.Trace.record (es ++ walkEmits plan prog stop x.2.2 x.1 x.2.1)
            ⟨ProverAsm.Model.Trace.RowSet.new, Array.replicate plan.prog.size 0, Array.replicate m1.used 0⟩
          RowSetIn m'.dmem (reg m .rcx + 48#64) recd.rows.toTables)) ∧
  ∀ (k kD : Nat) (F : List Region) (S0 T : Nat) (tb : BitVec 64) (R W Z : BitVec 64 → Prop) (m0 : MachineData)
    (d0 : DataMem) (reads : BitVec 64 → Prop)
    (Ent : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop),
    ProverX64V3Clmul.Hints.ClaimTable F S0 R W Z m0 d0 → Placed SegmentsSegment.code k → Placed TraceRowSetRowSet.code kD →
    ProverX64V3Clmul.Execute.SegWalk.CalleeCode → ProverX64V3Clmul.Hints.DlogPlaced → rt.budget + 6128 ≤ T →
    let E := onceCfg (ProverX64V3Clmul.Hints.tableCellZ Z) F rt S0 tb R W m0
    ProverX64V3Clmul.Execute.SegRun.SegWalkE E (ProverX64V3Clmul.Execute.SegWalk.Kit.workerKit reads Ent) E.rt T

theorem RowEmission_holds [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S : Nat) : RowEmission K rt S := by
  refine ⟨fun kw hp hC hK σ plan prog x es stop bl tb hes hin m P ↦ ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 ↦ SegWalk.walk_claim h1 h2 h3 h4 h5 h6⟩
  refine (WalkMem.walk_mem_spec' hp hC σ plan prog x es stop bl tb hin m P).mono fun st h ↦ ?_
  rcases h with ⟨h1, h2, h3⟩ | h
  · exact .inl ⟨h1, h2, h3, fun _ _ _ _ hw ↦ h3.recorded hK hes hin.sizes.steps P hw⟩
  · exact .inr h

#guard_axioms RowEmission_holds

end Deployment.C6.Target
