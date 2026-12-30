module

public import ProverAsm.Contract.Prove.TopoIf
public import ProverX64V3Clmul.Execute.ExecOnce.SegRunPost
public import ProverX64V3Clmul.Execute.ExecOnce.TopoHist
import ProverAsm.Heavy

/-!
# `execute_once`'s history, with or without the fact that `TOPOLOGY` is set (x86-64)

For the shared memory `ExecVocab.topoIf V b`:

- `topoIf_stable`: `VStable`;
- `Since.topoIf`: the history, which does not speak of the fact;
- **`SegRunStep.topoIf`**: `segments::run`'s step, which says `TOPOLOGY` at its return, whatever the call gives. So a return of `execute_once` without a run has it too.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.End (HeapBlock)

public section

variable [Kraken.Labels] {V : ExecVocab} {b : Bool}

theorem topoIf_stable (hV : VStable V) : VStable (V.topoIf b) := by
  cases b with
  | false => exact hV
  | true => exact ⟨fun h h1 h2 h3 h4 h5 h6 h7 ↦ hV.sets h.1 h1 h2 h3 h4 h5 h6 h7⟩

/-- The history does not speak of the fact. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.Since.topoIf {σ0 r : RtState} {H0 H Hq : BitVec 64 → Prop} {m0 : MachineData} {F0 : HeapBlock → Prop} {d : DataMem} (h : Since V σ0 H0 m0 F0 r d H Hq) :
    Since (V.topoIf b) σ0 H0 m0 F0 r d H Hq := by
  cases b with
  | false => exact h
  | true => exact ⟨h.held, h.same, h.grow, h.live, h.keeps, h.writes, h.frees⟩

/-- **`segments::run`'s step leaves `TOPOLOGY` detected**, whatever the call gives. -/
theorem SegRunStep.topoIf {rt : Runtime} {S T : Nat} {σ σ' : RtState} {H H' : BitVec 64 → Prop} {bl nb : List Region} {m m' : MachineData}
    (h : SegRunStep V rt S σ σ' H H' T bl nb m m') : SegRunStep (V.topoIf b) rt S σ σ' H H' T bl nb m m' := by
  cases b with
  | false => exact h
  | true =>
    have s := h.step
    exact ⟨⟨s.post, s.own, s.live, s.keeps, s.df, s.hole, ⟨s.state, T, h.topo⟩, s.grow, s.next, s.nextFrees⟩, h.threads, h.topo, h.out, h.apart, h.stack⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.topoIf_stable
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.SegRunStep.topoIf
