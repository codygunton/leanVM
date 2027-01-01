module

public import ProverAsm.Contract.Commit.Room
import ProverAsm.Heavy

/-!
# A trampoline's contract with a set of stops

`JobSpecTo Stp` is `JobSpec` with `Stp` for the stop entries. `Stp` empty says that no claim stops. `ClaimNull calls` says that a claim stops only
where one of `calls` failed (`ClaimEnds.lean`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverAsm.Contract.Commit.Room (SpecVia)

@[expose] public section

/-- **The trampoline's contract (`JobSpec`) with its stops in `Stp`.** -/
def JobSpecTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  CellsGot T tbs off → ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecVia Stp job.entry (JobPre rt S T tbs off job cell Inv J Ready H c σ lines)
    (fun m m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' c m m' ∧ RtStep rt T tbs off σ lines σ' lines' m m' ∧
      JobHeap σ' T tbs off lines' H m'.dmem)

end

public section

variable [Host] {Stp Stp' : MachineState → Prop} {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
  {H : DataMem → List (BitVec 64 × Nat)}

/-- With each stop entry as a stop it is `JobSpec`. -/
theorem jobSpecTo_atStop : JobSpecTo AtStop rt S T tbs off job cell Inv J Ready eff Same H ↔ JobSpec rt S T tbs off job cell Inv J Ready eff Same H :=
  Iff.rfl

theorem JobSpecTo.mono (h : JobSpecTo Stp rt S T tbs off job cell Inv J Ready eff Same H) (hs : ∀ st, Stp st → Stp' st) :
    JobSpecTo Stp' rt S T tbs off job cell Inv J Ready eff Same H :=
  fun hc c hcl σ lines m hm ↦ (h hc c hcl σ lines m hm).mono fun _ h ↦ h.imp_right (hs _)

end

end ProverAsm.Runtime
