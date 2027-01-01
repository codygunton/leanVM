module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# A job whose claims never stop

`RunsLiveJob` is `KeepsLiveJob` without the stop: each claim returns. The jobs that allocate nothing have it, so the
inline path of their dispatch (`inline_spec`) adds no stop.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **A job whose claims return**, each with the live blocks of `KeepsLiveJob`. -/
def RunsLiveJob [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  CellsGot T tbs off → ∀ c, ClaimOf T job.tasks c → ∀ σ lines m,
    JobPre rt S T tbs off job cell Inv J Ready H c σ lines m →
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' c m st.data ∧
        RtStep rt T tbs off σ lines σ' lines' m st.data ∧ JobHeap σ' T tbs off lines' H st.data.dmem ∧
        NewLiveIn σ σ' T lines lines' []) ⟨m, job.entry⟩

end

end ProverX64V3Clmul.Runtime
