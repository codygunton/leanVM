module

public import ProverX64V3Clmul.Runtime.DispKit.Spec
public import ProverX64V3Clmul.Runtime.DispKit.ColdHead

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

open ProverX64V3Clmul.DispKit

@[expose] public section

/-!
C12.10 · Sources: Runtime/DispKit/{Spec,InitInl,ColdHead}.lean. Reuse
ProverX64V3Clmul.DispKit.pub_specK for the ready-head walk and
ProverX64V3Clmul.DispKit.inl_doneU for the uninitialized-pool inline branch;
ProverX64V3Clmul.DispKit.poolSetupHead_of_cold prepares, but is not, a cold setup run.
-/

/-- C12.10 · At each actual ready dispatch head, the task/thread test selects the right
machine cut, not just an unclassified disjunction. Frame, IN_TASK and ready pool facts come
from AtHeadK and its caller, with no initial readiness assumption on lazy tables. The
separate cold-head-to-ready producer and its case-specific returning witnesses are open.
-/
def readyDispatchSelection [Host] {code : List Directive} {K : DispSite}
    (D : DispCode code K) (k : Nat) (c : DispCtx) (n Sd Sw : Nat) : Prop :=
  NativeRustcX64.Placed code k → Sd + drainFrame + 8 ≤ c.S → Sw + 8 ≤ c.S →
  FutexWakeSpec Sw → ∀ (lines : Nat → BitVec 64 × Nat) (σ : RtState) st,
    AtHeadK K k c σ lines n st →
    Eventually (step1 Host.exe) (fun u ↦
      (2 ≤ n ∧ 2 ≤ c.X.T ∧ AtDrain K k c n Sd st.data u) ∨
      ((n < 2 ∨ c.X.T < 2) ∧ AtInl K k c D.rs st.data u)) st

end

end ProverFVDraft.Runtime
