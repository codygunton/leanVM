import ProverX64V3Clmul.Runtime.DispKit.Spec
import ProverX64V3Clmul.Runtime.DispKit.ColdHead
import ProverX64V3Clmul.Shim.C12.ReadyDispatch
import ProverAsm.Heavy

/-!
# C12.10: the fixed text against the landed one

`Deployment.C12.Target.<name>` is the fixed text of `drafts/targets/C12.10.lean`, word for word, under its file's imports and
opens. It is `ProverFVDraft.Runtime.<name>` by definition (`<name>_eq`), so the landed theorem proves it (`<name>_holds`).
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit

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

theorem readyDispatchSelection_eq [Host] {code : List Directive} {K : DispSite} (D : DispCode code K) (k : Nat)
    (c : DispCtx) (n Sd Sw : Nat) :
    Deployment.C12.Target.readyDispatchSelection D k c n Sd Sw = ProverFVDraft.Runtime.readyDispatchSelection D k c n Sd Sw := rfl

theorem readyDispatchSelection_holds [Host] {code : List Directive} {K : DispSite} (D : DispCode code K) (k : Nat) (c : DispCtx) (n Sd Sw : Nat) : Deployment.C12.Target.readyDispatchSelection D k c n Sd Sw :=
  ProverFVDraft.Runtime.readyDispatchSelection_holds D k c n Sd Sw

#guard_axioms readyDispatchSelection_eq
#guard_axioms readyDispatchSelection_holds

end Deployment.C12.Target
