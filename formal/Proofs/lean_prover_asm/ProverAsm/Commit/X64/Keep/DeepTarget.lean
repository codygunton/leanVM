module

public import ProverAsm.Commit.X64.Keep.PubStart
public import ProverX64V3Clmul.Ntt.Transform.Whole
import ProverX64V3Clmul.Ntt.Transform.DpOpen
import ProverAsm.Heavy

/-!
# C4.06: the deep pass and `hand_over` of the commitment's `transform`

`DeepAndHandOver` is the run from directive 842 of `transform` to its return, for the arguments and the Merkle sink of
`commit_keeping`. `DeepAndHandOver_holds` proves it from the parts of `transform_exact`.
-/

namespace Deployment.C4.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters ProverX64V3Clmul.Ntt.Transform ProverAsm.Commit.X64.Keep

@[expose] public section

/-- C4.06 — `ntt/encode.rs::transform` and `ntt/deep.rs::DeepPass::run`.
Start at 842, the returned pre-deep state after replication or its no-op path (C4.05).
`MidEnd` tracks selection of the deep job at 1021 or separate hand-over at 1160, including the
path that omits deep work. The frame/captures distinguish in-place and deferred scratch delivery.
The real Keep window at entry supplies the sink/body, stack and footprint, not a generic sink.
The return has the exact effective defer and plan (`ExactPlanAt`) and the returned effects at this specialization.

Open: the ends of the claims. `AtStop` is the place where a run can end, not the cause. It has the failed allocations,
which are ends of the program, and also each panic of a claim: a layout or capacity overflow, an index or a borrow check,
a division by zero, and the `resume_unwind` of a dispatch. This row does not prove that those panics do not occur. -/
def DeepAndHandOver [Host] : Prop :=
  ∀ (c : Call) (Ss k Sc St Sg Sr : Nat) (σ0 : RtState) (sc0 : Scratches) (mCommit : MachineData)
      (msg : List K) (b w : Nat) (buf : BitVec 64) (pin : JPins) (mid : MachineState),
    c.exe = Host.exe → c.a = keepArgs mCommit msg b w buf →
    (∃ cx flags, c.j = readJobP cx σ0 c.T sc0 4 mCommit msg pin flags) →
    c.J = readJ mCommit 4 pin → c.H = readHeap 4 mCommit pin →
    c.Parts Ss k Sc St Sg Sr → c.Entry c.inTask →
    ProverAsm.Contract.Commit.TransformPreOnce InHole Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell
      c.sc c.a c.j c.J c.H c.m0 →
    SinkSpec c.rt Ss c.a.sink c.j c.J c.H → c.j.Steps → c.j.Composes c.J c.H →
    (∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) →
    c.AtM k c.inTask c842 (fun _ => True) mid →
    Eventually (step1 Host.exe) (fun sel => c.MidEnd k c.inTask sel ∧
      Eventually (step1 Host.exe) (fun st => AtStop st ∨
        c.Returned st ∧ ExactPlanAt c.T c.a (reg c.m0 .rdi) st.data.dmem) sel) mid

end

public section

theorem DeepAndHandOver_holds [Host] : DeepAndHandOver := by
  intro c Ss k Sc St Sg Sr σ0 sc0 mCommit msg b w buf pin mid _ _ _ _ _ H E hP hsink hst hC hfr h
  have hr : ∀ st, AtStop st ∨ c.Returned st →
      AtStop st ∨ c.Returned st ∧ ExactPlanAt c.T c.a (reg c.m0 .rdi) st.data.dmem :=
    fun _ => Or.imp_right fun h => ⟨h, h.2.2.2.2⟩
  refine (Call.s842_1021 E.pre H.code E.itOk E.arg E.offShared E.inl E.pub E.caller E.callerPool h).mono fun sel h =>
    ⟨h, Eventually.mono ?_ hr⟩
  rcases h with h | ⟨h1, h2⟩
  · exact H.hand (.atStop H.finish) E hP (fun _ h => h) hsink hst hC hfr rfl h
  · exact H.deep (.atStop H.finish) E hP (fun _ h => h) hst hC hfr rfl (H.deepOpen E hP (.atStop H.finish) hsink hst hC hfr) h1 h2

end

#guard_axioms DeepAndHandOver
#guard_axioms DeepAndHandOver_holds

end Deployment.C4.Target
