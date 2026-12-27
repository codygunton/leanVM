module

public import ProverAsm.Commit.X64.Keep.CallPlan
public import ProverX64V3Clmul.Ntt.Transform.Plan3
import ProverAsm.Heavy

/-!
# `transform`'s first call, from `.L…_22` to the transpose or the gathered passes

`first_call_plan2`: from `commit_keeping`'s start, the machine reaches a stop, or in `transform`'s first invocation
directive 196 (`c196`, the transpose) or 430 (`c430`, the gathered passes), with the plan computed. It joins
`first_call_plan` with `Pre.s106_196`, which adds no stop. The premises are `first_call_plan`'s.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k kt : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx}

/-- **From `commit_keeping`'s start to `c196` or `c430` of `transform`'s first invocation**: under `first_call_plan`'s
premises, a stop, the machine at directive 196 with the facts `P196`, or at directive 430 with `P430`. There `e` is the
state at `transform`'s entry, with the call's precondition `Pre`. -/
theorem first_call_plan2 (hp : NativeRustcX64.Placed code k)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code kt)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hcx : KeepCtx cx T lanes m0 msg)
    {Sn Sd Sa : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSr : Sr + 8 ≤ S) (hfr : 624 ≤ Sr)
    {j : JPins → SinkJob} {Jb : JPins → BitVec 64 → Prop} {H : JPins → DataMem → List (BitVec 64 × Nat)}
    (hJR : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) →
      SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg (j pin) (Jb pin) (H pin)
        (firstJ cx σ0 T sc lanes m0 msg pin)) :
    Eventually (step1 Host.exe) (fun s => (∃ pin e σ lines,
        FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin e ∧
        DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 e.data ∧
        (∀ p, InRange pin.buf (8 * winWords m0 pin.b) p → ¬ (j pin).Fresh p) ∧
        let c := firstInvocation rt Sr Ss σ T pool wp cell { sc with lines := lines } m0 msg pin (j pin) (Jb pin)
          (H pin) e.data
        ProverX64V3Clmul.Ntt.Transform.Pre c ∧
          ((∃ g, At2 kt e.data ProverX64V3Clmul.Ntt.Transform.fsz c.Out (fun _ _ => False)
              ProverX64V3Clmul.Ntt.Transform.c196 c.P196 g s) ∨
            ∃ g, At2 kt e.data ProverX64V3Clmul.Ntt.Transform.fsz c.Out (fun _ _ => False)
              ProverX64V3Clmul.Ntt.Transform.c430 c.P430 g s)) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  refine (first_call_plan hp hpt h hcx hSn hnew hSd hstd hSa hmal hSr hfr hJR).bind fun _ hs => ?_
  rcases hs with ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, g, hA⟩ | hstop
  · exact (hc.s106_196 hpt hA).mono fun _ hg => .inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, hg⟩
  · exact .done _ (.inr hstop)

end

end

#guard_axioms first_call_plan2

end ProverAsm.Commit.X64.Keep
