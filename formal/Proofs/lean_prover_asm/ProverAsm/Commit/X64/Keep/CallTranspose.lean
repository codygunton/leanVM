module

public import ProverAsm.Commit.X64.Keep.CallPlan
public import ProverX64V3Clmul.Ntt.Transform.Tls0
public import ProverX64V3Clmul.Ntt.Transform.Transpose
import ProverAsm.Heavy

/-!
# `transform`'s first call, to its first call of `__tls_get_addr` on either branch

`first_call_transpose`: from `commit_keeping`'s start, the machine reaches a stop, or in `transform`'s first invocation
a call of `__tls_get_addr@PLT` that it has not run: the transpose's at directive 290 (`Call.AtTlsT`), or the gathered
passes' at 438 (`Call.AtTls`). It joins `first_call_plan` with `Pre.s106_196r`, `Pre.s196` and `Pre.s430`, which add no
stop. The premises are `first_call_plan`'s. The rows' bound that `Pre.s196` asks is `rwOf_le`: the commitment's rows
have at most `64` words. The theorem does not say which branch a run takes.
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

omit [Host] in
/-- `row_words` is at most `64`. -/
theorem rwOf_le (m0 : MachineData) : rwOf m0 ≤ 64 :=
  show X64.rowWordsOf (nLanesOf m0) ≤ 64 from Nat.min_le_right _ _

/-- **From `commit_keeping`'s start to the first call of `__tls_get_addr@PLT` in `transform`'s first invocation**: under
`first_call_plan`'s premises, a stop, or the machine before that call: at directive 290 with the transpose's closure in
the frame (`P290`), or at directive 438 with `P430`. RDI is the address of `IN_TASK`'s `tls_index` and RSP the frame's.
There `e` is the state at `transform`'s entry, with the call's precondition `Pre`. The call itself still needs that
`tls_index` mapped and not wrapping around. -/
theorem first_call_transpose (hp : NativeRustcX64.Placed code k)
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
          ((∃ g, c.AtTlsT kt g s) ∨ ∃ g, c.AtTls kt g s)) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  refine (first_call_plan hp hpt h hcx hSn hnew hSd hstd hSa hmal hSr hfr hJR).bind fun _ hs => ?_
  rcases hs with ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, g, hA⟩ | hstop
  · refine (hc.s106_196r hpt hA).bind fun _ h2 => ?_
    rcases h2 with ⟨g2, hA2⟩ | ⟨g2, hA2⟩
    · exact (hc.s196 hpt (Nat.le_trans (rwOf_le m0) (by decide)) hA2).mono fun _ hg =>
        .inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inl hg⟩
    · exact (hc.s430 hpt hA2).mono fun _ hg => .inl ⟨pin, e, σ, lines, hs, hrt, hfresh, hc, .inr hg⟩
  · exact .done _ (.inr hstop)

end

end

#guard_axioms first_call_transpose

end ProverAsm.Commit.X64.Keep
