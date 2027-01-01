module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.P05P0910
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderNew
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Standard

/-!
# C5.08: `leanvm_prover_prove` through the commitment and `ood_sample`

`ProverFV.Draft.C5.JointReturn`. The text is `(∀ [Host], ∀ a : JointCall, …) ∧ ∃ H : Host, JointRoutes`: it has no premise outside the fields of `JointCall`, which the tool does not list as premises,
so the premises of the call are written here as `+` checks at the one stop, `call`, the entry of `leanvm_prover_prove` (`P05P0910.lean`'s `proveSym`, directive 0, the first arrival: the cold call).

The fields and what checks them:

- `shim`, `body`, `alloc`, `new`, `standard`, `finish`, `code` (`Placed` of `leanvm_prover_prove`, of `prove_execution`, of the allocator's shim and of the commitment's three callees; `CodePlaced commitCode`): the placements.
- `abi` (`EntryPre S0 Sw n 1 x R σ0.own buf cap init ra`): RSP modulo 16, DF, the input (`InputAt`, decoded from RDI), `ValidInput`.
- `image` (`CallImage`), `runtime` (`RuntimeAt`), `stack`, `space`, `bcmp` (`BcmpSpecDf`), `witness` (the executor's run of `x`): no check written, or a model choice or a contract.
- `hole` (`HoleUnmapped init.dmem`): checked. The arm `admitted` (`WarmPre`): no check written.

The text's claims (`jointRun`, `JointRoutes`) are conclusions: the record's three calls are not stops of this row.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC5_08 : Row :=
  let call : StopReq := { id := "call", sym := some proveSym, directive := some 0 }
  { id := "C5.08", thm := "ProverFV.Draft.C5.JointReturn", work := ["C5.08"], stops := [call]
    premises :=
      [ ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.shim: Placed LeanvmProverProve.code ke" "call" ProverX64V3Clmul.Prove.LeanvmProverProve.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.body: Placed CpuProveExecution.code k" "call" ProverX64V3Clmul.Prove.CpuProveExecution.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.alloc: Placed RustcRustAlloc.code ka" "call" ProverX64V3Clmul.Isa.RustcRustAlloc.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.new: Placed MerkleBuilderNew.code kn" "call" ProverX64V3Clmul.Commit.MerkleBuilderNew.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.standard: Placed AdditiveNttF64Standard.code ks" "call" ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.finish: Placed MerkleBuilderFinish.code kf" "call" ProverX64V3Clmul.Commit.MerkleBuilderFinish.code,
        { codePlaced with name := "+ JointCall.code: CodePlaced commitCode" },
        { name := "+ JointCall.abi: RSP ≡ 8 mod 16", stops := ["call"], check := fun c ↦ c.at "call" fun s ↦ (verdictOf ((s.reg .rsp).toNat % 16 == 8) s!"rsp = {(s.reg .rsp).toNat}", "") },
        { name := "+ JointCall.abi: DF clear", stops := ["call"], check := fun c ↦ c.at "call" fun s ↦ (verdictOf (dfB s) "DF set", "") },
        onInput "+ JointCall.abi: InputAt R m0 rdi x (inputAtB)" fun s D ↦ inputAtB s (s.reg .rdi) D,
        onInput "+ JointCall.valid: ValidInput x, 1 ≤ x.rho ≤ 4 (validInputB)" fun _ D ↦ validInputB D.x && decide (1 ≤ D.x.rho) && decide (D.x.rho ≤ 4),
        { name := "+ JointCall.hole: HoleUnmapped init.dmem", stops := ["call"], check := fun c ↦ c.at "call" fun s ↦ (verdictOf (fits s.dataRegions && holeB s) "a data region meets the hole", "") },
        .notChecked "+ JointCall.image: CallImage proveImage σ0 tb o n 1 R buf cap init" "check not written (LinkOk, FileAt, LoaderAt, HeldApart)",
        .notChecked "+ JointCall.runtime: RuntimeAt rt σ0 tb cell o S0 Sw init σ0.own" "check not written",
        .notChecked "c1:admitted" "check not written (the warm entry: M, P and the pool's state)",
        .notChecked "+ JointCall.bcmp: BcmpSpecDf S0" "a contract over all states",
        .notChecked "+ JointCall.witness: x.execution = .ok e ∧ witness? x.prog x.input e = some W" "the statement's executor on the decoded input: no check written" ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
