module

public import Spec.Prover.Witness
public import ProverAsm.Commit.X64.Keep.StackBudget
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.P05P0910
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderNew
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Standard

/-!
# C5.08: `leanvm_prover_prove` through the commitment and `ood_sample`

`ProverFV.Draft.C5.JointReturn`. The text is `(∀ [Host], ∀ a : JointCall, a.admitted → …) ∧ ∃ H : Host, JointRoutes`: it has no premise outside the fields of `JointCall` and `admitted`, which the tool does not
list as premises, so the premises of the call are written here as `+` checks at the one stop, `call`, the entry of `leanvm_prover_prove` (`P05P0910.lean`'s `proveSym`, directive 0, the first arrival: the cold call).

The fields and what checks them, with the ghosts of `P05P0910.lean` (`S0` is `callBudget`, `n` is the frame and `b.S`):

- `shim`, `body`, `alloc`, `new`, `standard`, `finish`, `grow`, `once` (`Placed`), `code` (`CodePlaced commitCode`): the placements.
- `abi` (`EntryPre S0 Sw n 1 x R σ0.own buf cap init ra`): RSP modulo 16, DF, the input (`InputAt`, decoded from RDI), `ValidInput`.
- `image` (`CallImage`) and `admitted` (`WarmPre`, the key `c1:admitted`): the parts of `callParts`. `CallImageOf.lean` proves `LegalCall` and `ProveInput` from them and the runtime's invariant, and `ProverEnd.warmPre_of_legal`
  proves `WarmPre`, with the image, from these two and `runtime`. At a first call there is no pool, so `M` is the dispatcher's own thread-locals.
- `stack`, `space`: the numbers, at the mapped stack below the frame. `Sw` is chosen.
- `hole`: the data regions of the record. `witness`: the executor's run of `x` and its steps, and that the committed size is at most `2 ^ 30`: the two tests of `witness?` that a run of the executor does not pass by itself (`isSome_witness?_iff`).
- `runtime` (`RuntimeAt`) and `bcmp` (`BcmpSpecDf`): contracts over all states, and the runtime's invariant, a model choice.

The text's claims (`jointRun`, `JointRoutes`) are conclusions: the record's three calls are not stops of this row.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC5_08 : Row :=
  let call : StopReq := { id := "call", sym := some proveSym, directive := some 0 }
  { id := "C5.08", thm := "ProverFV.Draft.C5.JointReturn", draft := true, work := ["C5.08"], stops := [call]
    premises :=
      [ ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.shim: Placed LeanvmProverProve.code ke" "call" ProverX64V3Clmul.Prove.LeanvmProverProve.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.body: Placed CpuProveExecution.code k" "call" ProverX64V3Clmul.Prove.CpuProveExecution.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.alloc: Placed RustcRustAlloc.code ka" "call" ProverX64V3Clmul.Isa.RustcRustAlloc.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.new: Placed MerkleBuilderNew.code kn" "call" ProverX64V3Clmul.Commit.MerkleBuilderNew.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.standard: Placed AdditiveNttF64Standard.code ks" "call" ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.finish: Placed MerkleBuilderFinish.code kf" "call" ProverX64V3Clmul.Commit.MerkleBuilderFinish.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.grow: Placed RawVecInnerFinishGrow.code kg" "call" ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code,
        ProverX64V3Clmul.Runtime.RealRun.placedAt "+ JointCall.once: Placed MerkleProgressClosure02.code kc" "call" ProverX64V3Clmul.Commit.MerkleProgressClosure02.code,
        { codePlaced with name := "+ JointCall.code: CodePlaced commitCode" },
        { name := "+ JointCall.abi: RSP ≡ 8 mod 16", stops := ["call"], check := fun c ↦ c.at "call" fun s ↦ (verdictOf ((s.reg .rsp).toNat % 16 == 8) s!"rsp = {(s.reg .rsp).toNat}", "") },
        { name := "+ JointCall.abi: DF clear", stops := ["call"], check := fun c ↦ c.at "call" fun s ↦ (verdictOf (dfB s) "DF set", "") },
        onInput "+ JointCall.abi: InputAt R m0 rdi x (inputAtB)" fun s D ↦ inputAtB s (s.reg .rdi) D,
        onInput "+ JointCall.valid: ValidInput x, 1 ≤ x.rho ≤ 4 (validInputB)" fun _ D ↦ validInputB D.x && decide (1 ≤ D.x.rho) && decide (D.x.rho ≤ 4),
        { name := "+ JointCall.hole: HoleUnmapped init.dmem", stops := ["call"], check := fun c ↦ c.at "call" fun s ↦ (verdictOf (fits s.dataRegions && holeB s) "a data region meets the hole", "") },
        onCallParts "+ JointCall.image: CallImage proveImage σ0 tb o n 1 R buf cap init" fun p ↦ p.startsWith "LinkOk" || p.startsWith "FileAt" || p.startsWith "LoaderAt" || p.startsWith "HeldApart",
        onCallParts "c1:admitted" fun _ ↦ true,
        stackLe "+ JointCall.space: S + 2936 + 8 + 1024 + frameSize ≤ n, with S := commitStack S0" (fun _ ↦ ProverAsm.Commit.X64.Keep.commitStack callBudget + 2936 + 8 + 1024) callStack,
        .notChecked "+ JointCall.stack: jobStack S0 ≤ Sw" "free: Sw, a stack of the model, chosen",
        .notChecked "+ JointCall.runtime: RuntimeAt rt σ0 tb cell o S0 Sw init σ0.own" "contracts over all states, and the runtime's invariant, a model choice",
        .notChecked "+ JointCall.bcmp: BcmpSpecDf S0" "a contract over all states",
        onInput "+ JointCall.witness: x.execution = .ok e ∧ witness? x.prog x.input e = some W" fun _ D ↦
          match LeanVM.Prover.Exec.execute D.x.prog D.x.input D.x.adv with
          | .ok e => match LeanVM.Prover.runSteps (LeanVM.Extraction.powIndex e.logMemorySize) (LeanVM.Extraction.powIndex D.x.prog.logSize) D.x.prog e with
            | some steps => decide (LeanVM.Prover.committedSizeOf D.x.prog.logSize e.logMemorySize (LeanVM.Prover.opCount steps) ≤ LeanVM.Prover.maxCommitted)
            | none => false
          | .error _ => false ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
