import ProverX64V3Clmul.Shim.P0910.Build
import ProverAsm.Heavy

/-!
# P.09 and P.10: the statement and the theorem that proves it

`Deployment.P09.Target.p09` is the text of both rows, word for word the statement
`ProverAsm.Wave0.Build.BuildEach` (`Shim/P0910/BuildStatement.lean`) under its file's opens, so `ProverAsm.Wave0.Build.p09` proves it
(`p09_holds`). `Deployment.P10.Target.p10` is the same text: P.09's part is the window at 1856, P.10's the join at 2009 and the packet at 2656 and
2658. `ProverAsm.Wave0.Build.Frozen.P09` and `.P10` (`Shim/P0910/Frozen.lean`) are other texts of the two rows, kept as a record.
-/

namespace Deployment.P09.Target

open ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Trace LibraryAnswers)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt Seen)

/-- **P.09: one execution of Prove comes to the build's start, and from there to the window at 1856**, or a stop of the build before the window
(`CutOrStopFirst`); or it is at no state at 118 with `BuildStart`, and Prove returned, or it is at a listed state, or `start` got no random
bytes: they were refused, are asked again for ever, or a request has no answer (`FirstOrStartEnd`).

**Why it starts at Prove's entry.** The run from directive 118 of `prove_execution` needs, at 118, facts that `Entry` does not give (`P09Gaps`, `P10Gaps`: the placed code of the whole run, the stacks of `ColdLibsDf`, the
link, bytes and mapping of the whole image `proveImageAll` where `Entry` speaks of `proveImage`, the clauses of `BuildRest`, `TABLES` built for P.09). From the entry of the C shim `leanvm_prover_prove` they are conclusions
at 118 (`BuildStart`), and so is `Entry`. So it speaks of one execution `r` from there, and says nothing of a state at 118 that the execution does not reach with `BuildStart`. A text that starts at 118 for every state with
`Entry` can not be proved from its premises (`Frozen.P09`, `Frozen.P10`; `p09_frozen` and `p10_frozen` derive them with exactly these facts as hypotheses).

**Premises.** The placed code, the link, and the executor's read-only objects (`ExecOnlyAt`); the legal call of the shim (`LegalCall`); the library's contracts and stacks (`ProveLibraryDf`, with `LibDf`, `LibraryAnswers`; `PassesFront`;
`GetenvDbgProfSpec`, `h1`–`h3`); the tables' label at a nonzero address (`hT0`); the contracts of the five functions for random bytes on the execution (`HrkCallsOn`), and the path's constant at the entry (`PathMaskAt`); the
statement's executor halts, with its replay's facts; and `md.Ok x.adv`.

**The other ends.** Prove's return before `cpu::prove`'s call (`EarlyBack`), its return with status 18 (`LateBack`), the stops of `RunStop`, and the three ends of `start` without random bytes (`StartRefusedAt`,
`StartEndlessAt`, `StartBlockedAt`).

**What is allowed at 118.** The bytecode counts' buffer has alignment 4, not 8 (`TraceAt`), and tables of equal bytes may share an address (`LinkOk`).

**First arrival.** Five addresses are those of the build's start (118), of the cuts 1856, 2009 and 2656, and of Prove's return (`WrongPlace`). From the last cut on, each place at the next cut's address before the one that the theorem names is inside a dispatch of the pool: the execution called `drain`, and the
end that `drain`'s contract names for the call has not come (`InDispatch`). Before the build's start the same holds for the five addresses, unless an end of the call came no later. Where the execution is at no state at 118 with `BuildStart`, it holds for the five addresses at each place before the first end of the call. So a run that is at
such an address without its claim outside the dispatches, and fails an allocation later, does not meet this theorem. For this, what is neither the prover's code nor a dispatch passes none of the five addresses, nor `drain`'s entry (premise `PassesFront`): the setups of `TOPOLOGY` and `POOL`, the stub of `__tls_get_addr`, `getenv` of `DBG_PROF`, and
each request for random bytes up to its return; and the return address is in neither the prover's code nor the C library's.

**Limits.** Inside a dispatch no place is excluded, as `drain`'s contract says where a dispatch ends, and not which addresses it passes. After the build's start nothing is said of the places at Prove's return address. The place at 2658 is one after 2656 with its claim, not the first one.

**The caller** follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). `LegalCall` has the same two facts; the premise is stated here so that a reader sees it. -/
def p09 [Host] : Prop :=
  ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
    {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}
    {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}
    -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
    (_hmd : md.Ok x.adv)
    -- The placed code.
    (_hl : ListPlaced) (_hm : MorePlaced) (_hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (_hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (_hpl : Placed ExecuteExecuteOnce.code k) (_hks : Placed SegmentsRun.code ks) (_hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (_L : BuildRunLink) (_E : LayoutSecs szs secs sp sq sv) (_hlk : ExecLink) (_hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (_hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (_B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The C library's answers.
    (_hA : LibraryAnswers b.rt b.rt.budget tb)
    (_h1 : b.rt.budget + 6128 ≤ Sc) (_h2 : Sc + SegRun.workerFrame ≤ Sw) (_h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (_I : LegalCall b x R tb cell off M t) (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (_hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (_hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step. `_hbase`: it is the host's thread.
    {r : Nat → MachineState} (_hr : Trace r) (_hbase : (r 0).data.fsBase = Host.tp) (_h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The five functions for random bytes: what holds if a call returns. Not that it returns, nor that it succeeds. `_hmask`: 16 bytes of a constant are as in the file.
    {V : Seen} {e : BitVec 64} (_hL : HrkCallsOn r b.rt b.rt.budget e V) (_hmask : PathMaskAt b.m0.dmem)
    -- What is neither the prover's code nor a dispatch passes none of five addresses (`WrongPlace`), nor `drain`'s entry. Of a dispatch nothing is asked but its contract.
    (_hP : PassesFront b cd tb off r e V),
    FirstOrStartEnd md C₀ b tb off cd Sw M t x Rp V e r

theorem p09_eq [Host] : Deployment.P09.Target.p09 = ProverAsm.Wave0.Build.P09 := rfl

theorem p09_holds [Host] : Deployment.P09.Target.p09 := ProverAsm.Wave0.Build.p09

#guard_axioms p09_eq
#guard_axioms p09_holds

end Deployment.P09.Target

namespace Deployment.P10.Target

/-- **P.10: from the window, the join at 2009, the packet at 2656 and, after the trace's drop, at 2658**, or a stop of the build after the cuts
it passed. It is P.09's (`Deployment.P09.Target.p09`), one statement for both rows; its premises and
its other ends are explained there.

**First arrival** and its limits are P.09's, for the cuts at 2009 and 2656.

**The caller** follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). `LegalCall` has the same two facts; the premise is stated here so that a reader sees it. -/
def p10 [Host] : Prop := Deployment.P09.Target.p09

theorem p10_eq [Host] : Deployment.P10.Target.p10 = ProverAsm.Wave0.Build.P10 := rfl

theorem p10_holds [Host] : Deployment.P10.Target.p10 := ProverAsm.Wave0.Build.p10

#guard_axioms p10_eq
#guard_axioms p10_holds

end Deployment.P10.Target
