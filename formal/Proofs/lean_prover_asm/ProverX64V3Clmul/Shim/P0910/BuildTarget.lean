import ProverX64V3Clmul.Shim.P0910.Build
import ProverAsm.Heavy

/-!
# P.09 and P.10: the corrected text against the landed one

`Deployment.P09.Target.p09` is the text of both rows (form B of `drafts/w0-land/p0910/DECISION.md`, appendix 2), word for word the statement
`ProverAsm.Wave0.Build.BuildEach` (`Shim/P0910/BuildStatement.lean`) under its file's opens, so `ProverAsm.Wave0.Build.p09` proves it
(`p09_holds`). `Deployment.P10.Target.p10` is the same text: P.09's part is the window at 1856, P.10's the join at 2009 and the packet at 2656 and
2658. The texts that were fixed first are `ProverAsm.Wave0.Build.Frozen.P09` and `.P10` (`Shim/P0910/Frozen.lean`).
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
open ProverX64V3Clmul.DispKit (Trace)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt Seen)

/-- **P.09: one execution of Prove comes to the build's start, and from there to the window at 1856**, or a stop of the build before the window
with its claim (`CutOrStop`); or it is at no state at 118 with `BuildStart`, and Prove returned, or it is at a listed state, or `start` got no random
bytes: they were refused, are asked again for ever, or a request has no answer (`BuildOrStartEnd`). The text was corrected on 31
December 2026.

**The reason.** The text that was fixed first (`drafts/wave0/Build.lean:354` for `P09`, `:470` for `P10 := BuildReturn true`,
ported word for word in `Shim/P0910/Frozen.lean`) starts at directive 118 of `prove_execution`, for every state with `Entry`. It can not be
proved from its premises: the run from 118 needs, at 118, clauses that the fixed text does not give (`P09Gaps`, `P10Gaps`: the placed code of the
whole run, the stacks of `ColdLibs`, the link, bytes and mapping of the whole image `proveImageAll` where `Entry` speaks of `proveImage`, the
clauses of `BuildRest`, `TABLES` built for P.09). `p09_frozen` and `p10_frozen` derive the fixed texts from the landed run with exactly these
clauses as hypotheses.

**Where it is weaker than the first text.** It starts at the entry of the C shim `leanvm_prover_prove`, for one execution `r` from there, not
at 118 for every state with `Entry`: it says nothing of a state at 118 that the execution does not reach with `BuildStart`. It has more
premises: the legal call of the shim (`LegalCall`), the library's contracts and stacks (`ProveLibraryDf`, with `LibDf`, `GetenvDbgProfSpec`,
`h1`–`h3`), the tables' label at a nonzero address (`hT0`), the contracts of the five functions for random bytes on the execution (`HrkCallsOn`), the
path's constant at the entry (`PathMaskAt`), the executor's read-only objects (`ExecOnlyAt`), the statement's executor halting with its replay's
facts, and `md.Ok x.adv`. It has more ends: Prove's return before `cpu::prove`'s call (`EarlyBack`), its return with status 18 (`LateBack`), the
stops of `RunStop`, and the three ends of `start` without random bytes (`StartRefusedAt`, `StartEndlessAt`, `StartBlockedAt`). Two constants say less than
at the frozen base `eb503720c489`: `TraceAt` (the bytecode counts' buffer a `Vec32At`, alignment 4) and `LinkOk` (tables of equal bytes may share
an address).

**Where it is stronger.** The clauses of `P09Gaps` and `P10Gaps` are conclusions at 118 (`BuildStart`), not premises, and `Entry` is a
conclusion too. `PoolPlaces` says more (`words : WordsOff`), at 118, 2656 and 2658.

**Limit:** a stop excludes, at the places from the last cut up to it, the next cut with its claim, not the cut's address: a run that is at
1856, 2009 or 2656 without the claim there and fails an allocation later meets this theorem's stop arm. Excluding the address needs the
library's stopping contracts (`SpecOrStop`) to keep the caller's frame up to the stop, which they do not say.

**Limit:** `LibDf`'s field `topology` is `TOPOLOGY`'s setup contract with the stop entries as its only ends other than the return. It is
false where a request to the system gets no answer (it never returns, or gives `EINTR` for ever), where `/proc/self/mountinfo` has no end, or
where a cgroup v1 `cpu` hierarchy is mounted at `/` (std then takes the parent of `/` for ever), until that contract gets named ends for these
(`TRUST-2.md`, point 4). -/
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
    (_h1 : b.rt.budget + 6128 ≤ Sc) (_h2 : Sc + SegRun.workerFrame ≤ Sw) (_h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (_I : LegalCall b x R tb cell off M t) (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (_hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (_hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (_hr : Trace r) (_h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The five functions for random bytes: what holds if a call returns. Not that it returns, nor that it succeeds. `_hmask`: 16 bytes of a constant are as in the file.
    {V : Seen} {e : BitVec 64} (_hL : HrkCallsOn r b.rt b.rt.budget e V) (_hmask : PathMaskAt b.m0.dmem),
    BuildOrStartEnd md C₀ b tb off cd M t x Rp V e r

theorem p09_eq [Host] : Deployment.P09.Target.p09 = ProverAsm.Wave0.Build.P09 := rfl

theorem p09_holds [Host] : Deployment.P09.Target.p09 := ProverAsm.Wave0.Build.p09

#guard_axioms p09_eq
#guard_axioms p09_holds

end Deployment.P09.Target

namespace Deployment.P10.Target

/-- **P.10: from the window, the join at 2009, the packet at 2656 and, after the trace's drop, at 2658**, or a stop of the build after the cuts
it passed and before the next one with its claim. The text was corrected on 31 December 2026; it is P.09's (`Deployment.P09.Target.p09`), one statement for both rows, with the reason
and the comparison given there.

**Limit:** a stop excludes, at the places from the last cut up to it, the next cut with its claim, not the cut's address: a run that is at
1856, 2009 or 2656 without the claim there and fails an allocation later meets this theorem's stop arm. Excluding the address needs the
library's stopping contracts (`SpecOrStop`) to keep the caller's frame up to the stop, which they do not say.

**Limit:** `LibDf`'s field `topology` is `TOPOLOGY`'s setup contract with the stop entries as its only ends other than the return. It is
false where a request to the system gets no answer (it never returns, or gives `EINTR` for ever), where `/proc/self/mountinfo` has no end, or
where a cgroup v1 `cpu` hierarchy is mounted at `/` (std then takes the parent of `/` for ever), until that contract gets named ends for these
(`TRUST-2.md`, point 4). -/
def p10 [Host] : Prop := Deployment.P09.Target.p09

theorem p10_eq [Host] : Deployment.P10.Target.p10 = ProverAsm.Wave0.Build.P10 := rfl

theorem p10_holds [Host] : Deployment.P10.Target.p10 := ProverAsm.Wave0.Build.p10

#guard_axioms p10_eq
#guard_axioms p10_holds

end Deployment.P10.Target
