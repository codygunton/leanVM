import ProverEnd.P0910OnLoaded
import ProverAsm.Heavy

/-!
# P.09 and P.10 in a process that loaded a checked file: the corrected text against the landed one

`Deployment.P09.Target.p09OnLoaded` is the text of both rows for a loaded file (form B), word for word the statement
`ProverAsm.Wave0.Build.BuildOnLoaded` (`ProverEnd/P0910OnLoadedStatement.lean`) under its file's opens, so `ProverAsm.Wave0.Build.p09OnLoaded`
proves it. `Deployment.P10.Target.p10OnLoaded` is the same text.
-/

namespace Deployment.P09.Target

open ProverAsm.Wave0.Build
open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Trace)
open ProverEnd

/-- **P.09 in a process that loaded a checked file**: the window at 1856, or a stop of the build before the window with its claim. The text was corrected on 31 December
2026. It is `Deployment.P09.Target.p09` with the code, the link and the image from two checks on a layout and a file (`structuralOkExt`,
`proverFileOk`) and the loader's rule (`BytesLoaded`) in place of the placed code and `LegalCall`'s image.

**The reason.** The text that was fixed first (`drafts/wave0/Build.lean:354`, `Shim/P0910/Frozen.lean`) starts at 118 for every state with `Entry`
and can not be proved from its premises (`P09Gaps`: the whole run's code, the stacks, the whole image `proveImageAll`, `BuildRest`; see
`Deployment.P09.Target.p09`).

**Where it is weaker than the first text.** One execution from the shim's entry, not every state at 118; more premises: the two checks and the
loader's rule (that the real file passes them is not shown), `ProcessAt`, `CallRest`, `RuntimeContracts`, `LibDf`, `GetenvDbgProfSpec`, the stacks
`max (budget + 128448) (2 * budget + 9936) ≤ b.S` and `budget + 51888 ≤ Sw`, the check `pathMaskFileOk`, `HrkCallsOn`, a valid input with rate 1
to 4 on which the statement's executor halts; more ends (`EarlyBack`, `LateBack`, `RunStop`, and `start` without random bytes: `StartRefusedAt`,
`StartEndlessAt`, `StartBlockedAt`); `TraceAt` and `LinkOk` say less.

**Where it is stronger.** No placed code, link or image is a premise: they follow from the checks. `P09Gaps`' clauses and `Entry` are
conclusions at 118; `PoolPlaces` says more.

**Limit:** a stop excludes, at the places from the last cut up to it, the next cut with its claim, not the cut's address: a run that is at
1856, 2009 or 2656 without the claim there and fails an allocation later meets this theorem's stop arm. Excluding the address needs the
library's stopping contracts (`SpecOrStop`) to keep the caller's frame up to the stop, which they do not say.

**Limit:** `LibDf`'s field `topology` is `TOPOLOGY`'s setup contract with the stop entries as its only ends other than the return. It is
false where a request to the system gets no answer (it never returns, or gives `EINTR` for ever), where `/proc/self/mountinfo` has no end, or
where a cgroup v1 `cpu` hierarchy is mounted at `/` (std then takes the parent of `/` for ever), until that contract gets named ends for these
(`TRUST-2.md`, point 4). -/
def p09OnLoaded : Prop :=
  ∀ {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `_hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) (_hok : proverFileOk spec lay X bs = true) (_hmask : pathMaskFileOk spec lay X bs = true),
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
      {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog} {md : SegRun.Top.SegMode} {r : Nat → MachineState}
      -- How much is said of a stop in `segments::run`: `.any` asks nothing, `.alloc` asks `eventsFit x.adv = true`.
      (_hmd : md.Ok x.adv)
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input, and the statement's executor halts on it.
      (_hv : ProverAsm.Statement.ValidInput x) (_hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
      -- `r` is one execution from the entry, which goes on as long as the machine can step.
      (_hr : Trace r) (_h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
      -- The five functions for random bytes: what holds if a call returns. Not that it returns, nor that it succeeds.
      {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64} (_hL : ProverAsm.Runtime.Hrk.HrkCallsOn r b.rt b.rt.budget e V), BuildOrStartEnd md C₀ b tb off cd M t x (replayFactsOf hex) V e r

theorem p09OnLoaded_eq : Deployment.P09.Target.p09OnLoaded = ProverAsm.Wave0.Build.P09OnLoaded := rfl

theorem p09OnLoaded_holds : Deployment.P09.Target.p09OnLoaded := ProverAsm.Wave0.Build.p09OnLoaded

#guard_axioms p09OnLoaded_eq
#guard_axioms p09OnLoaded_holds

end Deployment.P09.Target

namespace Deployment.P10.Target

/-- **P.10 in a process that loaded a checked file**: from the window, the join at 2009 and the packet at 2656 and 2658, or a stop of the build
after the cuts it passed and before the next one with its claim. The text was corrected on 31 December 2026; it is P.09's (`Deployment.P09.Target.p09OnLoaded`), with the reason and the
comparison given there.

**Limit:** a stop excludes, at the places from the last cut up to it, the next cut with its claim, not the cut's address: a run that is at
1856, 2009 or 2656 without the claim there and fails an allocation later meets this theorem's stop arm. Excluding the address needs the
library's stopping contracts (`SpecOrStop`) to keep the caller's frame up to the stop, which they do not say.

**Limit:** `LibDf`'s field `topology` is `TOPOLOGY`'s setup contract with the stop entries as its only ends other than the return. It is
false where a request to the system gets no answer (it never returns, or gives `EINTR` for ever), where `/proc/self/mountinfo` has no end, or
where a cgroup v1 `cpu` hierarchy is mounted at `/` (std then takes the parent of `/` for ever), until that contract gets named ends for these
(`TRUST-2.md`, point 4). -/
def p10OnLoaded : Prop := Deployment.P09.Target.p09OnLoaded

theorem p10OnLoaded_eq : Deployment.P10.Target.p10OnLoaded = ProverAsm.Wave0.Build.P10OnLoaded := rfl

theorem p10OnLoaded_holds : Deployment.P10.Target.p10OnLoaded := ProverAsm.Wave0.Build.p10OnLoaded

#guard_axioms p10OnLoaded_eq
#guard_axioms p10OnLoaded_holds

end Deployment.P10.Target
