import ProverAsm.Layout.X64.Build.D3.Site
import ProverAsm.Heavy

/-!
# C2.06, the `run` job: the statements of `run_jobAt` and `run_site`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.C2.Target

section

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.D3
open ProverAsm.Witness.X64.Tramp.Run (RunEnv runCalls)

/-- **C2.06, the claims of the `run` job.** The text was not fixed in advance: it repeats the landed statement.

At the build's dispatch, each claim of `witness::run`'s job writes the blocks of its tasks in the column and reads only the job's bytes, and it
stops only where one of its two `calloc`s failed (`JobAt`, `runCalls`). The linear step is a placed callee here. It assumes the facts that the build has
made before the dispatch (`RunOk`). -/
def runJobClaims : Prop :=
  ∀ [Host] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {m0 s : MachineData}
    {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {k i : Nat}, Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code k →
    ∀ {kL kLin S'' Sd : Nat}, Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL → Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin →
    ∀ {e : RunEnv}, RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s → e.data = rspOf m0 + 928#64 → e.slots = 50 →
    (reg s .rbx).toNat = e.nBlocks → (∀ q, InRange e.col (8 * (e.slots * e.n)) q → LooseF σ0 T sc fr m0 q) → rt.budget ≤ S'' →
    DrainSpecMachine rt Sd cell sc.off → HoleUnmapped s.dmem →
    JobAt (site3At i) rt S σ0 T pool wp cell sc m0 l fr σ Sd (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks) e.J
      (fun _ ↦ e.Rd) (blocksW (bufsRanges e.bufs)) e.eff (InRange e.col (8 * (e.slots * e.n))) (ClaimNull (runCalls k)) s

/-- **C2.06, the `run` dispatch in the build.** The text was not fixed in advance: it repeats the landed statement.

From the end of the build's part S3 (1856) under `BuildPreAt` and a ready pool, the run reaches the start of S4 (2009) with the column that
`witness::run` computes, on the pooled and on the inline path (`End3`), or stops where a `calloc` of a claim failed (`runCalls`). It assumes the
state at 1856 (`At3`). -/
def runDispatch : Prop :=
  ∀ [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
    {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop} {inp col pad : BitVec 64}
    {nInputs nLog padLen : Nat} {s : MachineState}, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    ∀ {kR kL kLin S'' Sd : Nat}, Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR →
    Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL → Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin →
    BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0 → rt.budget ≤ S'' → S'' + 2728 ≤ Sd → Sd + 768 ≤ S →
    ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328 → DrainSpecMachine rt Sd cell sc.off → LoneLib rt (sc.tbs 0) → HoleUnmapped m0.dmem →
    At3 none k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ inp col pad nInputs nLog padLen s →
    Eventually (step1 Host.exe) (fun st ↦ ClaimNull (runCalls kR) st ∨ ∃ σ1 l1, End3 none k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr
      Ex σ inp col nInputs nLog s.data σ1 l1 st) s

theorem runJobClaims_eq : runJobClaims = type_of% @ProverAsm.Layout.X64.Build.D3.run_jobAt := rfl

theorem runJobClaims_holds : runJobClaims := @ProverAsm.Layout.X64.Build.D3.run_jobAt

theorem runDispatch_eq : runDispatch = type_of% @ProverAsm.Layout.X64.Build.D3.run_site := rfl

theorem runDispatch_holds : runDispatch := @ProverAsm.Layout.X64.Build.D3.run_site

/-- **C2.06, the `run` job: its claims and its dispatch.** The row of the work plan names one text for the two statements above. -/
def runJob : Prop := runJobClaims ∧ runDispatch

theorem runJob_holds : runJob := ⟨runJobClaims_holds, runDispatch_holds⟩

end

#guard_axioms runJobClaims_eq
#guard_axioms runJobClaims_holds
#guard_axioms runDispatch_eq
#guard_axioms runDispatch_holds
#guard_axioms runJob_holds

end Deployment.C2.Target
