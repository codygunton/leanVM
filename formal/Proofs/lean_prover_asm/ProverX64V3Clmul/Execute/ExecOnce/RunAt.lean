module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.RowsAt
public import ProverX64V3Clmul.Execute.ExecOnce.RunTrace
import ProverAsm.Heavy

/-!
# One call of Prove on each given execution, with the library that may refuse random bytes (x86-64)

**`prove_run_at`**: `prove_run` with `HrkLibc` in the place of `start`'s contract, as `pool_at_run_at`. On each modeled execution from Prove's entry there is a place `k` with `RunOut`, or with `StartRefusedAt`: a request at `i`, its return with the failure at `j`, the stop at `k`, `i < j < k`,
all in this execution. `RunOut` speaks of a possible run to `t' k`: its list is some list of states to it, as in `prove_run`.

**Open**: as in `RowsAt`, and the other premises of `prove_run`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open LeanVM LeanVM.Prover LeanVM.Semantics NativeRustcX64 ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open NativeRustc.ElfWitness (FlatSec Sizes)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Runtime.Hrk (HrkLibc)
open ProverAsm.Runtime.X64 (ReadOnlyLoaded TablesIn)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverX64V3Clmul.DispKit (Steps Trace)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt)
open scoped List

public section

variable [Host] {t' : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k0 ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64} {f : NativeRustc.Binary.Elf64.File}

/-- **`prove_run` on each given execution, where the system may refuse random bytes**: a place `k` with `RunOut`, or with a refusal at its places in `t'`. -/
theorem prove_run_at
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k0) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `t'` is one execution from Prove's entry.
    (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The file `f` has the statement's read-only tables, and its read-only bytes are in memory at the entry. `hT0`: `TABLES` is not at address 0.
    (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hF : ReadOnlyLoaded f b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ k, (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l (t' k) ∧ RunOut .any (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause C₀ b tb off cd S k0 ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∨ StartRefusedAt b V eno t' k :=
  prove_run_trace (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ ht hbase h0 (startOnTrace_of_file hl B hT0 hL I.image hT hF ht hbase) hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_at
