module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
public import ProverX64V3Clmul.Execute.ExecOnce.RunsProgOf
public import ProverAsm.Contract.Prove.Handoff.LayoutOn
import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
import ProverAsm.Heavy

/-!
# One execution of Prove, where a failed allocation of `layout_of` has its call in the same execution (x86-64)

**`prove_layout_on`**: an execution `r` from Prove's entry comes to an end before `prove_execution` (as in `prove_to_published_entry_called`), or to `prove_execution`'s entry. From this entry it comes to directive 69, and from there to 118, to 112 (the stack is too
large), or to an end of the call of `layout_of` that `r` makes after 69 (`LayoutOwn`). In that last case `own` says: `r` is at the call's entry, later at a failed allocation, and never returns from the call.

**Not said.** In `LayoutOwn`'s case `other` the call returned in `r`, and `r` is at a failed allocation that another run of the same call reaches before it returns. What comes after 118 is in `prove_run_own`; the two theorems are of the same execution, and each has its own places.
An end inside a setup or inside `segments::run`, before `prove_execution`, names a call that a possible run makes (`SetupStopIn`, `SegStopOf`); that `r` makes this call is not said. A failed allocation is said by the addresses of labels (`AllocAbort`). That no other stop entry has one of these addresses is not proved and not a premise.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd setupsEnd_of eventually_runsBy Trace)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **One execution of Prove up to 118, through `layout_of`'s call.** The premises are those of `prove_run` that are used up to there. -/
theorem prove_layout_on {r : Nat → MachineState}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- One execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ i, (ReturnK C₀ b tb x (r i) ∨ AllocAbort (r i) ∨
        ∃ σ m, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
          (SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (r i) ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ (r i))) ∨
      AtPublishedEntry Block b tb cell off (callMem tb M t) x (r i) ∧ ThroughLayout r b.rt (execStack b) cd (r i).data i := by
  obtain ⟨i, -, h⟩ := (prove_to_published_entry_called (C₀ := C₀) (Block := Block) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex).along_trace hr hbase h0
  refine ⟨i, h.symm.imp id fun ⟨h, _⟩ ↦ ⟨h, ?_⟩⟩
  obtain ⟨σ, program, bl, m, m1, y, es, P, C, A, -, hser, hP, hC, hat, -⟩ := h
  refine layout_at_execution (runCode hl hm hcd) L E B (runsProg_of_serial hv A.made hser hex Rp hparts hP (hC _ _ _)) A hat (fun e ks h ↦ ?_) hr hbase
  obtain rfl := Except.ok.inj (Prod.mk.inj ((hC _ _ _).symm.trans h)).1
  exact Array.toList_eq_nil_iff.2 (hser.noted_nil hv A.made hex)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_layout_on
