module

public import ProverAsm.Contract.Prove.Handoff.FaultPublish
public import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultIn
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
import ProverAsm.Contract.Prove.StartedEnds
import ProverAsm.Contract.Prove.Handoff.LateUnwritten
import ProverAsm.Model.Execute.ErrSim
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import all ProverAsm.Contract.Prove.HoldStarted
import all ProverAsm.Contract.Prove.LoadedImage
import all ProverAsm.Contract.Prove.FirstCall
import all ProverX64V3Clmul.Execute.ExecOnce.UnwrittenProve
import ProverAsm.Heavy

/-!
# Prove on an input whose execution faults (x86-64)

**`prove_fault`**: a legal call of `leanvm_prover_prove` on an input where the statement's executor fails at `pc` with `f`. Each run comes to one of these (`FaultEnd`):

- **Prove's return with the fault** (`returned`): the status is the fault's (`faultStatus`, 32 to 41), `fault_pc` is `pc`, the length is 0; a later call is legal on the conditions of `LaterCalls`. With segments the first call of
  `execute_once` may give `None`, and the second, serial one finds the fault. Past an unwritten read the executor runs on, so there the fault may be another one, which `Input.FaultsWith` allows;
- Prove's return with status 17 (`noted`), where `f` is an unwritten read and the run halts;
- an earlier return (`early`, with the process there), or a named stop: each allocation failure's entry is one, by a capacity overflow too, as the statement's `Returns` allows;
- `frame`: `cpu::prove`'s entry with a main frame of `2^28` cells or more, for which the fault is `outOfMemory` at `pc` 0: `execute_once` finds this before its walk, and no theorem follows the run from there;
- `lost`: `LanesLost`, open for each fault: the error is in memory, but the contracts of the interpreters do not say that the lanes' `Vec` is one that `execute_once` can take. By reading, the code does
  not come there. So **no return is promised for a fault without this condition**.

**`prove_fault_closed`**: the same call without these two open ends (`FaultEndClosed`). A main frame that is too large is among the faults: `execute_once` finds it before its walk (`RunFails`). After an error of an interpreter the
lanes' `Vec` is whole (`SegRunInLanes`, `WalkMemInLanes`), and a stop inside `segments::run` is then a stop of this stronger contract (`SegStopLanes`). Neither form gives the other: `SegStopIn` and `SegStopLanes` are
different stops. `prove_fault_if_or` is the one proof of both.

`FaultEnd.outcome`, `FaultEndClosed.outcome`: each of the two returns is one of the statement's (`ProveOutcome`).

**`prove_to_call`**: from Prove's entry to `cpu::prove`'s call with all that is known there, or to an earlier return with the process there. It is for any input and any rate.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts EntryPost)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim (EntryBase RunOk Hyp Ended Reported prove_back afterProve_ended)
open ProverAsm.Statement (OutRegion)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites keysCell)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

open ProverAsm.Model.Execute (ExecError)
open ProverAsm.Statement (faultStatus)

@[expose] public section

/-- **The ends of a call of Prove from `b`** on an input whose execution fails at `pc` with `f`:

- `returned`: Prove's return with the error `err` of the run. `made`, `fails`: the program that `start` made, and its run by the model's executor. `status`, `written`: the status is the fault's code, the
  length is 0, and `fault_pc` is the error's. `allowed`: the statement has this status and `pc`. `exact_`: they are `f`'s and `pc`, unless `f` is an unwritten read. `state`, `later`: the process there, and
  the conditions on which a later call is legal (`LaterCalls`);
- `noted`: the return with status 17, where the run halts and has noted an unwritten read;
- `frame`: `st` is `cpu::prove`'s entry, with a main frame of `2^28` cells or more. The fault is then `outOfMemory` at `pc` 0 (`fault`). Nothing is proved of the rest of this call;
- `early`: a return before `cpu::prove`'s call, with the process there (`EarlyBack`), or a failed allocation of `start`;
- `halted`: a stop in `cpu::prove`'s call where the run halts and has noted an unwritten read, as in `LateEnd`: a failed allocation (`AllocAbort`: no capacity overflow), or inside a setup or `segments::run`;
- `inside`: a stop in `cpu::prove`'s call where the run fails. This walk may stop at each allocation failure's entry, with a capacity overflow too;
- `lost`: `LanesLost`, with the error `err` of the run in memory. `fails`, `allowed`, `exact_`: as in `returned`. Nothing is proved after this state, and it is open for each fault. -/
inductive FaultEnd [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr)
    (x : ProverAsm.Statement.Input) (pc : Nat) (f : Exec.Fault) (st : MachineState) : Prop
  | returned {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {err : ExecError} {σ : RtState} {M' : BitVec 64 → Prop} {t' : Option GPowHdr}
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (fails : FaultRun x program m1 err)
      (ret : LateReturn (Block := Block) (faultCallees err) b tb M t x st)
      (status : ProverAsm.Statement.status st.data = err.fault.code) (written : ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 err.pc)
      (allowed : x.RateOk ∧ x.FaultsWith err.fault.code err.pc) (exact_ : ¬ x.ReadsUnwritten → faultStatus f = some err.fault.code ∧ err.pc = pc)
      (state : LateKept b tb off M t σ M' t' st.data) (later : LaterCalls b tb off σ M' t' st.data)
  | noted {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {σ : RtState} {M' : BitVec 64 → Prop} {t' : Option GPowHdr}
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es) (noted : y.1.unwrittenReads ≠ #[])
      (ret : LateReturn (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) b tb M t x st)
      (status : ProverAsm.Statement.status st.data = 17) (allowed : x.RateOk ∧ x.ReadsUnwritten ∧ ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 0)
      (state : LateKept b tb off M t σ M' t' st.data) (later : LaterCalls b tb off σ M' t' st.data)
  | frame {program : ProverAsm.Model.Shim.Program} (at_ : st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel) (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st)
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (large : ProverAsm.Model.Execute.maxCells ≤ (onePlan program).mainFrame)
      (fault : pc = 0 ∧ f = .outOfMemory)
  | early (end_ : EarlyBack C₀ b tb off M x st ∨ AllocAbort st)
  | halted {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {σ : RtState} {m : MachineData}
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es) (noted : y.1.unwrittenReads ≠ #[])
      (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (stop : AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨
        SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
  | inside {σ : RtState} {m : MachineData} (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (stop : ProverAsm.Statement.AtAllocFailure st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
  | lost {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {err : ExecError} (made : ProverX64V3Clmul.Shim.StartProgram x program) (fails : FaultRun x program m1 err)
      (allowed : x.RateOk ∧ x.FaultsWith err.fault.code err.pc) (exact_ : ¬ x.ReadsUnwritten → faultStatus f = some err.fault.code ∧ err.pc = pc)
      (lanes : LanesLost err ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **The ends of a call of Prove from `b`** on an input whose execution fails at `pc` with `f`, each a return or a named stop. As in `FaultEnd`, but:

- `returned` is for each run that fails (`RunFails`), one with a main frame of `2^28` cells or more among them, so there is no `frame`;
- `inside`: a stop inside `segments::run` is one of the contract that says more of an error (`SegStopLanes`), and there is no `lost`. -/
inductive FaultEndClosed [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr)
    (x : ProverAsm.Statement.Input) (pc : Nat) (f : Exec.Fault) (st : MachineState) : Prop
  | returned {program : ProverAsm.Model.Shim.Program} {err : ExecError} {σ : RtState} {M' : BitVec 64 → Prop} {t' : Option GPowHdr}
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (fails : RunFails x program err)
      (ret : LateReturn (Block := Block) (faultCallees err) b tb M t x st)
      (status : ProverAsm.Statement.status st.data = err.fault.code) (written : ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 err.pc)
      (allowed : x.RateOk ∧ x.FaultsWith err.fault.code err.pc) (exact_ : ¬ x.ReadsUnwritten → faultStatus f = some err.fault.code ∧ err.pc = pc)
      (state : LateKept b tb off M t σ M' t' st.data) (later : LaterCalls b tb off σ M' t' st.data)
  | noted {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {σ : RtState} {M' : BitVec 64 → Prop} {t' : Option GPowHdr}
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es) (noted : y.1.unwrittenReads ≠ #[])
      (ret : LateReturn (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) b tb M t x st)
      (status : ProverAsm.Statement.status st.data = 17) (allowed : x.RateOk ∧ x.ReadsUnwritten ∧ ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 0)
      (state : LateKept b tb off M t σ M' t' st.data) (later : LaterCalls b tb off σ M' t' st.data)
  | early (end_ : EarlyBack C₀ b tb off M x st ∨ AllocAbort st)
  | halted {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {σ : RtState} {m : MachineData}
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es) (noted : y.1.unwrittenReads ≠ #[])
      (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (stop : AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨
        SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
  | inside {σ : RtState} {m : MachineData} (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (stop : ProverAsm.Statement.AtAllocFailure st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨
        SegStopLanes AtStop (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)

end

public section

section
variable {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}

/-- **A main frame that is too large is the fault `outOfMemory` at `pc` 0**, in the statement's executor: it tests this before it runs. -/
theorem execution_of_frame (hv : ProverAsm.Statement.ValidInput x) (h : Exec.maxCells ≤ x.adv.mainFrame) : x.execution = .error (0, .outOfMemory) := by
  obtain ⟨C, hC⟩ : ∃ C, Exec.Ctx.of x.prog x.adv = .ok C := by
    have key : ∀ l : List (Fin (2 ^ x.prog.logSize)), ∃ ops, (l.mapM fun i ↦ (Exec.decode (x.prog.instructions i)).elim (throw (i.val, .badInstruction)) pure :
        Except (Nat × Exec.Fault) (List Exec.Op)) = .ok ops := by
      intro l
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons a l ih =>
        obtain ⟨ops, ho⟩ := ih
        obtain ⟨o, h1⟩ := Option.isSome_iff_exists.1 (hv.2.1 a)
        refine ⟨o :: ops, ?_⟩
        rw [List.mapM_cons, ho, h1]
        rfl
    obtain ⟨ops, ho⟩ := key (List.finRange _)
    unfold Exec.Ctx.of
    rw [ho]
    exact ⟨_, rfl⟩
  unfold ProverAsm.Statement.Input.execution Exec.execute
  rw [hC]
  simp only [bind, Except.bind, h, ↓reduceIte]
  rfl

/-- The frame of `start`'s program is the input's. -/
theorem mainFrame_onePlan (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) : (onePlan program).mainFrame = x.adv.mainFrame := by
  obtain ⟨hgood, henc, hwit, hmf, -, -⟩ := hsp.context hv
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
  exact (ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc (by rw [hwit]; exact hv.2.2.2.2) hC).2.2.trans hmf

/-- **The model's run of an input whose execution fails** at `pc` with `f`: it halts, and has noted an unwritten read; or the main frame is too large; or its walk fails, with a fault that the
statement allows, and with `f`'s status at `pc` but for an unwritten read. -/
theorem faultRun_of_fails {pc : Nat} {f : Exec.Fault} (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hx : x.execution = .error (pc, f)) :
    (∃ m y es, SerialRun x program m y es ∧ y.1.unwrittenReads ≠ #[] ∧ x.ReadsUnwritten) ∨ ProverAsm.Model.Execute.maxCells ≤ (onePlan program).mainFrame ∨
      ∃ m err, FaultRun x program m err ∧ x.FaultsWith err.fault.code err.pc ∧ (¬ x.ReadsUnwritten → faultStatus f = some err.fault.code ∧ err.pc = pc) := by
  obtain ⟨hgt, R, -, h⟩ := once_sim hv hsp
  rw [hx] at h
  rcases serial_cases x program with hl | ⟨m, err, hm, hW⟩ | ⟨m, y, es, hs⟩
  · exact .inr (.inl hl)
  · by_cases hl : ProverAsm.Model.Execute.maxCells ≤ (onePlan program).mainFrame
    · exact .inr (.inl hl)
    have he : ProverAsm.Model.Execute.executeOnce GPow (onePlan program) program.decoded.witness (x.input.word0, x.input.word1) = .error err := by
      rw [executeOnce_start hl hgt hm]
      have hW' := ProverAsm.Model.Segments.walk_never (onePlan program) #[] m (ProverAsm.Model.Segments.run0 (onePlan program))
      rcases hw : ProverAsm.Model.Execute.walk (onePlan program) .never #[] m (ProverAsm.Model.Segments.run0 (onePlan program)) with e' | z
      · rw [hw] at hW'
        cases ProverAsm.Model.Segments.Walk.det hW hW'
        rfl
      · rw [hw] at hW'
        cases ProverAsm.Model.Segments.Walk.det hW hW'
    refine .inr (.inr ⟨m, err, ⟨Nat.lt_of_not_le hl, hm, hW⟩, ?_⟩)
    have h32 := ProverAsm.Model.Shim.faultStatusOf_mem err.fault
    rw [ProverAsm.Model.Shim.faultStatusOf_eq_code] at h32
    rcases h with ⟨e', he', hE⟩ | ⟨-, e, he', -⟩
    swap
    · cases he.symm.trans he'
    cases he.symm.trans he'
    rcases hE with ⟨c, hc⟩ | ⟨h1, h2⟩
    · have hR : x.ReadsUnwritten := ⟨pc, c, by rw [hx]; exact congrArg _ (congrArg _ hc)⟩
      exact ⟨⟨h32.1, h32.2, .inr hR⟩, fun hn ↦ absurd hR hn⟩
    · rw [ProverAsm.Model.Shim.specCode_eq_faultStatus] at h2
      exact ⟨⟨h32.1, h32.2, .inl ⟨pc, f, hx, h2, h1⟩⟩, fun _ ↦ ⟨h2, h1⟩⟩
  · refine .inl ⟨m, y, es, hs, ?_⟩
    rcases h with ⟨e', he', -⟩ | ⟨⟨c, hc⟩, e, he', hb⟩
    · cases (hs.executeOnce hgt).symm.trans he'
    · cases Except.ok.inj ((hs.executeOnce hgt).symm.trans he')
      exact ⟨hb, pc, c, by rw [hx]; exact congrArg _ (congrArg _ hc)⟩

end

/-- **The status and the `pc` by number**, from the writes of the run `r`. -/
theorem fault_status [Host] {Block : Type} {e : ExecError} {x : ProverAsm.Statement.Input} {c : ProverX64V3Clmul.Shim.Ctx} {r : ProverX64V3Clmul.Shim.Run} {m : MachineData}
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hrate : x.rho < 2 ^ 32) (hbuf : ¬ (c.cap ≠ 0 ∧ c.buf.toNat = 0)) (hR : Reported (r.W (faultCallees (Block := Block) e) c x) c.outp m) :
    ProverAsm.Statement.status m = e.fault.code ∧ ProverAsm.Statement.OutputWritten m.dmem c.outp 0 e.pc := by
  unfold Reported ProverX64V3Clmul.Shim.Run.W ProverAsm.Model.End.entryWrites at hR
  simp only [ite_eq_right (Nat.not_le.2 hrate), fault_bytes e _ _ _ _ hρ, ProverAsm.Model.Shim.proveWrites, ite_eq_right hbuf, ProverAsm.Model.Shim.faultStatusOf_eq_code] at hR
  exact hR

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}

/-- **From `cpu::prove`'s call to Prove's return with a fault** (`late_from_call` for the run's error), or to another end `G` of the call. `hcpu`: the one call. -/
private theorem fault_from_call {st : MachineState} {G : MachineState → Prop} {σ σ' : RtState} {m1 m' : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {e : ExecError} {Sf : Nat}
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hfree : FreeSpec b.rt b.S) (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt, FreeSpec rt Sf → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S) (hmc : MemcpySpec b.S)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (Z : Restarted shimRepr b tb (tb + addrOf workerIdDtpoffLabel) off x R M t σ' m1 m' L d) (hM : withTables M st.data.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live) (hnew : NewOrOld (b.restart d (σ'.without L)) σ.live)
    (hfr : CallFrame shimRepr (b.restart d (σ'.without L)) x σ program bl st)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data)
    (hl : ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (sharedMem tb (withTables M st.data.dmem) t) p) σ st.data tb off)
    (hcb : EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data)
    (hcpu : Eventually (step1 Host.exe) (fun st' ↦ CpuFaultReturn Block (publishVocab tb off σ st.data st.data.dmem) b.rt b.S σ (sharedMem tb (withTables M st.data.dmem) t) x program e st.data st' ∨ G st') st) :
    Eventually (step1 Host.exe) (fun st' ↦ (LateReturn (faultCallees (Block := Block) e) b tb M t x st' ∧
      (ProverAsm.Statement.status st'.data = e.fault.code ∧ ProverAsm.Statement.OutputWritten st'.data.dmem b.outp 0 e.pc) ∧ ∃ σe M' t', LateKept b tb off M t σe M' t' st'.data) ∨ G st') st :=
  (return_from_call I hxo hpath hp hfree hfree' hdrop hmc (fun _ h ↦ by rw [fault_bytes e _ _ _ _ hρ] at h; cases h) Z hM hup hnew hfr A
    ⟨tabled_start (vocab_restart A.shared.shared.1), A.shared.shared.2⟩ hl hcb hcpu).mono fun _ h ↦ h.imp_left fun ⟨e1, ⟨hrate, hbuf, _, _, hw⟩, e2⟩ ↦ ⟨e1, fault_status hρ hrate hbuf hw, e2⟩

/-- **What is known at `cpu::prove`'s call** at `st`, in a call of Prove from `b`: the runtime is at `σ`, and `start` made `program`, in the blocks `bl`. The parts are those that `return_from_call` takes. -/
@[expose] def CallKnown [CallShape] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (R M : BitVec 64 → Prop) (t : Option GPowHdr) (σ : RtState)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (st : MachineState) : Prop :=
  AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ program bl st.data ∧ ProverX64V3Clmul.Shim.ProgramApart bl st.data ∧
    ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (callMem tb M t st.data.dmem) p) σ st.data tb off ∧
    EntryBlocks b (sharedMem tb M t) (callMem tb M t st.data.dmem) σ st.data ∧ CallRestart callRepr b tb (tb + addrOf workerIdDtpoffLabel) off x R M t σ program bl st

/-- **From `start`'s return `r` to `cpu::prove`'s call** (`CallKnown`), or to a return before it. No premise is on `start`. -/
theorem call_of_started {So : Nat} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    Eventually (step1 Host.exe) (fun st ↦ (EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st) r := by
  obtain ⟨-, -, c3⟩ := execCode_of_listPlaced hl
  have b1 := B.build
  have b2 := B.once
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  refine (started_to_ends (C := C₀) (G := fun PR' _ ↦ PR' = shimRepr) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp I.keys I.inputMapped
    (fun _ _ _ _ _ _ ↦ ⟨shimRepr, fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) _ hkd hkh B.df hf (by omega), rfl, fun _ _ h ↦ h⟩) I.live hlib'.2.2.2.2.2.2.2.2.1
    hlib0.2.2.2.2.2.2.2.2.1 hr).mono fun st h ↦ ?_
  rcases h with ⟨hpc, PR', σ, program, bl, rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ | ⟨h1, σ, t', hk⟩
  · exact .inr ⟨hpc, σ, program, bl, ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩, a7, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3, a9, a10⟩
  · have hK := hk.state I hxo hMx
    exact .inl (.inl ⟨h1, σ, t', ⟨hk.inv, hk.live, hk.got⟩, hk.fresh, hK, hk.blocks, hK.laterCalls I hxo hk.live hk.got⟩)

/-- **`prove_to_call`, where `start` may also stop in `E'`**. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_to_call_or {E' : MachineState → Prop} {So : Nat} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R) :
    Eventually (step1 Host.exe) (fun st ↦ (((EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st) ∨ E' st) ∧
      Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  refine eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) ((entry_started I.hyp I.image hp hstart hpath I.hole
    I.ready.random I.live fun q hq hx ↦ I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))).bind fun r hr ↦ ?_)
  rcases hr with hr | hr | hr
  rotate_left
  · exact .done _ (.inl (.inl (.inr hr)))
  · exact .done _ (.inr hr)
  exact (call_of_started hl hp hlk hxo B I hMx hr).mono fun _ h ↦ .inl h

/-- **From Prove's entry to `cpu::prove`'s call** (`CallKnown`), or to a return before it, or to a failed allocation of `start`. The input and the rate may be any: nothing is asked of them. -/
theorem prove_to_call {So : Nat} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibrary b.rt b.S Sw So tb cell off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb) :
    Eventually (step1 Host.exe) (fun st ↦ ((EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st) ∧
      Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_call_or (E' := fun _ ↦ False) hl hp hpath hlk hxo B I hMx (fun m _ hm ↦ hstart _ _ _ _ _ m hm)).mono fun _ h ↦ h.imp_left (·.resolve_right id)

/-- **From `cpu::prove`'s call on, for a run of the statement's executor that fails**: the ends of `prove_fault_if_or`, with no premise on `start`. -/
theorem fault_of_known {Ln : Prop} {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f))
    -- `cpu::prove`'s call, or an end before it, on a run from Prove's entry
    {st : MachineState} (h : (EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st) (hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) :
    Eventually (step1 Host.exe) (fun st ↦ (Ln → FaultEndClosed C₀ b tb off S M t x pc f st) ∧ (¬ Ln → FaultEnd C₀ b tb off S M t x pc f st)) st := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain rfl := I.cellEq
  rcases h with h | ⟨hpc, σ, program, bl, A, a7, hld, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, hfr⟩
  · exact .done _ ⟨fun _ ↦ .early h, fun _ ↦ .early h⟩
  have hs := publish_start A.pre A.shared a7 hρ L.path
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  -- a run that fails, with the closed ends
  have closed (hL : Ln) (err : ExecError) (hf : RunFails x program err) (hal : x.FaultsWith err.fault.code err.pc) (hex : ¬ x.ReadsUnwritten → faultStatus f = some err.fault.code ∧ err.pc = pc) :
      Eventually (step1 Host.exe) (fun st ↦ (Ln → FaultEndClosed C₀ b tb off S M t x pc f st) ∧ (¬ Ln → FaultEnd C₀ b tb off S M t x pc f st)) ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ := by
    have once := once_tied_fault_closed (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hf B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩
    have hcpu := publish_fault hcp hcw A hs once hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
    have hret := fault_from_call I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
      (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh B.df hf (by omega)) hlib'.1 hρ Z hM hup hnew hfr A hld a9
      hcpu
    refine (untie (G := fun st ↦ ProverAsm.Statement.AtAllocFailure st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopLanes AtStop (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
      (P := fun st ↦ (Ln → FaultEndClosed C₀ b tb off S M t x pc f st) ∧ (¬ Ln → FaultEnd C₀ b tb off S M t x pc f st)) hr (hret.mono fun st h ↦ ?_)).mono fun _ hx ↦ hx.1.elim (fun h ↦ ⟨fun _ ↦ .inside hr h, fun h ↦ absurd hL h⟩) id
    rcases h with ⟨k2, ⟨k4, k5⟩, σe, M', t', k3⟩ | h
    · exact .inr ⟨fun _ ↦ .returned A.made hf k2 k4 k5 ⟨hρ, hal⟩ hex k3 (k3.kept.laterCalls I hxo k3.rt.2.1 k3.rt.2.2), fun h ↦ absurd hL h⟩
    · exact .inl h
  rcases faultRun_of_fails hv A.made hx with ⟨m1, y, es, hser, hne, hR⟩ | hl | ⟨m1, err, hf, hal, hex⟩
  · -- the run halts, with a noted read
    have hu : (serialExec (Block := Block) program y es).unconstrainedReads ≠ [] := fun h ↦ hne (Array.toList_eq_nil_iff.1 h)
    have once := once_inside (G := fun st ↦ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
      (fun _ h ↦ h.elim (fun h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1) fun h ↦ h.elim (·.setupStop.1) fun h ↦ joinStop_ok.1 _ h.1)
      (once_tied (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩)
    have hcpu := publish_unwritten K B hcp hcw A hs once hlib.1 (by omega) hu
    have hret := late_from_call I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
      (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh B.df hf (by omega)) hlib'.1 hρ Z hM hup hnew hfr A hs hld a9
      hcpu
    refine (untie (G := fun st ↦ (AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ∧
        InOnce (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) x
          (fun p ↦ callMine b.S m p ∨ HeldMem σ (sharedMem tb (withTables M m.dmem) t) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st) (P := fun st ↦ (Ln → FaultEndClosed C₀ b tb off S M t x pc f st) ∧ (¬ Ln → FaultEnd C₀ b tb off S M t x pc f st))
      hr (hret.mono fun st h ↦ ?_)).mono fun _ hx ↦ hx.1.elim (fun h ↦ ⟨fun _ ↦ .halted A.made hser hne hr h.1, fun _ ↦ .halted A.made hser hne hr h.1⟩) id
    rcases h with ⟨-, k2, ⟨k4, k5⟩, σe, M', t', k3⟩ | h
    · have h17 : ProverAsm.Statement.status st.data = 17 := k4.elim (·.2) fun h ↦ absurd h.1 hu
      exact .inr ⟨fun _ ↦ .noted A.made hser hne k2 h17 ⟨hρ, hR, k5⟩ k3 (k3.kept.laterCalls I hxo k3.rt.2.1 k3.rt.2.2), fun _ ↦ .noted A.made hser hne k2 h17 ⟨hρ, hR, k5⟩ k3 (k3.kept.laterCalls I hxo k3.rt.2.1 k3.rt.2.2)⟩
    · exact .inl h
  · have hF := execution_of_frame hv (hl.trans_eq (mainFrame_onePlan hv A.made))
    rw [hx] at hF
    cases hF
    by_cases hL : Ln
    swap
    · exact .done _ ⟨fun h ↦ absurd h hL, fun _ ↦ .frame rfl hr A.made hl ⟨rfl, rfl⟩⟩
    exact closed hL ⟨0, .outOfMemory⟩ (.inr ⟨hl, rfl⟩) ⟨by decide, by decide, .inl ⟨0, .outOfMemory, hx, rfl, rfl⟩⟩ fun _ ↦ ⟨rfl, rfl⟩
  · -- the run fails
    by_cases hL : Ln
    · exact closed hL err (.inl ⟨m1, hf⟩) hal hex
    have once := once_tied_fault (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hf B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩
    have hcpu := publish_fault hcp hcw A hs once hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
    have hret := fault_from_call I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
      (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh B.df hf (by omega)) hlib'.1 hρ Z hM hup hnew hfr A hld a9
      hcpu
    refine (untie (G := fun st ↦ ProverAsm.Statement.AtAllocFailure st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st ∨
        LanesLost err ⟨b.m0, Host.addrOf b.k⟩ st) (P := fun st ↦ (Ln → FaultEndClosed C₀ b tb off S M t x pc f st) ∧ (¬ Ln → FaultEnd C₀ b tb off S M t x pc f st))
      hr (hret.mono fun st h ↦ ?_)).mono fun _ hx ↦ hx.1.elim (fun h ↦ ?_) id
    · rcases h with ⟨k2, ⟨k4, k5⟩, σe, M', t', k3⟩ | h
      · exact .inr ⟨fun h ↦ absurd h hL, fun _ ↦ .returned A.made hf k2 k4 k5 ⟨hρ, hal⟩ hex k3 (k3.kept.laterCalls I hxo k3.rt.2.1 k3.rt.2.2)⟩
      · exact .inl h
    · refine ⟨fun h ↦ absurd h hL, fun _ ↦ ?_⟩
      rcases h with h | h | h | h
      · exact .inside (σ := σ) hr (.inl h)
      · exact .inside (σ := σ) hr (.inr (.inl h))
      · exact .inside hr (.inr (.inr h))
      · exact .lost A.made hf ⟨hρ, hal⟩ hex h

/-- **`prove_fault` and `prove_fault_closed` in one**: with `Ln` the end is in `FaultEndClosed`, without it in `FaultEnd`; or a state in `E'`, which the premise allows as a stop of `start`. -/
theorem prove_fault_if_or {Ln : Prop} {E' : MachineState → Prop} {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ ((Ln → FaultEndClosed C₀ b tb off S M t x pc f st) ∧ (¬ Ln → FaultEnd C₀ b tb off S M t x pc f st)) ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain rfl := I.cellEq
  -- to `cpu::prove`'s entry
  refine (prove_to_call_or (C₀ := C₀) hl hp L.path hlk hxo B I hMx hstart).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with h | h
  · exact (fault_of_known hl hm hp hcd L hxo B hge h1 h2 h3 I hv hρ hx h hr).mono fun _ h ↦ .inl h
  · exact .done _ (.inr h)

/-- **`prove_fault` and `prove_fault_closed` in one**: with `Ln` the end is in `FaultEndClosed`, without it in `FaultEnd`. -/
theorem prove_fault_if {Ln : Prop} {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ (Ln → FaultEndClosed C₀ b tb off S M t x pc f st) ∧ (¬ Ln → FaultEnd C₀ b tb off S M t x pc f st)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_fault_if_or (E' := fun _ ↦ False) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hx).mono fun _ h ↦ h.resolve_right id

/-- **`prove_fault`, where `start` may also stop in `E'`**. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_fault_or {E' : MachineState → Prop} {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ FaultEnd C₀ b tb off S M t x pc f st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_fault_if_or (Ln := False) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx).mono fun _ h ↦ h.imp_left fun h ↦ h.2 id

/-- **A legal call of Prove on an input whose execution fails** at `pc` with `f` comes to an end of `FaultEnd`. The premises are those of `prove_late_error` without the ones on a run that halts, and `hx` in
their place. -/
theorem prove_fault {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (FaultEnd C₀ b tb off S M t x pc f) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_fault_or (E' := fun _ ↦ False) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hx).mono fun _ h ↦ h.resolve_right id

/-- **`prove_fault_closed`, where `start` may also stop in `E'`**. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_fault_closed_or {E' : MachineState → Prop} {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ FaultEndClosed C₀ b tb off S M t x pc f st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_fault_if_or (Ln := True) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx).mono fun _ h ↦ h.imp_left fun h ↦ h.1 trivial

/-- **`prove_fault` without its two open ends**: a legal call of Prove on an input whose execution fails at `pc` with `f` comes to an end of `FaultEndClosed`, from the same premises.
Limit: the contract of `start` (`hstart`) is a premise. It excludes a refused request for random bytes; coverage of a real process is not established. -/
theorem prove_fault_closed {pc : Nat} {f : Exec.Fault}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor fails at `pc` with `f`.
    (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (FaultEndClosed C₀ b tb off S M t x pc f) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_fault_closed_or (E' := fun _ ↦ False) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hx).mono fun _ h ↦ h.resolve_right id

/-- **Each return is one that the statement allows** (`ProveOutcome`): with the fault's status and `pc`, or 17; the other ends are named. -/
theorem FaultEnd.outcome {pc : Nat} {f : Exec.Fault} {st : MachineState} (h : FaultEnd (Block := Block) C₀ b tb off S M t x pc f st) :
    (st.pc = retOf b.m0 ∧ ProverAsm.Statement.ProveOutcome x b.outp b.buf b.cap st.data.dmem (ProverAsm.Statement.status st.data)) ∨
    (st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ program, ProverX64V3Clmul.Shim.StartProgram x program ∧ ProverAsm.Model.Execute.maxCells ≤ (onePlan program).mainFrame) ∨
    (EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨
    (∃ σ m, ProverAsm.Statement.AtAllocFailure st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ∨
    ∃ err, LanesLost err ⟨b.m0, Host.addrOf b.k⟩ st := by
  cases h with
  | returned _ _ ret status written allowed _ _ _ =>
    exact .inl ⟨ret.1, .inr (.inr (.inr (.inr (.inr (.inr ⟨allowed.1, _, by rw [status]; exact allowed.2, written⟩)))))⟩
  | noted _ _ _ ret status allowed _ _ => exact .inl ⟨ret.1, .inr (.inr (.inr (.inr (.inl ⟨status, allowed⟩))))⟩
  | frame h _ made large _ => exact .inr (.inl ⟨h, _, made, large⟩)
  | early h => exact .inr (.inr (.inl h))
  | halted _ _ _ _ h => exact .inr (.inr (.inr (.inl ⟨_, _, h.imp_left (·.1)⟩)))
  | inside _ h => exact .inr (.inr (.inr (.inl ⟨_, _, h⟩)))
  | lost _ _ _ _ h => exact .inr (.inr (.inr (.inr ⟨_, h⟩)))

/-- **Each return is one that the statement allows** (`ProveOutcome`): with the fault's status and `pc`, or 17; the other ends are earlier returns and named stops. -/
theorem FaultEndClosed.outcome {pc : Nat} {f : Exec.Fault} {st : MachineState} (h : FaultEndClosed (Block := Block) C₀ b tb off S M t x pc f st) :
    (st.pc = retOf b.m0 ∧ ProverAsm.Statement.ProveOutcome x b.outp b.buf b.cap st.data.dmem (ProverAsm.Statement.status st.data)) ∨
    (EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨
    ∃ σ m, ProverAsm.Statement.AtAllocFailure st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st ∨
      SegStopLanes AtStop (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st := by
  cases h with
  | returned _ _ ret status written allowed _ _ _ =>
    exact .inl ⟨ret.1, .inr (.inr (.inr (.inr (.inr (.inr ⟨allowed.1, _, by rw [status]; exact allowed.2, written⟩)))))⟩
  | noted _ _ _ ret status allowed _ _ => exact .inl ⟨ret.1, .inr (.inr (.inr (.inr (.inl ⟨status, allowed⟩))))⟩
  | early h => exact .inr (.inl h)
  | halted _ _ _ _ h => exact .inr (.inr ⟨_, _, h.imp (·.1) (·.imp_right .inl)⟩)
  | inside _ h => exact .inr (.inr ⟨_, _, h.imp_right (·.imp_right .inr)⟩)

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.faultRun_of_fails
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_call
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_of_started
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_call_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_closed
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_closed_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.FaultEnd.outcome
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.FaultEndClosed.outcome
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_if
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_fault_if_or
