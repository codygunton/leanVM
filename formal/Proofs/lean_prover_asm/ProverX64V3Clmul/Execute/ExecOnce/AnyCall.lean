module

public import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
import ProverAsm.Contract.Prove.BuildRows
import ProverAsm.Model.Layout.LayoutOf
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# One call of Prove, for any valid input (x86-64)

**`prove_call`**: a legal call of `leanvm_prover_prove` with **any** valid input, at any rate that fits 32 bits. No premise says how the statement's executor ends. The proof goes by its result and by the rate:

| the input | the end (`CallEnd`) |
|---|---|
| a rate outside `1..=4` | `returned`, status 16 |
| the executor halts, and the stack of the run's layout is too large | `returned`, status 18; the statement's prover makes no proof (`StackTooLarge.proof_none`) |
| the executor halts, and the stack fits | `built`: all ordered steps to 2658, unless a stop comes first |
| the executor fails on a cell that was never written | `returned`: status 17 if the deployed executor halts, else the fault that it meets later |
| the executor fails with another fault | `returned` with this fault's status and `pc`; or one of two open ends, `frame` and `lost` |
| any of them | `refused`: Prove returned status 4 before `cpu::prove`'s call; or `stopped`: the run is at a stop that has a name |

**`CallEnd.outcome`**: each return has a status and output words that the statement allows (`ProveOutcome`). It says no more of the return: the statement's frame of memory (`Returns`) is not claimed.

**`prove_call_closed`**: the same call without the two open ends (`CallEndClosed`, `CallEndClosed.outcome`): each path that ends in no return is at 2658 or at a stop that has a name. For a fault a stop inside `segments::run` is then `SegStopLanes`, a stop of
the contract that says more of an error, which is not `SegStopIn`. So neither end gives the other.

**The replay** (`hrep`). `lean_vm` proves that the statement's replay of an execution gives it back. This package can not import it, so it is a premise here: `ProverEnd.prove_any_call` has none.

**Not said.**
- That a call returns: each run may be at a stop. That Prove returns with a proof: nothing is said after 2658. So status 0, 3 (the buffer is too small) and 19 (no nonce was found) do not occur in `returned`.
- **In `prove_call`** `lost` is open for each fault, and `frame` for a main frame of `2^28` cells or more. `prove_call_closed` has neither.
- What caused status 4: no refused request is tied to it.
- **That the random keys can fail.** `hstart : StartSpecAlloc` says that `start` returns or stops at a failed allocation. By reading the source, the pinned code panics if the system refuses
  the random bytes, and `CallEnd` has no end for that panic. So the premise excludes a refused request for random bytes; coverage of a real process is not established.
- That each stop is a failed allocation: a stop can be a capacity overflow, inside a setup or `segments::run` (`CallStop.setup`, `segment`), and for a run that fails at any allocation (`alloc`).
- **An input that is not valid** (`ValidInput`). It is one with `2^30` instructions or more; or an instruction that does not decode; or a hint at a `pc` outside the program, two hint lists at one `pc`, or a
  hint of a shape that the compiler does not emit (`Hint.Shaped`); or two witness streams of one name. No theorem speaks of a call with it. The statement does not either: `ProveCorrect` has
  `ValidInput x` as a premise, and only the text at the top of `Statement/Prove.lean` says that the converse "is not stated". By reading the Rust, `start` returns `BAD_INPUT` (1) or `BAD_PROGRAM` (2) for some
  of them, and does not test others, such as the shape of a hint.
- A rate of `2^32` or more (`ProveCorrect` excludes it too), and a null buffer with a capacity, which is no legal call (`OutputAt`): the code returns `BAD_INPUT` there.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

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

open ProverAsm.Model.Trace (RowSet record)
open ProverX64V3Clmul.DispKit (Steps runs_steps namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassHead)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open scoped List

@[expose] public section

/-- Callees whose run fails at a `pc` that no word holds. A return that the model gives for them is one that does not come from a run: `start` failed, or the rate is not taken. -/
def noRun {Block : Type} : Callees (EntryTypes RunTrace Block) := faultCallees ⟨2 ^ 64, .outOfMemory⟩

/-- **What Prove reports for the input `x`**, by the statement's executor and the rate, in the status and the two words of the output at `outp`. The input gives one status, but for `after`:
past an unwritten read the statement allows each fault, and the deployed executor gives the first one that it meets. -/
inductive CallStatus (x : ProverAsm.Statement.Input) (outp : BitVec 64) (m : MachineData) : Prop
  /-- A rate that is not taken: `INVALID_RATE`. -/
  | rate (bad : ¬ x.RateOk) (status : ProverAsm.Statement.status m = 16) (written : ProverAsm.Statement.OutputWritten m.dmem outp 0 0)
  /-- The deployed executor halted past an unwritten read: `UNCONSTRAINED_READS`. -/
  | unwritten (rate : x.RateOk) (reads : x.ReadsUnwritten) (status : ProverAsm.Statement.status m = 17) (written : ProverAsm.Statement.OutputWritten m.dmem outp 0 0)
  /-- The executor halts, and the statement's prover makes no proof, as the stack is too large: `WITNESS_OUT_OF_RANGE`. -/
  | stack {ex : Execution x.prog} (rate : x.RateOk) (halts : x.execution = .ok ex) (none : x.proof = none) (status : ProverAsm.Statement.status m = 18)
      (written : ProverAsm.Statement.OutputWritten m.dmem outp 0 0)
  /-- The executor fails at `pc` with `f`, of status `s`. -/
  | fault {pc : Nat} {f : Exec.Fault} {s : Nat} (rate : x.RateOk) (fails : x.execution = .error (pc, f)) (code : faultStatus f = some s) (status : ProverAsm.Statement.status m = s)
      (written : ProverAsm.Statement.OutputWritten m.dmem outp 0 pc)
  /-- The deployed executor failed past an unwritten read. -/
  | after {pc : Nat} (rate : x.RateOk) (reads : x.ReadsUnwritten) (status : 32 ≤ ProverAsm.Statement.status m ∧ ProverAsm.Statement.status m ≤ 41)
      (written : ProverAsm.Statement.OutputWritten m.dmem outp 0 pc)

/-- **Prove's return `st` with an error that `cpu::prove` gave**: the return address, RSP, the callee-saved registers, and the memory that did not change; the status (`CallStatus`); and the process there. -/
structure ErrorBack [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop where
  pc : st.pc = retOf b.m0
  rsp : rspOf st.data = rspOf b.m0 + 8#64
  saved : SavedOff (LateByte b tb M t) b.m0 st.data
  df : st.data.df = false
  same : SameOutside b.m0.dmem st.data.dmem fun a ↦ (OutRegion b.outp b.buf b.cap 1 a ∨ b.Stack a ∨ LateByte b tb M t a) ∨ InRegions (startWrites tb) a
  status : CallStatus x b.outp st.data
  /-- The caller's blocks are live with their bytes, and with this state a later call is legal on the conditions of `LaterCalls`. -/
  state : ∃ σ M' t', LateKept b tb off M t σ M' t' st.data ∧ LaterCalls b tb off σ M' t' st.data

/-- **The stops of a call of Prove from `b`**, by their kinds. `run`: those of a run that halts (`RunStop`). `abort`: an allocation failed (`AllocAbort`: no capacity
overflow). `alloc`: an allocation failure's entry, by a capacity overflow too; `prove_call` uses it only for a run that fails. `setup`, `segment`: inside a setup of `TOPOLOGY` or `POOL`, or inside `segments::run`, in the
call of `cpu::prove` at `m`. -/
inductive CallStop [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S : Nat) (st : MachineState) : Prop
  | run (h : RunStop .any AtStop AtStop LayoutCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd st)
  | abort (h : AllocAbort st)
  | alloc (h : ProverAsm.Statement.AtAllocFailure st)
  | setup (h : SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)
  | segment {σ : RtState} {m : MachineData} (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (h : SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **What a call of Prove from `b` came to**, on a list `L` of all states of a run from the entry.

- `returned`: Prove's return with an error of the input (`ErrorBack`);
- `refused`: Prove's return before `cpu::prove`'s call, with the process there (`EarlyBack`). The status is `ALLOC_FAILED` (4), the only one that `start` has for a valid input; no refused request is
  tied to it. For a rate that is not
  taken the model can not tell this return from the one with 16, so both are allowed;
- `built`: the executor halts (`halts`) and the stack fits (`fits`): the fields of `RunOut.built`. `path`: `start`'s return `r`, `cpu::prove`'s call at `m0`, the first call of `execute_once` at `m`, its
  call `c` of `segments::run`. `steps`: all steps from there to 2658, in order. `passes`: no pass of the model's run is left out. `ready`: a state on `L` at 2658 with all that
  the next stage gets (`CommitReady`). `CallEndClosed.readyOn` says that the states that `CommitReady` names inside are on `L`;
- `stopped`: a state at a stop. For a run that halts, `prove_run` says more: which steps are before it;
- `frame`, `lost`: **the two open ends**, both for a fault only. `frame`: `cpu::prove`'s entry with a main frame of `2^28` cells or more; the fault is `outOfMemory` at `pc` 0. `lost`: inside
  `execute_once`, with the right error in memory and a bad pointer in the lanes' `Vec` (`LanesLost`). Nothing is proved after these two states. -/
inductive CallEnd [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (x : ProverAsm.Statement.Input)
    (L : List MachineState) : Prop
  | returned {st : MachineState} (mem : st ∈ L) (back : ErrorBack b tb off M t x st)
  | refused {st : MachineState} (mem : st ∈ L) (back : EarlyBack (Block := Block) noRun b tb off M x st)
      (status : ProverAsm.Statement.status st.data = 4 ∨ ¬ x.RateOk ∧ ProverAsm.Statement.status st.data = 16 ∧ ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 0)
  | built {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {r : MachineState} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow}
      {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 m : MachineData} {c : SegRun.Top.Ctx}
      (rate : x.RateOk) (halts : x.execution = .ok ex)
      (path : [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] <+ L)
      (started : StartReturned shimRepr b tb x r) (at_ : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0)
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es) (fits : ¬ StackTooLarge Block program y es) (call : RunCall b.rt tb off S ks x program m c)
      (steps : HeadsOnOf namedLeg true (fun _ ↦ False) off (ReturnedWhole AtStop False (sharedMem tb M t) Block PagesOf b tb off cd S k ke (callMem tb M t) x Rp program y es bl0 σ0 m0 m L) L c
        ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩]))
      (passes : ∀ (n : Nat) (s : WalkState GPow), PassHead c.plan c.threads c.x0 n s → ∃ c' st, st ∈ L ∧ Face44 c' s st)
      (ready : ∃ f ∈ L, CommitReady Block b (sharedMem tb M t) tb off cd (callMem tb M t) x Rp program y es bl0 σ0 m0 f)
  | stopped {st : MachineState} (mem : st ∈ L) (stop : CallStop b tb off cd S st)
  | frame {st : MachineState} {program : ProverAsm.Model.Shim.Program} (mem : st ∈ L) (rate : x.RateOk) (fails : x.execution = .error (0, .outOfMemory))
      (at_ : st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel) (made : ProverX64V3Clmul.Shim.StartProgram x program) (large : ProverAsm.Model.Execute.maxCells ≤ (onePlan program).mainFrame)
  | lost {st : MachineState} {err : ExecError} {pc : Nat} {f : Exec.Fault} (mem : st ∈ L) (rate : x.RateOk) (fails : x.execution = .error (pc, f)) (allowed : x.FaultsWith err.fault.code err.pc)
      (exact_ : ¬ x.ReadsUnwritten → faultStatus f = some err.fault.code ∧ err.pc = pc) (lanes : LanesLost err ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **What a call of Prove from `b` came to, with no open end**: `CallEnd` without `frame` and `lost`, and with one more kind of stop. `segment`: a state at a stop inside `segments::run`, for a run that
fails, of the contract that says more of an error (`SegStopLanes`), in the call of `cpu::prove` at `m`. -/
inductive CallEndClosed [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (x : ProverAsm.Statement.Input)
    (L : List MachineState) : Prop
  | returned {st : MachineState} (mem : st ∈ L) (back : ErrorBack b tb off M t x st)
  | refused {st : MachineState} (mem : st ∈ L) (back : EarlyBack (Block := Block) noRun b tb off M x st)
      (status : ProverAsm.Statement.status st.data = 4 ∨ ¬ x.RateOk ∧ ProverAsm.Statement.status st.data = 16 ∧ ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 0)
  | built {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {r : MachineState} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow}
      {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 m : MachineData} {c : SegRun.Top.Ctx}
      (rate : x.RateOk) (halts : x.execution = .ok ex)
      (path : [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] <+ L)
      (started : StartReturned shimRepr b tb x r) (at_ : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0)
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es) (fits : ¬ StackTooLarge Block program y es) (call : RunCall b.rt tb off S ks x program m c)
      (steps : HeadsOnOf namedLeg true (fun _ ↦ False) off (ReturnedWhole AtStop False (sharedMem tb M t) Block PagesOf b tb off cd S k ke (callMem tb M t) x Rp program y es bl0 σ0 m0 m L) L c
        ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩]))
      (passes : ∀ (n : Nat) (s : WalkState GPow), PassHead c.plan c.threads c.x0 n s → ∃ c' st, st ∈ L ∧ Face44 c' s st)
      (ready : ∃ f ∈ L, CommitReady Block b (sharedMem tb M t) tb off cd (callMem tb M t) x Rp program y es bl0 σ0 m0 f)
  | stopped {st : MachineState} (mem : st ∈ L) (stop : CallStop b tb off cd S st)
  | segment {st : MachineState} {σ : RtState} {m : MachineData} (mem : st ∈ L) (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (stop : SegStopLanes AtStop (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)

end

public section

/-- **A stack that is too large has no witness**: for a run of a valid input whose stack is more than `maxLogStack`, the run's stack is not one that a witness of the statement's prover has (`LayoutFits`), so the statement makes no witness. -/
theorem StackTooLarge.no_witness {Block : Type} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}
    {ex : Execution x.prog} (h : StackTooLarge Block program y es) (hv : ProverAsm.Statement.ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) : LeanVM.Prover.witness? x.prog x.input ex = none := by
  -- the arguments that a build of this run would have
  let a : BuildArgs := {
    mem := imageOf (pagedMem y y.1.pages), pages := fun _ ↦ 0, pagesBuf := 0, pagesCap := 0, urBuf := 0, urCap := 0
    trace := (record es ⟨RowSet.new, Array.replicate program.decoded.prog.length 0, Array.replicate (ProverAsm.Model.Segments.toExecution y).mem.len 0⟩).rows.toTables
    bytecodeCount := bcCounts program y, counts := 1 + max ((bcCounts program y).foldl max 0) y.1.counts, cycles := 0, memUsed := (ProverAsm.Model.Segments.toExecution y).memUsed
    prog := (program.decoded.prog.map ProverAsm.Model.Execute.Op.toTables).toArray, blocks := y.2.2, blocksBuf := 0, blocksCap := 0
    layout := ProverAsm.Model.Layout.layoutOf x.prog.logSize ex.logMemorySize (rowCounts x.prog ex.memory Rp.steps), inputs := fun _ ↦ False }
  have hr : RunRows x.prog ex.memory Rp.steps a := rows_of_serial hv made hser (P := y.1.pages) ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hex Rp hparts
  have e1 : program.decoded.prog.length.log2 = x.prog.logSize := by rw [(prog_size hv made).2.1, Nat.log2_two_pow]
  have e2 : (serialExec (Block := Block) program y es).mem.len.log2 = ex.logMemorySize := by
    have h2 : (serialExec (Block := Block) program y es).mem.len = 2 ^ ex.logMemorySize := hr.agrees.memLen
    rw [h2, Nat.log2_two_pow]
  have e3 : (Vector.ofFn fun i : Fin 6 ↦ (ProverX64V3Clmul.Shim.ProveExec.rowCounts (serialExec (Block := Block) program y es).trace).getD i.val 0) = rowCounts x.prog ex.memory Rp.steps := by
    refine Vector.ext fun i hi ↦ ?_
    have h3 := hr.fillRows_eq hi
    rw [show (rowCounts x.prog ex.memory Rp.steps)[i] = (rowCounts x.prog ex.memory Rp.steps).toList.getD i 0 by simp [List.getD_eq_getElem?_getD, hi], ← h3, Vector.getElem_ofFn]
    interval_cases i <;> rfl
  -- its layout is the one of the statement's sizes
  obtain ⟨L, hL, hs, -⟩ := hr.layout rfl
  have hmu : a.layout.shape.mu = L.stackLog := congrArg ProverAsm.Model.Witness.Columns.StackLayout.mu hs
  have hsmall : ∀ r ∈ ProverAsm.Model.End.countsOf Rp.steps, r ≤ 2 ^ 30 := fun r hr ↦ by
    simp only [ProverAsm.Model.End.countsOf, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Array.countP_le_size.trans Rp.size
  rw [Rp.rows] at hL
  obtain ⟨L', hL', hlog⟩ := ProverAsm.Model.End.buildLayout_some x.prog hv.1 hr.memGe hr.memLe hsmall
  obtain rfl : L' = L := Option.some.inj (hL'.symm.trans hL)
  refine Option.eq_none_iff_forall_ne_some.2 fun W hW ↦ Nat.not_le.2 h ((ProverAsm.Model.End.witness?_isSome_iff_fits (C := lateCallees (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) (program := program)
    (exec := serialExec program y es) hv.1 Rp ?_).1 (by rw [hW]; rfl))
  show (ProverAsm.Model.Layout.layoutOf program.decoded.prog.length.log2 (serialExec (Block := Block) program y es).mem.len.log2
    (Vector.ofFn fun i : Fin 6 ↦ (ProverX64V3Clmul.Shim.ProveExec.rowCounts (serialExec (Block := Block) program y es).trace).getD i.val 0)).shape.mu = _
  rw [e1, e2, e3]
  exact hmu.trans hlog

/-- **A stack that is too large has no proof**: for a run of a valid input whose stack is more than `maxLogStack`, the statement's prover makes no proof, since it makes no witness. This is what
`ProveOutcome` asks for with status 18. -/
theorem StackTooLarge.proof_none {Block : Type} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}
    {ex : Execution x.prog} (h : StackTooLarge Block program y es) (hv : ProverAsm.Statement.ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) : x.proof = none := by
  have hp : x.proof = ProverAsm.Model.End.specProof x.prog x.input x.adv x.rho := by
    unfold ProverAsm.Statement.Input.proof ProverAsm.Model.End.specProof
    rw [show x.execution = .ok ex from hex, hex]
  rw [hp]
  unfold ProverAsm.Model.End.specProof
  rw [hex]
  dsimp only
  unfold LeanVM.Prover.prove
  rw [h.no_witness hv made hser hex Rp hparts]
  rfl

/-- **The status of a return that does not come from a run** (`noRun`), for a valid input: 4, or for a rate that is not taken 4 or 16. -/
theorem noRun_status {Block : Type} {x : ProverAsm.Statement.Input} {outp buf : BitVec 64} {cap : Nat} {m : MachineData} (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    (hbuf : ¬ (cap ≠ 0 ∧ buf.toNat = 0)) (h : EntryPost (noRun (Block := Block)) x outp buf cap m) :
    ProverAsm.Statement.status m = 4 ∨ ¬ x.RateOk ∧ ProverAsm.Statement.status m = 16 ∧ ProverAsm.Statement.OutputWritten m.dmem outp 0 0 := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, pf, -, he, hmf, hI, hH, hA, hNB, hNL, hS, hE, hV, hw⟩ := h
  dsimp only at hw
  obtain ⟨hst, hout, -⟩ := hw
  cases hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o with
  | error s =>
    have hr : ProverAsm.Model.End.startRun (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o = .error s := by
      simp [ProverAsm.Model.End.startRun, StateT.run', hs]
    rw [hr] at hst
    exact .inl (hst.trans (ProverAsm.Model.Shim.start_error_allocFailed hv he hmf hI hH hA hNB hNL hS hE hV o s hs))
  | ok r =>
    have hr : ProverAsm.Model.End.startRun (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o = .ok r.1 := by
      simp [ProverAsm.Model.End.startRun, StateT.run', hs]
    rw [hr] at hst hout
    simp only [ProverAsm.Model.End.entryWrites, ite_eq_right (Nat.not_le.2 hrate), ProverAsm.Model.Shim.proveWrites, ite_eq_right hbuf] at hst hout
    by_cases hρ : 1 ≤ x.rho ∧ x.rho ≤ 4
    · -- no word is `2 ^ 64`
      simp only [noRun, fault_bytes _ _ _ _ _ hρ] at hout
      exact absurd hout.2.1 (by decide)
    · rw [ProverX64V3Clmul.Shim.CpuProve.proveBytes_rate hρ] at hst hout
      exact .inr ⟨hρ, hst, hout⟩

/-- **Each status of `CallStatus` is one of the statement's** (`ProveOutcome`). -/
theorem CallStatus.outcome {x : ProverAsm.Statement.Input} {outp buf : BitVec 64} {cap : Nat} {m : MachineData} (h : CallStatus x outp m) :
    ProverAsm.Statement.ProveOutcome x outp buf cap m.dmem (ProverAsm.Statement.status m) := by
  cases h with
  | rate bad status written => exact .inr (.inr (.inr (.inl ⟨status, bad, written⟩)))
  | unwritten rate reads status written => exact .inr (.inr (.inr (.inr (.inl ⟨status, rate, reads, written⟩))))
  | stack rate halts none status written => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨.inl status, rate, ⟨_, halts⟩, none, written⟩)))))
  | @fault pc f s rate fails code status written =>
    have h32 : 32 ≤ s ∧ s ≤ 41 := by cases f <;> simp only [faultStatus, Option.some.injEq, reduceCtorEq] at code <;> omega
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rate, pc, status ▸ ⟨h32.1, h32.2, .inl ⟨pc, f, fails, code, rfl⟩⟩, written⟩)))))
  | after rate reads status written => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rate, _, ⟨status.1, status.2, .inr reads⟩, written⟩)))))

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr}
  {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **Each return of a call is one that the statement allows.** A path that ends in no return is at 2658, at a named stop, or at one of the two open ends. -/
theorem CallEnd.outcome {L : List MachineState} (h : CallEnd Block b tb off cd S k ks ke M t x L) :
    (∃ st ∈ L, st.pc = retOf b.m0 ∧ ProverAsm.Statement.ProveOutcome x b.outp b.buf b.cap st.data.dmem (ProverAsm.Statement.status st.data)) ∨ (∃ f ∈ L, f.pc = Host.addrOf (cd + 2658)) ∨
      (∃ st ∈ L, CallStop b tb off cd S st) ∨ (∃ st ∈ L, st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ x.execution = .error (0, .outOfMemory)) ∨
      ∃ st ∈ L, ∃ err, LanesLost err ⟨b.m0, Host.addrOf b.k⟩ st := by
  cases h with
  | returned mem back => exact .inl ⟨_, mem, back.pc, back.status.outcome⟩
  | refused mem back status =>
    exact .inl ⟨_, mem, back.ret.1, status.elim (fun h ↦ .inr (.inr (.inl h))) fun ⟨h1, h2, h3⟩ ↦ .inr (.inr (.inr (.inl ⟨h2, h1, h3⟩)))⟩
  | built _ _ _ _ _ _ _ _ _ _ _ ready =>
    obtain ⟨f, hf, _, _, _, _, _, _, _, _, -, -, -, -, _, _, _, _, _, _, h⟩ := ready
    exact .inr (.inl ⟨f, hf, h.pc⟩)
  | stopped mem stop => exact .inr (.inr (.inl ⟨_, mem, stop⟩))
  | frame mem _ fails at_ _ _ => exact .inr (.inr (.inr (.inl ⟨_, mem, at_, fails⟩)))
  | lost mem _ _ _ _ lanes => exact .inr (.inr (.inr (.inr ⟨_, mem, _, lanes⟩)))

/-- **Each return of a call is one that the statement allows.** A path that ends in no return is at 2658 or at a named stop. -/
theorem CallEndClosed.outcome {L : List MachineState} (h : CallEndClosed Block b tb off cd S k ks ke M t x L) :
    (∃ st ∈ L, st.pc = retOf b.m0 ∧ ProverAsm.Statement.ProveOutcome x b.outp b.buf b.cap st.data.dmem (ProverAsm.Statement.status st.data)) ∨ (∃ f ∈ L, f.pc = Host.addrOf (cd + 2658)) ∨
      (∃ st ∈ L, CallStop b tb off cd S st) ∨
      ∃ st ∈ L, ∃ σ m, SegStopLanes AtStop (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st := by
  cases h with
  | returned mem back => exact .inl ⟨_, mem, back.pc, back.status.outcome⟩
  | refused mem back status =>
    exact .inl ⟨_, mem, back.ret.1, status.elim (fun h ↦ .inr (.inr (.inl h))) fun ⟨h1, h2, h3⟩ ↦ .inr (.inr (.inr (.inl ⟨h2, h1, h3⟩)))⟩
  | built _ _ _ _ _ _ _ _ _ _ _ ready =>
    obtain ⟨f, hf, _, _, _, _, _, _, _, _, -, -, -, -, _, _, _, _, _, _, h⟩ := ready
    exact .inr (.inl ⟨f, hf, h.pc⟩)
  | stopped mem stop => exact .inr (.inr (.inl ⟨_, mem, stop⟩))
  | segment mem _ stop => exact .inr (.inr (.inr ⟨_, mem, _, _, stop⟩))

/-- `rate_of_known` with what the return says of `POOL`: set up at the call, it is set up at the return. -/
theorem rate_of_known_pool {So : Nat} (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) (I : LegalCall b x R tb cell off M t)
    (hρ : ¬ x.RateOk)
    {st : MachineState} (h : (EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st) :
    Eventually (step1 Host.exe) (fun st ↦ (ErrorBack b tb off M t x st ∧ (¬ PoolUninit b.m0.dmem → ¬ PoolUninit st.data.dmem)) ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st) st := by
  obtain ⟨_, hcp⟩ := (runCode hl hm hcd).cpuProve
  have b1 := B.build
  have b2 := B.once
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain rfl := I.cellEq
  rcases h with h | ⟨hpc, σ, program, bl, A, -, hld, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, hfr⟩
  · exact .done _ (.inr h)
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  refine (return_from_call_fact (Q := fun d ↦ ¬ PoolUninit b.m0.dmem → ¬ PoolUninit d) (G := fun _ ↦ False) (C := C₀) I hxo hpath hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
    (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hf (by omega)) hlib'.1
    (fun _ h ↦ by rw [ProverX64V3Clmul.Shim.CpuProve.proveBytes_rate hρ] at h; cases h) Z hM hup hnew hfr A ⟨tabled_start (vocab_restart A.shared.shared.1), A.shared.shared.2⟩ hld a9
    (fun h ↦ ⟨h, fun hu ↦ pool_kept h (pool_at_call A hu)⟩) (publish_rate hcp A hρ (by omega))).mono fun st h ↦ ?_
  obtain ⟨⟨r1, r2, r3, r4, -, r6⟩, ⟨hrate, hbuf, r, -, hw⟩, ⟨σe, M', t', hk⟩, hk'⟩ := h.resolve_right id
  unfold Reported ProverX64V3Clmul.Shim.Run.W ProverAsm.Model.End.entryWrites at hw
  simp only [ite_eq_right (Nat.not_le.2 hrate), ProverX64V3Clmul.Shim.CpuProve.proveBytes_rate hρ, ProverAsm.Model.Shim.proveWrites, ite_eq_right hbuf] at hw
  exact .inl ⟨⟨r1, r2, r3, r4, r6, .rate hρ hw.1 hw.2, σe, M', t', hk, hk.kept.laterCalls I hxo hk.rt.2.1 hk.rt.2.2⟩, hk'⟩

/-- **From `cpu::prove`'s call on, with a rate that is not taken**: the ends of `prove_rate_or`, with no premise on `start`. -/
theorem rate_of_known {So : Nat} (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) (I : LegalCall b x R tb cell off M t)
    (hρ : ¬ x.RateOk)
    {st : MachineState} (h : (EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st) :
    Eventually (step1 Host.exe) (fun st ↦ ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st) st :=
  (rate_of_known_pool hl hm hp hcd hpath hxo B I hρ h).mono fun _ ↦ Or.imp_left And.left

/-- **`prove_rate`, where `start` may also stop in `E'`**. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_rate_or {E' : MachineState → Prop} {So : Nat} (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R) (hρ : ¬ x.RateOk) :
    Eventually (step1 Host.exe) (fun st ↦ (ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain rfl := I.cellEq
  refine (prove_to_call_or (C₀ := C₀) hl hp hpath hlk hxo B I hMx hstart).bind fun st ⟨h, _⟩ ↦ ?_
  rcases h with h | h
  · exact (rate_of_known hl hm hp hcd hpath hxo B I hρ h).mono fun _ h ↦ .inl h
  · exact .done _ (.inr h)

/-- **A legal call of Prove with a rate that it does not take** (`hρ`), for any input: Prove returns with status 16 (`INVALID_RATE`), or before `cpu::prove`'s call, or an allocation of `start` fails.
There is no other stop: `cpu::prove` calls nothing before it tests the rate. -/
theorem prove_rate {So : Nat} (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb) (hρ : ¬ x.RateOk) :
    Eventually (step1 Host.exe) (fun st ↦ ErrorBack b tb off M t x st ∨ EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_rate_or (E' := fun _ ↦ False) hl hm hp hcd hpath hlk hxo B I hMx (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hρ).mono fun _ h ↦ h.resolve_right id

/-- **A return before `cpu::prove`'s call, or a failed allocation, is an end of the call.** -/
theorem callEnds_early {Ln : Prop} {cell : BitVec 64} (I : LegalCall b x R tb cell off M t) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) {st : MachineState} {l : List MachineState} (hm : st ∈ l)
    (h : EarlyBack (Block := Block) noRun b tb off M x st ∨ AllocAbort st) : (Ln → CallEndClosed Block b tb off cd S k ks ke M t x l) ∧ (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x l) := by
  have hbuf : ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) := fun ⟨h1, h2⟩ ↦ (I.hyp.output.2.2.2.2 h1).1 (BitVec.eq_of_toNat_eq h2)
  exact h.elim (fun h ↦ have h4 := noRun_status hv hrate hbuf h.ret.2.2.2.2.1; ⟨fun _ ↦ .refused hm h h4, fun _ ↦ .refused hm h h4⟩) fun h ↦ ⟨fun _ ↦ .stopped hm (.abort h), fun _ ↦ .stopped hm (.abort h)⟩

/-- **An end of a run that fails is an end of the call**, for a list `l` that has its state. -/
theorem callEnds_of_fault {Ln : Prop} {cell : BitVec 64} (I : LegalCall b x R tb cell off M t) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) (hρ : x.RateOk) {pc : Nat} {f : Exec.Fault} (hx : x.execution = .error (pc, f))
    {st : MachineState} {l : List MachineState} (hm : st ∈ l)
    (h : (Ln → FaultEndClosed (noRun (Block := Block)) b tb off S M t x pc f st) ∧ (¬ Ln → FaultEnd (noRun (Block := Block)) b tb off S M t x pc f st)) :
    (Ln → CallEndClosed Block b tb off cd S k ks ke M t x l) ∧ (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x l) := by
  -- a return with the error `err` of a run that fails
  have back : ∀ {err : ExecError} {σ : RtState} {M' : BitVec 64 → Prop} {t' : Option GPowHdr}, LateReturn (Block := Block) (faultCallees err) b tb M t x st → ProverAsm.Statement.status st.data = err.fault.code →
      ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 err.pc → (x.RateOk ∧ x.FaultsWith err.fault.code err.pc) → (¬ x.ReadsUnwritten → faultStatus f = some err.fault.code ∧ err.pc = pc) →
      LateKept b tb off M t σ M' t' st.data → LaterCalls b tb off σ M' t' st.data → ErrorBack b tb off M t x st := fun ret status written allowed exact_ state later ↦ by
    refine ⟨ret.1, ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.2.2.2.2.2, ?_, _, _, _, state, later⟩
    by_cases hr : x.ReadsUnwritten
    · exact .after hρ hr (by rw [status]; exact ⟨allowed.2.1, allowed.2.2.1⟩) written
    · obtain ⟨g1, rfl⟩ := exact_ hr
      exact .fault hρ hx g1 status written
  refine ⟨fun hL ↦ ?_, fun hL ↦ ?_⟩
  · replace h := h.1 hL
    cases h with
    | returned _ _ ret status written allowed exact_ state later => exact .returned hm (back ret status written allowed exact_ state later)
    | noted _ _ _ ret status allowed state later => exact .returned hm ⟨ret.1, ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.2.2.2.2.2, .unwritten hρ allowed.2.1 status allowed.2.2, _, _, _, state, later⟩
    | early h => exact (callEnds_early I hv hrate hm h).1 hL
    | halted _ _ _ called stop =>
      rcases stop with h | h | h
      · exact .stopped hm (.abort h)
      · exact .stopped hm (.setup h)
      · exact .stopped hm (.segment called h)
    | inside called stop =>
      rcases stop with h | h | h
      · exact .stopped hm (.alloc h)
      · exact .stopped hm (.setup h)
      · exact .segment hm called h
  · replace h := h.2 hL
    cases h with
    | returned _ _ ret status written allowed exact_ state later => exact .returned hm (back ret status written allowed exact_ state later)
    | noted _ _ _ ret status allowed state later => exact .returned hm ⟨ret.1, ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.2.2.2.2.2, .unwritten hρ allowed.2.1 status allowed.2.2, _, _, _, state, later⟩
    | frame at_ _ made large fault => exact .frame hm hρ (by rw [hx, fault.1, fault.2]) at_ made large
    | early h => exact (callEnds_early I hv hrate hm h).2 hL
    | halted _ _ _ called stop =>
      rcases stop with h | h | h
      · exact .stopped hm (.abort h)
      · exact .stopped hm (.setup h)
      · exact .stopped hm (.segment called h)
    | inside called stop =>
      rcases stop with h | h | h
      · exact .stopped hm (.alloc h)
      · exact .stopped hm (.setup h)
      · exact .stopped hm (.segment called h)
    | lost _ _ allowed exact_ lanes => exact .lost hm hρ hx allowed.2 exact_ lanes

/-- **The end of a run that halts (`RunOut`) is an end of the call.** -/
theorem callEnds_of_run {Ln : Prop} {cell : BitVec 64} (I : LegalCall b x R tb cell off M t) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) (hρ : x.RateOk) {ex : Execution x.prog} (hx : x.execution = .ok ex)
    {Rp : ReplayFacts x.prog x.input ex} (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) {l : List MachineState}
    (h : RunOut .any AtStop AtStop AtStop LayoutCause (noRun (Block := Block)) b tb off cd S k ks ke M t x Rp l) :
    (Ln → CallEndClosed Block b tb off cd S k ks ke M t x l) ∧ (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x l) := by
  have last : ∀ {l' L' : List MachineState} {q : MachineState}, l' ++ [q] <+ L' → q ∈ L' := fun h ↦ h.subset (List.mem_append_right _ (List.mem_singleton_self _))
  cases h with
  | refused path _ back => exact callEnds_early I hv hrate (last path) (.inl back)
  | late path _ _ made serial back =>
    have ret := back.ret
    have back := (⟨ret.1, ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.2.2.2.2.2, .stack hρ hx (back.large.proof_none hv made serial hx Rp hparts) back.status back.output, back.state⟩ : ErrorBack b tb off M t x _)
    exact ⟨fun _ ↦ .returned (last path) back, fun _ ↦ .returned (last path) back⟩
  | built path started at_ made serial fits call steps passes ready => exact ⟨fun _ ↦ .built hρ hx path started at_ made serial fits call steps passes ready, fun _ ↦ .built hρ hx path started at_ made serial fits call steps passes ready⟩
  | stopped mem stop _ _ _ => exact ⟨fun _ ↦ .stopped mem (.run stop), fun _ ↦ .stopped mem (.run stop)⟩

/-- **`prove_call` and `prove_call_closed` in one**: with `Ln` the end is in `CallEndClosed`, without it in `CallEnd`; or a state in `E'`, which the premise allows as a stop of `start`, is on the list. -/
theorem prove_call_if_or {Ln : Prop} {E' : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (((Ln → CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∧ (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l))) ∨ ∃ q ∈ (⟨b.m0, Host.addrOf b.k⟩ :: l), E' q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  -- an end at one state is an end on the path to it
  have path : ∀ {P : MachineState → Prop}, Eventually (step1 Host.exe) P ⟨b.m0, Host.addrOf b.k⟩ → (∀ st l, st ∈ l → P st → (((Ln → CallEndClosed Block b tb off cd S k ks ke M t x l) ∧ (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x l)) ∨ ∃ q ∈ l, E' q)) →
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (((Ln → CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∧ (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l))) ∨ ∃ q ∈ (⟨b.m0, Host.addrOf b.k⟩ :: l), E' q)) ⟨b.m0, Host.addrOf b.k⟩ := fun h f ↦
    (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun st ⟨h, hr⟩ ↦ by
      obtain ⟨l, hl⟩ := runs_steps hr
      exact ⟨_, hl, f _ _ (by simp) h⟩
  by_cases hρ : x.RateOk
  swap
  · exact path (prove_rate_or (C₀ := noRun) hl hm hp hcd L.path hlk hxo B I hMx hstart hρ) fun st l hm h ↦
      h.elim (fun h ↦ .inl (h.elim (fun h ↦ ⟨fun _ ↦ .returned hm h, fun _ ↦ .returned hm h⟩) (callEnds_early I hv hrate hm))) fun h ↦ .inr ⟨st, hm, h⟩
  rcases hx : x.execution with ⟨pc, f⟩ | ex
  · -- the statement's executor fails
    refine path (prove_fault_if_or (Ln := Ln) (C₀ := noRun (Block := Block)) hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx) fun st l hm h ↦ ?_
    rcases h with h | h
    swap
    · exact .inr ⟨st, hm, h⟩
    refine .inl ?_
    exact callEnds_of_fault I hv hrate hρ hx hm h
  · -- it halts
    obtain ⟨Rp, hparts⟩ := hrep ex hx
    refine (prove_run_or (E' := E') (C₀ := noRun (Block := Block)) (md := .any) trivial (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ ↦ .wide) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hx Rp hparts).mono fun st ⟨l, hs, h⟩ ↦ ⟨l, hs, ?_⟩
    rcases h with h | ⟨q, hq, h⟩
    swap
    · exact .inr ⟨q, List.mem_cons_of_mem _ hq, h⟩
    refine .inl ?_
    exact callEnds_of_run I hv hrate hρ hx hparts h

/-- **`prove_call` and `prove_call_closed` in one**: with `Ln` the end is in `CallEndClosed`, without it in `CallEnd`. -/
theorem prove_call_if {Ln : Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (Ln → CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ∧ (¬ Ln → CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l))) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_call_if_or (E' := fun _ ↦ False) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hrep).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.resolve_right fun ⟨_, _, h⟩ ↦ h⟩

/-- **`prove_call`, where `start` may also stop in `E'`**. `hstart` is asked at each state that `AtStart` allows for this call. The further end: a state in `E'` is on the list. -/
theorem prove_call_or {E' : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ (⟨b.m0, Host.addrOf b.k⟩ :: l), E' q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_call_if_or (Ln := False) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate hstart hrep).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.imp_left fun h ↦ h.2 id⟩

/-- **A legal call of Prove with any valid input comes to an end of `CallEnd`**, on a list of all states of a run from the entry to it. The premises are those of `prove_run` without the ones on the statement's executor
and with a weaker one on the rate (`hrate`, as in `ProveCorrect`). `hrep`: if the executor halts, its execution has its replay. That is so for each input, but this package can not import the
proof: `ProverEnd.prove_any_call` is this theorem without the premise. -/
theorem prove_call
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ CallEnd Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_call_or (E' := fun _ ↦ False) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hrep).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.resolve_right fun ⟨_, _, h⟩ ↦ h⟩

/-- **`prove_call_closed`, where `start` may also stop in `E'`**. `hstart` is asked at each state that `AtStart` allows for this call. The further end: a state in `E'` is on the list. -/
theorem prove_call_closed_or {E' : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ (⟨b.m0, Host.addrOf b.k⟩ :: l), E' q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_call_if_or (Ln := True) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate hstart hrep).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.imp_left fun h ↦ h.1 trivial⟩

/-- **`prove_call` without its two open ends**: a legal call of Prove with any valid input comes to an end of `CallEndClosed`, on a list of all states of a run from the entry to it, from the same premises.
Limit: the contract of `start` (`hstart`) is a premise. It excludes a refused request for random bytes; coverage of a real process is not established. -/
theorem prove_call_closed
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ CallEndClosed Block b tb off cd S k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_call_closed_or (E' := fun _ ↦ False) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hrate (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hrep).mono fun _ ⟨l, hs, h⟩ ↦ ⟨l, hs, h.resolve_right fun ⟨_, _, h⟩ ↦ h⟩
end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.StackTooLarge.no_witness
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.StackTooLarge.proof_none
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.noRun_status
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallStatus.outcome
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallEnd.outcome
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallEndClosed.outcome
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_rate
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.rate_of_known
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.callEnds_of_fault
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.callEnds_of_run
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_rate_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_closed
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_closed_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_if
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_call_if_or
