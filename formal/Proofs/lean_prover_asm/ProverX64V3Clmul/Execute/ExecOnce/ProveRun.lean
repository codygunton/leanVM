module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverX64V3Clmul.Execute.ExecOnce.WholeSteps
public import ProverX64V3Clmul.Execute.ExecOnce.LateProve
public import ProverX64V3Clmul.Execute.ExecOnce.LaterCalls
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# One call of Prove, from its entry to one of its ends (x86-64)

**`prove_run`** is the one end theorem for a legal call of `leanvm_prover_prove` with a valid input on which the statement's executor halts (`hex`, with the facts on its replay). Each run from its entry comes to a state `st` for
which there is a run from the entry to `st`, given by the list of all its states, of which `RunOut` says one of these. That this is the way by which each run came to `st` is not said:

- `refused`: Prove returned with an error of the input that it finds before `cpu::prove`'s call. The state that the process keeps is there. A later call
  is legal on the conditions of `LaterCalls` (the caller keeps what the process owns, `CallerKeeps`, and gives its own part of the new call, `CallerInput`);
- `late`: Prove returned with **status 18**: the stack of the run's layout is too large. The caller's blocks are kept. A later call is legal on the same conditions;
- `built`: the listed run has all its steps, in order, to the end of the trace's drop (2658), and there all that the next stage gets (`AtCommit`). Its stack is not too large;
- `stopped`: the listed run came to its **first listed stop**: a state that `RunStop` lists, and no state of the list before it is one of these. How far that run came is there too: the chain of `prove_passes`, each
  leg up to its first stop. The list is by states, not by causes. `RunStop.segment` is any state at the entry of an allocation failure, of a capacity overflow or of `resume_unwind` (`JoinStop`), with no
  tie to a call of `segments::run`.

All that a case says is of the same path, the same program and the same serial run. The size of the run's stack decides
between `late` and `built` (`StackTooLarge`).

**`prove_run_setups`**: the same with the setups' contracts for named ends as added premises. Then a stop inside a setup is itself one of these ends.

**Not said.** That the build finishes: each run may be at a stop, and why an allocation fails is not said. That Prove returns with a proof: nothing is said after 2658. That `late` leaves no block behind: a
live block of the return that is not one of the call is in memory that Prove could take (`LateKept.new`), and it is not said that it is one that a later call uses. What the call does on an input for which
the executor does not halt: there the run may read a cell that was never written, and `prove_execution` returns status 17. Under `hex` the run has no such read (`SerialRun.noted_nil`), so 17 is not an end here.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Layout.X64.Build.S4 (FillsTo)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (EachTrace Runs Steps Can CanIn ChainKind namedLeg firstLeg SetupsEnd setupsEnd_of)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf PassesOn PassHead PassStep.exit)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open scoped List

@[expose] public section

/-- **The stack of the run's layout is too large**, for the serial run `y`, `es` of `program`: the layout of the program's length, the memory's length and the six tables' row counts has a stack of more than
`maxLogStack`. Where the statement's executor halts it is the one input error that `prove_execution` finds (`lateResult_iff`). -/
def StackTooLarge (Block : Type) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) : Prop :=
  LeanVM.Parameters.Whir.maxLogStack < (ProverAsm.Model.Layout.layoutOf program.decoded.prog.length.log2 (serialExec (Block := Block) program y es).mem.len.log2
    (Vector.ofFn fun i : Fin 6 ↦ (ProverX64V3Clmul.Shim.ProveExec.rowCounts (serialExec (Block := Block) program y es).trace).getD i.val 0)).shape.mu

/-- **Prove's return `st` with status 18**, for the serial run `y`, `es` of `program`, whose stack is too large. -/
structure LateBack [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option Hints.GPowHdr) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (st : MachineState) : Prop where
  large : StackTooLarge Block program y es
  /-- The return address, RSP, the callee-saved registers, the output that the model gives, and the memory that did not change. -/
  ret : LateReturn (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) b tb M t x st
  /-- The status is `status::WITNESS_OUT_OF_RANGE`. -/
  status : ProverAsm.Statement.status st.data = 18
  /-- The length and the fault's `pc` are zero. -/
  output : ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 0
  /-- The process there: the state that a later call needs, and the caller's own blocks, live with their bytes. `LaterCalls`: a later call is legal if the caller meets `CallerKeeps`, `CallerInput` and the
  other conditions there. -/
  state : ∃ σ M' t', LateKept b tb off M t σ M' t' st.data ∧ LaterCalls b tb off σ M' t' st.data

/-- **Prove's return `st` with an error of the input that it finds before `cpu::prove`'s call.** -/
structure EarlyBack [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (st : MachineState) : Prop where
  /-- The return address, RSP, the callee-saved registers, the status, length and fault's `pc` that the model gives, and the memory that did not change. -/
  ret : ReturnK C₀ b tb x st
  /-- The process there, with the runtime at `σ`: it owns only what it owned at the call or what was unmapped there; the state that a later call needs; each block that was live at the call is live.
  `LaterCalls`: a later call is legal if the caller meets `CallerKeeps`, `CallerInput` and the other conditions there. That no other block is live is not said. -/
  state : ∃ σ t', RtAt b.rt σ st.data.dmem ∧ (∀ q, σ.own q → b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone) ∧ KeptState σ tb off (withTables M st.data.dmem) t' st.data ∧ (∀ c ∈ b.σ₀.live, c ∈ σ.live) ∧
    LaterCalls b tb off σ (withTables M st.data.dmem) t' st.data

/-- **The state `f` at 2658 with all that the next stage gets**, for the run that `execute_once` published from `cpu::prove`'s call at `m0`: the memory's page count `P`, the entry `mx` of
`prove_execution` with that run, the build's start `m1` with the arguments `a`, whose rows are those of the statement's execution `ex`, and `AtCommit`. -/
def CommitReady [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (tb : BitVec 64) (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 : MachineData)
    (f : MachineState) : Prop :=
  ∃ (P : Nat) (C : Callees (EntryTypes RunTrace Block)) (mx : MachineData) (σ1 : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m1 cut : MachineData),
    (P = y.1.pages ∨ P = y.1.pages + 1 ∧ y.1.used = y.1.pages * ProverAsm.Model.Execute.page) ∧
    (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧
    AtExecutionWith (OwnBlocks σ0 (Hm m0.dmem)) C (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho
      ⟨mx, Host.addrOf cd⟩ ∧
    ProverAsm.Contract.Prove.Handoff.Entry b.rt (execStack b + 8) σ1 tb off x (reg mx .r8) ex.memory Rp.steps hold a m1 ∧
    ∃ σ T pool wp sc w, AtCommit b H (execStack b + 8) cd tb off x (reg mx .r8) hold a m1 cut σ T pool wp sc w f

/-- **What a call of Prove from `b` came to**, on the path `L` from its entry, where the setups of `TOPOLOGY` and of `POOL` end in `Et` and in `Ep` (`W`: those and the stop entries), a stop in `layout_of` has a cause in `Lc`, and `md` is how much is said of a stop in `segments::run`, for the statement's execution `ex` on the input `x` and its replay `Rp`. `H`: the memory that the calls of Prove share, `Hm` with
`TABLES`' buffers. Each state that a case names is on `L`, in the order of its `path`. -/
inductive RunOut [CallShape] [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (W Et Ep : MachineState → Prop) (Lc : LayoutEnds) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (M : BitVec 64 → Prop)
    (t : Option Hints.GPowHdr) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L : List MachineState) : Prop
  /-- **An error of the input that Prove finds before `cpu::prove`'s call**: `start` returned at `r`, and Prove at `q` (`EarlyBack`). -/
  | refused {r q : MachineState} (path : [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [q] <+ L) (started : StartReturned callRepr b tb x r) (back : EarlyBack C₀ b tb off M x q)
  /-- **A stack that is too large, status 18**: `start` returned at `r`, `cpu::prove` was called at `q` on the `program` that `start` made, and Prove returned at `f` (`LateBack`). -/
  | late {r q f : MachineState} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}
      (path : [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [q] ++ [f] <+ L) (started : StartReturned callRepr b tb x r) (called : q.pc = Kraken.label! cpuProveLabel)
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es) (back : LateBack Block b tb off M t x program y es f)
  /-- **The build is at its end and the trace is dropped.** `path`: `start`'s return `r`, `cpu::prove`'s call at `m0`, the first call of `execute_once` at `m`, its call `c` of `segments::run`. `made`,
  `serial`: the program and its serial run. `fits`: its stack is not too large. `steps`: all steps from there on, in order: each pass of `segments::run`, the return of the call, the
  second call if the first had no result, `prove_execution`'s entry, 69, 118, 1856, 2009, the six fills, 2656 and 2658. `passes`: no pass of the model's run is left out. `ready`: a
  state of the path at 2658 with all that the next stage gets. -/
  | built {r : MachineState} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState}
      {m0 m : MachineData} {c : SegRun.Top.Ctx}
      (path : [⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] <+ L)
      (started : StartReturned callRepr b tb x r) (at_ : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0)
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es) (fits : ¬ StackTooLarge Block program y es) (call : RunCall b.rt tb off S ks x program m c)
      (steps : HeadsOnOf namedLeg true (fun _ ↦ False) off (ReturnedWhole Ep False (sharedMem tb M t) Block PagesOf b tb off cd S k ke (callMem tb M t) x Rp program y es bl0 σ0 m0 m L) L c
        ([⟨b.m0, Host.addrOf b.k⟩] ++ [r] ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩]))
      (passes : ∀ (n : Nat) (s : WalkState GPow), PassHead c.plan c.threads c.x0 n s → ∃ c' st, st ∈ L ∧ Face44 c' s st)
      (ready : ∃ f ∈ L, CommitReady Block b (sharedMem tb M t) tb off cd (callMem tb M t) x Rp program y es bl0 σ0 m0 f)
  /-- **The path came to its first listed stop**: `st` is a state that `RunStop` lists, for the states that a run from the entry can come to, and the first such state on `L`: none before it is at one (`first`). `steps`: the
  chain of `prove_passes`, each leg up to its first stop, so how far the path is known to have come. -/
  | stopped {st : MachineState} {D L' : List MachineState} (mem : st ∈ L) (stop : RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd st) (path : L = D ++ st :: L')
      (first : ∀ q ∈ D, ¬ RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q)
      (steps : ProvePassesOf firstLeg true md W Et Ep Lc PagesOf AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb M t) (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩])

end

public section

section
variable [Host] {off : Nat} {End : List MachineState → Prop} {L : List MachineState}

omit [Host] in
private theorem mem_last {α : Type} {L D : List α} {a : α} (h : D ++ [a] <+ L) : a ∈ L := h.subset (List.mem_append_right _ (List.mem_singleton_self a))

omit [Host] in
/-- **Where the statement's executor halts, the serial run notes no unwritten read.** -/
theorem _root_.ProverAsm.Contract.Prove.SerialRun.noted_nil {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}
    {ex : Execution x.prog} (hs : SerialRun x program m y es) (hv : ProverAsm.Statement.ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program) (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    y.1.unwrittenReads = #[] := by
  obtain ⟨m', y', es', hs', h⟩ := serialRun_of_execute hv made hex
  have hnd : (program.decoded.witness.map (·.1)).Nodup := by
    rw [(made.context hv).2.2.1]
    exact hv.2.2.2.2
  have hgt := ProverAsm.Model.Execute.givenTwice_eq_false hnd
  have he := congrArg (·.unconstrainedReads) (Except.ok.inj ((hs.executeOnce hgt).symm.trans (hs'.executeOnce hgt)))
  exact he.trans h

omit [Host] in
/-- The first state of a list that has `p`. -/
private theorem exists_first {α : Type} {p : α → Prop} : ∀ {L : List α}, (∃ a ∈ L, p a) → ∃ D a L', L = D ++ a :: L' ∧ p a ∧ ∀ b ∈ D, ¬ p b
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | c :: L, ⟨a, ha, h⟩ => by
    by_cases hc : p c
    · exact ⟨[], c, L, rfl, hc, fun _ h ↦ absurd h List.not_mem_nil⟩
    · obtain ⟨D, a, L', rfl, h1, h2⟩ := exists_first ⟨a, (List.mem_cons.1 ha).resolve_left fun e ↦ hc (e ▸ h), h⟩
      exact ⟨c :: D, a, L', rfl, h1, fun b hb ↦ (List.mem_cons.1 hb).elim (fun e ↦ e ▸ hc) (h2 b)⟩

/-- With no stop, the passes come to their end. -/
theorem passesOn_end {ws : Bool} : ∀ {k : Nat} {c : SegRun.Top.Ctx} {s : WalkState GPow} {D : List MachineState}, PassesOn namedLeg ws (fun _ ↦ False) off End L k c s D → ∃ D', End D'
  | 0, _, _, _, h => h.elim
  | _ + 1, _, _, _, h => by
    obtain ⟨_, _, -, h⟩ := PassStep.exit h
    rcases h with (h | ⟨-, -, h⟩ | ⟨_, _, -, -, -, h⟩) | ⟨_, _, _, _, -, _, -, h⟩
    · exact h.elim
    · exact ⟨_, h⟩
    · exact passesOn_end h
    rcases h with h | ⟨_, -, -, _, -, h⟩
    · exact h.elim
    rcases h with h | ⟨-, -, -, h⟩ | ⟨-, _, -, h⟩
    · exact h.elim
    · exact ⟨_, h⟩
    rcases h with h | ⟨_, -, -, -, h⟩
    · exact h.elim
    · exact passesOn_end h

omit [Host] in
/-- With no stop, the fills come to their end. -/
theorem fillsTo_end {Call : Nat → MachineState → Prop} {Done : Nat → MachineState → MachineState → Prop} : ∀ {n t : Nat} {C : List MachineState}, FillsTo L Call Done (fun _ ↦ False) End n t C → ∃ C', End C'
  | 0, _, _, h => ⟨_, h⟩
  | _ + 1, _, _, ⟨_, _, h⟩ => by
    obtain ⟨-, _, -, h⟩ := h.resolve_left id
    exact fillsTo_end (h.resolve_left id).2

variable {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {cd S k ke : Nat} {H : BitVec 64 → Prop} {Ep : MachineState → Prop} {Block : Type} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog}
  {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState}
  {m0 m : MachineData} {D : List MachineState}

/-- **The steps from `prove_execution`'s entry with no error end at 2658** (`CommitReady`). -/
theorem EntryWhole.ready [CallShape] (h : EntryWhole Ep False H Block PagesOf b tb off cd Hm x Rp program y es bl0 σ0 m0 L D) (hv : ProverAsm.Statement.ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program)
    (hser : SerialRun x program m1 y es) : ∃ f ∈ L, CommitReady Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 f := by
  obtain ⟨⟨mx, _⟩, -, rfl, C, P, hP, hC, e1, σ1, _, _, _, _, _, _, h⟩ := h
  rcases h with ⟨_, -, h | ⟨-, _, -, h⟩⟩ | ⟨d, m2, σ, M, a, -, -, hE, w, j, -, -, -, -, -, h⟩
  · exact h.1.elim
  · exact h.1.elim
  obtain ⟨_, e, f, hf, -, -, -, -, σd, T, pool, wp, sc, v, hc⟩ : ∃ C', EndWhole b H (execStack b + 8) cd σ M tb off x (reg mx .r8) _ a m2 w L C' :=
    h.elim fillsTo_end fun ⟨_, _, _, _, h⟩ ↦ fillsTo_end h
  exact ⟨f, mem_last hf, P, C, mx, σ, _, a, m2, w.data, hser.pages_cases hv made hP.1 hP.2, hC, e1, hE, σd, T, pool, wp, sc, v, hc⟩

theorem ReturnedWhole.ready [CallShape] (h : ReturnedWhole Ep False H Block PagesOf b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D) (hv : ProverAsm.Statement.ValidInput x)
    (made : ProverX64V3Clmul.Shim.StartProgram x program) (hser : SerialRun x program m1 y es) : ∃ f ∈ L, CommitReady Block b H tb off cd Hm x Rp program y es bl0 σ0 m0 f := by
  obtain ⟨_, -, -, -, -, ⟨-, h⟩ | ⟨-, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, h⟩⟩ := h
  · exact h.ready hv made hser
  · exact h.ready hv made hser

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **From `cpu::prove`'s call at `m0`**, the last of `D`: a state `f` of the path is at the build's start, and the run's stack is not too large; or at Prove's return with status 18
(`LateBack`); or at a stop. -/
@[expose] def LateOn (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (Et Ep : MachineState → Prop) (Lc : LayoutEnds) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) (x : ProverAsm.Statement.Input)
    (_ : MachineData) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (L D : List MachineState) : Prop :=
  ∃ f, D ++ [f] <+ L ∧ (¬ StackTooLarge Block program y es ∨ LateBack Block b tb off M t x program y es f ∨ RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd f)

/-- **The ordered steps and the return with a late error, on one path**, from `start`'s return `r`. The premises are those of `prove_run_causes_or`, but none on `start`. -/
theorem run_passes_of_started_in {μ : ChainKind} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep Sp : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- the state at `start`'s return
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ [⟨b.m0, Host.addrOf b.k⟩] r (fun L ↦ ProvePassesWith namedLeg true md W Et Ep Lc PagesOf (EarlyBack C₀ b tb off M x) (LateOn md Et Ep Lc Block b tb off cd M t x) Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t)
        (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have b3 := B.layout
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain rfl := I.cellEq
  refine passes_of_started_in hLc (ws := true) (md := md) (C₀ := C₀) (Sp := Sp) (Xr := EarlyBack C₀ b tb off M x) (X := LateOn md Et Ep Lc Block b tb off cd M t x) (N := PagesOf) (fun _ _ h ↦ h) hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ
    hex Rp hparts ?_ ?_ hr
  · rintro q h1 ⟨σ, t', hk⟩
    have hK := hk.state I hxo hMx
    exact ⟨h1, σ, t', ⟨hk.inv, hk.live, hk.got⟩, hk.fresh, hK, hk.blocks, hK.laterCalls I hxo hk.live hk.got⟩
  · intro D σ0 program bl0 m0 m1 y es A hs hld hE hR hser
    obtain ⟨σ', m1', m', L', d, Z, hM, hup, hnew, hfr⟩ := hR
    have hu : (serialExec (Block := Block) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 (hser.noted_nil hv A.made hex)
    have hN0 : PoolUninit m0.dmem → SetupsEnd Et Ep b.rt tb off := fun hu ↦ hN (Classical.byContradiction fun hn ↦ by
      obtain ⟨_, _, h, -⟩ := vocab_iff.1 A.shared.shared.1
      exact (h.thr.2 hn).2 hu)
    have once := once_mode (md := md) hW hEt hEp (Block := Block) hpl hks hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ hmd hN0
    have hcpu := publish_late_error_causes hLc K L E B hcp hcw A hs once hlib.1 (by omega) fun P hP C hC ↦ runsProg_of_serial hv A.made hser hex Rp hparts hP (hC _ _ _)
    have hret := late_from_call I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
      (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh B.df hf (by omega)) hlib'.1 hρ Z hM hup hnew hfr A hs hld hE (hcpu.mono fun _ h ↦ or_left_comm.1 h)
    refine .next hret fun f hf k0 k1 ↦ .pure fun _ hL ↦ ⟨f, hL, ?_⟩
    rcases hf with ⟨k1, k2, ⟨k4, k5⟩, σe, M', t', k3⟩ | h | ⟨_, h1, h⟩ | h
    · exact .inr (.inl ⟨(lateResult_iff hu).1 k1, k2, (k4.resolve_left fun h ↦ h.1 hu).2.2, k5, σe, M', t', k3, k3.kept.laterCalls I hxo k3.rt.2.1 k3.rt.2.2⟩)
    · exact .inl fun hs ↦ h.2 ((lateResult_iff hu).2 hs)
    · exact .inr (.inr (.layout (k0.trans h1) h))
    · rcases h.resolve_right fun hn ↦ hn (k0.trans k1) with h | h | h
      · exact .inr (.inr (.alloc (.inl h)))
      · exact .inr (.inr (.setup h))
      · exact .inr (.inr (.segment (h.map fun _ h ↦ h.1)))

/-- `run_passes_of_started_in` for some path (`Can`). -/
theorem run_passes_of_started {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep Sp : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- the state at `start`'s return
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    Can ⟨b.m0, Host.addrOf b.k⟩ [⟨b.m0, Host.addrOf b.k⟩] r (fun L ↦ ProvePassesWith namedLeg true md W Et Ep Lc PagesOf (EarlyBack C₀ b tb off M x) (LateOn md Et Ep Lc Block b tb off cd M t x) Sp C₀ b tb cell off cd S k ks ke (sharedMem tb M t)
        (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) :=
  run_passes_of_started_in (μ := .path) hLc hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hr

/-- **What the states of a run up to `st` say**, with `ProvePassesWith` and `start`'s stop a failed allocation. -/
theorem runOut_of_passes [CallShape] {Lc : LayoutEnds} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop} {l : List MachineState} {st : MachineState} (hl : Steps ⟨b.m0, Host.addrOf b.k⟩ l st)
    (hv : ProverAsm.Statement.ValidInput x) (hex : Exec.execute x.prog x.input x.adv = .ok ex) {Rp : ReplayFacts x.prog x.input ex}
    (h : ProvePassesWith namedLeg true md W Et Ep Lc PagesOf (EarlyBack C₀ b tb off M x) (LateOn md Et Ep Lc Block b tb off cd M t x) AllocAbort C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb M t)
        (callMem tb M t) x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) [⟨b.m0, Host.addrOf b.k⟩]) (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) :
    RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) := by
  have b1 := B.build
  have b2 := B.once
  have b3 := B.layout
  by_cases hn : ∃ q ∈ (⟨b.m0, Host.addrOf b.k⟩ :: l : List MachineState), RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q
  · obtain ⟨D, q, L', e, hq, hf⟩ := exists_first hn
    exact .stopped (e ▸ List.mem_append_right _ List.mem_cons_self) hq e hf h.passes.first
  replace hn : ∀ q ∈ (⟨b.m0, Host.addrOf b.k⟩ :: l : List MachineState), ¬ RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q := fun q hq h ↦ hn ⟨q, hq, h⟩
  obtain ⟨r, q, hq, h1, h | ⟨program, y, es, bl0, σ0, m0, m, c, ⟨m1, hser⟩, ⟨f, hf, hX⟩, rfl, hA, hc, hpath, hsteps, hpass⟩⟩ := h.whole_on (fun q hq h ↦ hn q hq (.alloc (.inl h))) (fun _ hq ↦ (hl.onPath.mem hq).1) hn
  · exact .refused hq h1 h.2
  have hu : (serialExec (Block := Block) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 (hser.noted_nil hv hA.made hex)
  by_cases he : StackTooLarge Block program y es
  · exact .late hf h1 rfl hA.made hser ((hX.resolve_left fun h ↦ h he).resolve_right (hn f (mem_last hf)))
  · have hs := hsteps False fun h ↦ he ((lateResult_iff hu).1 (h (by omega)))
    obtain ⟨_, -, -, _, h⟩ := id hs
    obtain ⟨_, h⟩ := passesOn_end h
    exact .built hpath h1 hA hA.made hser he hc hs hpass (h.ready hv hA.made hser)

/-- **One call of Prove from `start`'s return `r`**, with no premise on `start`. -/
theorem run_of_started {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- the state at `start`'s return
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) (h0 : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ r) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) r := by
  obtain rfl := I.cellEq
  refine (run_passes_of_started hLc (C₀ := C₀) (Sp := AllocAbort) hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hr [r] r ⟨h0, .refl _⟩ (.refl _)).mono fun st ⟨l, hl, _, h⟩ ↦ ?_
  obtain ⟨l', hl', hs⟩ := hl.steps
  exact ⟨l', hl', runOut_of_passes hl' hv hex (h _ (.cons_cons _ hs)) B⟩

/-- **`prove_run_causes_or` for each trace**: each trace from the entry comes to a state up to which `RunOut` holds of its own states, or one of them after the entry is in `E'` (`EachTrace`); or it has not come so far, and each way on from its end does. -/
theorem prove_run_causes_or_each {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    EachTrace ⟨b.m0, Host.addrOf b.k⟩ (fun L ↦ RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp L ∨ ∃ q ∈ L.tail, E' q) := by
  obtain rfl := I.cellEq
  have hc : CanIn .each ⟨b.m0, Host.addrOf b.k⟩ [] ⟨b.m0, Host.addrOf b.k⟩ (fun L ↦ ProvePassesWith namedLeg true md W Et Ep Lc PagesOf (EarlyBack C₀ b tb off M x) (LateOn md Et Ep Lc Block b tb off cd M t x) (fun st ↦ AllocAbort st ∨ E' st) C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S k ks ke (sharedMem tb M t)
        (callMem tb M t) x Rp L [⟨b.m0, Host.addrOf b.k⟩]) := by
    refine .next (entry_started I.hyp I.image hp hstart L.path I.hole I.ready.random I.live fun q hq hx ↦
      I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))) fun r hr _ _ ↦ ?_
    rcases hr with hr | hr
    · exact run_passes_of_started_in (μ := .each) hLc hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hr
    · exact .pure fun _ hL ↦ ⟨r, hL, .inl hr⟩
  refine hc.each.mono ?_
  intro l st hl h
  -- another end of `start`, or a path without one
  by_cases hE : ∃ q ∈ l, E' q
  · exact .inr hE
  obtain ⟨r, hr, h⟩ := h
  exact .inl (runOut_of_passes hl hv hex ⟨r, hr, h.imp_left fun h ↦ h.resolve_right fun h ↦ hE ⟨r, (List.cons_sublist_cons.1 hr).subset (List.mem_singleton_self r), h⟩⟩ B)

/-- **`prove_run_or` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_run_causes_or {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_causes_or_each hLc hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).steps

/-- **`prove_run_ends` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_run_causes {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_causes_or (E' := fun _ ↦ False) hLc hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hex Rp hparts).mono
    fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h.resolve_right fun ⟨_, _, h⟩ ↦ h⟩

/-- **`prove_run_causes` for each trace**: each trace from the entry comes to a state up to which `RunOut` holds of its own states (`EachTrace`), or it has not come so far, and each way on from its end does. -/
theorem prove_run_causes_each {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    EachTrace ⟨b.m0, Host.addrOf b.k⟩ (RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp) :=
  (prove_run_causes_or_each (E' := fun _ ↦ False) hLc hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hex Rp hparts).mono fun _ _ _ h ↦ h.resolve_right fun ⟨_, _, h⟩ ↦ h

/-- **`prove_run_ends`, where `start` may also stop in `E'`.** `hstart` is asked at each state that `AtStart` allows for this call. The further end: a state in `E'` is on the path. -/
theorem prove_run_or {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep E' : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ (RunOut md W Et Ep LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q ∈ l, E' q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_causes_or hasAlloc_cause hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **One call of Prove.** For a legal call, on an input for which the statement's executor halts, each run comes to a state `st` for which there is a list `l` of all states
of a run from the entry to `st` (`Steps`) with `RunOut`: a return with an error, the end of the build, or the first listed stop on the list. The premises are those of `prove_passes`. The two setups end in `Et` and `Ep` only (`hN`); `W`: any set with the stop entries and these ends. -/
theorem prove_run_ends {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop}
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut md W Et Ep LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_run_or (E' := fun _ ↦ False) hmd hW hEt hEp hN hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hex Rp hparts).mono
    fun _ ⟨l, hl, h⟩ ↦ ⟨l, hl, h.resolve_right fun ⟨_, _, h⟩ ↦ h⟩

/-- **One call of Prove.** For a legal call, on an input for which the statement's executor halts, each run comes to a state `st` for which there is a list `l` of all states
of a run from the entry to `st` (`Steps`) with `RunOut`: a return with an error, the end of the build, or the first listed stop on the list. The premises are those of `prove_passes`. -/
theorem prove_run
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .any AtStop AtStop AtStop LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_ends (md := .any) trivial (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ ↦ .wide) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **`prove_run` with the narrow end in `layout_of`**: a stop inside `prove_execution`'s call of `layout_of` is a failed allocation (`AllocCause`). No panic of `layout_of`, of
`verifier::layout::tables` or of another callee is among the listed stops of that call. -/
theorem prove_run_alloc
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .any AtStop AtStop AtStop AllocCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_causes (md := .any) hasAlloc_alloc trivial (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ ↦ .wide) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **`prove_run` with named ends of the two setups**: a stop inside `TOPOLOGY`'s setup is itself in `Et`, one inside `POOL`'s in `Ep`. An end need not be a stop entry. `hT`, `hP`: the setups' contracts
with these ends, at the library's stack. They are added to the trusted contracts of the library (`B`), not in their place. -/
theorem prove_run_setups {Et Ep : MachineState → Prop}
    -- The two setups with their ends named.
    (hT : ProverAsm.Runtime.Topo.TopologyInitIn Et b.rt b.rt.budget tb) (hP : ProverX64V3Clmul.DispKit.PoolInitIn Ep b.rt b.rt.budget tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ RunOut .any (fun st ↦ AtStop st ∨ Et st ∨ Ep st) Et Ep LayoutCause C₀ b tb off cd S k ks ke M t x Rp (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_run_ends (md := .any) (W := fun st ↦ AtStop st ∨ Et st ∨ Ep st) trivial (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) (fun _ ↦ setupsEnd_of B.df hT hP) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverAsm.Contract.Prove.SerialRun.noted_nil
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.run_of_started
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_causes_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_causes
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_causes_or_each
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_causes_each
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_alloc
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_run_setups
