module

public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
public import ProverX64V3Clmul.Execute.ExecOnce.CallChain
public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
public import ProverX64V3Clmul.Execute.SegRun.Top.JoinEvents
public import ProverX64V3Clmul.Runtime.MetAt
public import ProverX64V3Clmul.Runtime.OwnEnd
public import ProverAsm.Contract.Prove.LayoutCall
public import ProverAsm.Contract.Prove.PublishPlaced
public import ProverAsm.Contract.Prove.Handoff.LayoutOn
import ProverAsm.Contract.Prove.RunSizes
import ProverAsm.Model.Bus.Leaves.Arith
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.WholeSteps
import ProverAsm.Heavy

/-!
# One call of `cpu::prove` in one given execution: the executor's parts and the published run on one list (x86-64)

A Rust caller calls `cpu::prove` with a `Program` in memory, an input on which the statement's executor halts, and a run whose stack is in range. One modeled execution `r` of the call is given (`Trace`). **`call_each`**: there is a place of `r` up to which `CallOn` holds of its own states:

- `seed`: the first call of `execute_once`, and from it the call of `segments::run` with the model's plan and first state, the first walk and its return, or a stop in the place of one of them. `seed` names the wider list of `ClaimStop` for a claim's end in the first dispatch: there an entry of a capacity overflow or of `resume_unwind` is not excluded by the type, though `eventsFit` holds. It is no end of the call: the last clause says that `r` comes to 2658 or to a `CallHalt`;
- `published`: directive 23 of `cpu::prove`, 69 and 118 of `prove_execution`, with the run of the model, one page count at the three and the build's arguments; or a stop;
- `end_`: all passes of `segments::run` in their order, each join with the model's segment, the other steps to 2658, and there all that the next stage gets; or a stop.

`CallEach` has in addition the call of `layout_of` at each place where `r` is at `prove_execution`'s entry with the published run.

**The stops** (`CallStop`): a failed allocation, or a stop inside a setup of `TOPOLOGY` or `POOL` that `r` itself calls, at any stop entry, and only if the pool was not set up at the entry (`CallHalt.warm`). No error return is an end: `fits` excludes status 18, and the input's rate and its halting execution exclude the others.

**`start` does not run** in this call, and no contract of it is a premise.

**The page count** is the serial run's, or one more if its cells fill their last page (`PagesOf`). `published` and `end_` have their own count.

**Not said.** That an execution exists. That a named state is the first at its address: a callee's contract says where the call ends, not which addresses it runs through. In the case `other` of the three `Own` sets the call returned in `r`, and `r` is at a stop that another way through the same call reaches. Anything after 2658.

**Open**: the premises. The caller's state is `ProgramCall`, and `owned Lw`, `hLw` for the blocks that the witness's vectors own.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (CallOrStop CanIn CanEach Met Names OrOff PoolOwn Runs SetupStopOf SetupsEnd Steps TopoOwn Trace callOrStop_own namedLeg noReturn_of setupsEnd_own)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf HeadsOnOf.joins HeadsOnOf.map HeadsOnOf.pass JoinsOn PassHead)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open ProverX64V3Clmul.Shim (cpuProveLabel StartProgram)
open scoped List

@[expose] public section

/-- **An end of a call of `TOPOLOGY`'s setup that `r` makes** (`TopoOwn`), in a call of `cpu::prove` from the state `m0`, where the pool was not set up. -/
def TopoHere [Host] (r : Nat → MachineState) (rt : Runtime) (tb : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop := PoolUninit m0.dmem ∧ TopoOwn r rt tb st

/-- **An end of a call of `POOL`'s setup that `r` makes** (`PoolOwn`), in a call of `cpu::prove` from the state `m0`, where the pool was not set up. -/
def PoolHere [Host] (r : Nat → MachineState) (rt : Runtime) (tb : BitVec 64) (off : Nat) (m0 : MachineData) (st : MachineState) : Prop := PoolUninit m0.dmem ∧ PoolOwn r rt tb off st

/-- **The stops of a call of `cpu::prove` from the context `b` in the execution `r`**, with `prove_execution` at `cd`: a failed allocation, or a stop inside a setup of `TOPOLOGY` or `POOL` that `r` calls (`TopoHere`, `PoolHere`), in the executor or in the build after 118. The second and the third are there only if the pool was not set up at the entry (`CallHalt.warm`). -/
def CallHalt [Host] (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (q : MachineState) : Prop :=
  AllocAbort q ∨ SetupStopOf (TopoHere r b.rt tb b.m0) (PoolHere r b.rt tb off b.m0) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q ∨
    ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ PoolStopInOf (PoolHere r b.rt tb off b.m0) (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q

/-- **The run that `cpu::prove` publishes, on the list `L`**, from its call at `b.m0`: 23 at `p`, 69 at `d` and `z`, with one page count `P`. `z` is at 118 with the build's arguments, or a stop inside the call of `layout_of` that `r` makes from `d`. -/
def PublishedOnCall [CallShape] [Host] (Block : Type) (r : Nat → MachineState) (kp cd : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (y : WalkState GPow) (es : List Emit) (L : List MachineState) : Prop :=
  ∃ (p z : MachineState) (d : MachineData) (σO σL : RtState) (HO HL : BitVec 64 → Prop) (ebl kbl : List HeapBlock) (P : Nat),
    [⟨b.m0, Kraken.label! cpuProveLabel⟩] ++ [p] ++ [⟨d, Host.addrOf (cd + 69)⟩] ++ [z] <+ L ∧ PagesOf (serialExec (Block := Block) program y es) P ∧
      AtPublished kp b.rt (publishVocab tb off b.σ₀ b.m0 b.m0.dmem) bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl b.m0 σO HO p ∧
      AtLayoutCall b.rt (publishVocab tb off b.σ₀ b.m0 b.m0.dmem).topoed (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl b.m0 σL HL d ∧
      ((z.pc = Host.addrOf (cd + 118) ∧ ∃ σB a, EntryImage.AtBuildStart b.rt tb off (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho b.σ₀ b.m0 σL d σB HL a z.data) ∨
        LayoutOwn r b.rt (execStack b) cd d z)

/-- **The end of the build and of the trace's drop, on the list `L`**: `path`, the first call of `execute_once` at `m` and its call `c` of `segments::run`; `steps`, all steps from there to 2658 in their order; `joins`, at each join the model's segment; `passes`, no pass of the model's run is left out; `ready`, a state at 2658 with all that the next stage gets; `clean`, no state of `L` is at a stop. -/
structure BuiltOnCall [CallShape] [Host] (Block : Type) (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (y : WalkState GPow) (es : List Emit) (m : MachineData) (c : SegRun.Top.Ctx) (L : List MachineState) : Prop where
  path : [⟨b.m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] <+ L
  call : RunCall b.rt tb off S ks x program m c
  steps : HeadsOnOf namedLeg true (fun _ ↦ False) off (ReturnedWhole (OrOff (PoolHere r b.rt tb off b.m0) r) False H Block PagesOf b tb off cd S k ke (fun _ ↦ H) x Rp program y es bl b.σ₀ b.m0 m L) L c
    ([⟨b.m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩])
  joins : JoinsOn off L c
  passes : ∀ (n : Nat) (s : WalkState GPow), PassHead c.plan c.threads c.x0 n s → ∃ c' st, st ∈ L ∧ Face44 c' s st
  ready : ∃ f ∈ L, CommitReady Block b H tb off cd (fun _ ↦ H) x Rp program y es bl b.σ₀ b.m0 f
  clean : ∀ q ∈ L, ¬ CallHalt r b tb off cd q

/-- **One call of `cpu::prove` on the list `L`** of the states of the execution `r`. `y`, `es`: the program's serial run. -/
structure CallOn [CallShape] [Host] (Block : Type) (r : Nat → MachineState) (kp : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (y : WalkState GPow) (es : List Emit) (L : List MachineState) : Prop where
  seed : ∃ m bl', [⟨b.m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] <+ L ∧ OwnOnce b tb off (S + segRunFrame + frameSize) (fun _ ↦ H) x program bl b.σ₀ b.m0 bl' true m ∧
    SeedOnOf (OrOff (TopoHere r b.rt tb b.m0) r) (OrOff (PoolHere r b.rt tb off b.m0) r) b tb off S k ks ke x program b.σ₀ true m L ([⟨b.m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩])
  published : PublishedOnCall Block r kp cd b tb off x program bl y es L ∨ ∃ q ∈ L, AllocAbort q ∨ SetupStopOf (TopoHere r b.rt tb b.m0) (PoolHere r b.rt tb off b.m0) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q
  end_ : (∃ m c, BuiltOnCall Block r b tb off cd S k ks ke H x Rp program bl y es m c L) ∨ ∃ q ∈ L, CallHalt r b tb off cd q
  /-- In `seed` and `steps` an end inside a setup is one of a call that `r` makes: the other case of `OrOff` does not occur on `L`. -/
  own : ∀ q ∈ L, (OrOff (TopoHere r b.rt tb b.m0) r q → TopoHere r b.rt tb b.m0 q) ∧ (OrOff (PoolHere r b.rt tb off b.m0) r q → PoolHere r b.rt tb off b.m0 q)

/-- **One call of `cpu::prove` in the execution `r`**: the serial run of the program, its stack in range, `CallOn` up to a place of `r`, and the call of `layout_of`. -/
structure CallEach [CallShape] [Host] (Block : Type) (r : Nat → MachineState) (kp : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ks ke : Nat) (H : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) : Prop where
  run : ∃ m1 y es, SerialRun x program m1 y es ∧ y.1.unwrittenReads = #[] ∧ ¬ StackTooLarge Block program y es ∧ ∃ n, Met r (CallOn Block r kp b tb off cd S k ks ke H x Rp program bl y es) n
  layout : ∀ i, AtPublishedEntry Block b tb (tb + addrOf workerIdDtpoffLabel) off (fun _ ↦ H) x (r i) → ThroughLayout r b.rt (execStack b) cd (r i).data i

end

public section

/-- **For a valid execution within the cap, the run's stack is in range.** The statement's prover makes a witness of such an execution, and a stack that is too large has none. -/
theorem not_stackTooLarge {Block : Type} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {ex : Execution x.prog}
    (hw : (LeanVM.Prover.witness? x.prog x.input ex).isSome) (hv : ProverAsm.Statement.ValidInput x) (made : StartProgram x program) (hser : SerialRun x program m1 y es)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) : ¬ StackTooLarge Block program y es :=
  fun h ↦ by rw [h.no_witness hv made hser hex Rp hparts] at hw; exact Bool.noConfusion hw

private theorem last_mem {L D : List MachineState} {q : MachineState} (h : D ++ [q] <+ L) : q ∈ L := h.subset (List.mem_append_right _ (List.mem_singleton_self q))

private theorem names_mem {Z L : List MachineState} {q : MachineState} (h : Names Z L) (hq : q ∈ L) : q ∈ Z := by
  induction h with
  | nil => exact hq
  | cons d _ ih => exact (List.mem_cons.1 hq).elim (fun h ↦ h ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (ih h)
  | again _ ih => exact (List.mem_cons.1 hq).elim (fun h ↦ h ▸ List.mem_cons_self) ih

variable [Host] {rt : Runtime} {T kp : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl Lw : List HeapBlock} {tb : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {H : BitVec 64 → Prop} {m0 : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {r : Nat → MachineState}

/-- **With the pool set up at the entry, a stop is a failed allocation**: none is inside a setup, of `TOPOLOGY` neither. -/
theorem CallHalt.warm {b : ProverX64V3Clmul.Shim.Ctx} {q : MachineState} (hu : ¬ PoolUninit b.m0.dmem) (h : CallHalt r b tb off cd q) : AllocAbort q := by
  rcases h with h | h | ⟨_, _, -, _, _, h, -⟩
  · exact h
  · exact absurd (h.elim (fun ⟨_, _, _, _, h, _⟩ ↦ h.1) fun ⟨_, _, _, _, _, h, _⟩ ↦ h.1) hu
  · exact absurd h.1 hu

/-- The two setups end in calls that `r` makes, or off `r`. -/
theorem setups_here {So : Nat} (hr : Trace r) (B : ProveLibrary rt T Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hu : PoolUninit m0.dmem) : SetupsEnd (OrOff (TopoHere r rt tb m0) r) (OrOff (PoolHere r rt tb off m0) r) rt tb off :=
  have h := setupsEnd_own hr B.df (fun S hS ↦ by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := contracts_up B.contracts.1 hS; exact h)
    fun S hS ↦ by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := contracts_up B.contracts.1 hS; exact h
  ⟨fun a b c d σ m hm ↦ (h.topo a b c d σ m hm).mono fun _ h ↦ h.imp_right (·.imp_left (⟨hu, ·⟩)), fun a b c σ T m hm ↦ (h.pool a b c σ T m hm).mono fun _ h ↦ h.imp_right (·.imp_left (⟨hu, ·⟩))⟩

/-- **One call of `cpu::prove` in one given execution.** -/
theorem call_each [CallShape]
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code: `cpu::prove` at `kp`, `prove_execution` at `cd`, and the executor's three functions.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's. `Lw`: the blocks that the witness's vectors own.
    (I : ProgramCall rt T σ x program bl tb off H m0) (hM : StartProgram x program) (hpre : ProverX64V3Clmul.Shim.CpuProvePreGot (owned Lw) rt T σ x program bl x.rho m0)
    (hin : InputsOff (owned Lw) H (fun _ ↦ False) T σ program bl m0) (hLw : ∀ c ∈ Lw, c ∈ σ.live) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (h0 : r 0 = ⟨m0, Host.addrOf kp⟩)
    -- The statement's executor halts, with the facts on its replay. The program's serial run, whose stack is in range (`fits`).
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es) (fits : ¬ StackTooLarge Block program y es) :
    CallEach Block r kp (progCtx kp rt T σ m0) tb off cd S k ks ke H x Rp program bl := by
  have hpc : Kraken.label! cpuProveLabel = Host.addrOf kp := hkp.label (j := 0) rfl
  let b := progCtx kp rt T σ m0
  have b1 := B.build
  have b2 := B.once
  have b3 := B.layout
  have K := runCode hl hm hcd
  have A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun _ ↦ H) x σ program bl m0 := I.atProve hM kp
  refine ⟨?_, fun i h ↦ ?_⟩
  swap
  · obtain ⟨σ', program', bl', m, m1, y, es, P, C, A', -, hser, hP, hC, hat, -⟩ := h
    refine layout_at_execution K L E B (runsProg_of_serial hv A'.made hser hex Rp hparts hP (hC _ _ _)) A' hat (fun e ks h ↦ ?_) hr
    obtain rfl := Except.ok.inj (Prod.mk.inj ((hC _ _ _).symm.trans h)).1
    exact Array.toList_eq_nil_iff.2 (hser.noted_nil hv A'.made hex)
  have hs := publish_start I.pre I.shared I.apart hρ L.path
  have hn0 := hser.noted_nil hv hM hex
  have hu : (serialExec (Block := Block) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 hn0
  refine ⟨m1, y, es, hser, hn0, fits, ?_⟩
  -- the ends of the two setups in `r`
  let Et := OrOff (TopoHere r rt tb m0) r
  let Ep := OrOff (PoolHere r rt tb off m0) r
  have hN : PoolUninit m0.dmem → SetupsEnd Et Ep rt tb off := setups_here hr B
  let W (st : MachineState) : Prop := AtStop st ∨ Et st ∨ Ep st
  have calls := calls_of_call_in (μ := .each) (ws := true) (md := .alloc) (Block := Block) (b := b) (W := W) (Et := Et) (Ep := Ep) (N := PagesOf) hasAlloc_alloc (fun _ _ h ↦ h) hfit (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) hN
    hl hm hcd hpl hks hke L E B hge h1 h2 h3 hv hρ hex Rp hparts A hs I.loaded I.tables hpre hin hLw hser (D := [])
  -- the published run
  have pub : CanIn .each ⟨m0, Host.addrOf kp⟩ [] ⟨m0, Kraken.label! cpuProveLabel⟩ fun L ↦
      (∃ q ∈ L, AllocAbort q ∨ SetupStopOf Et Ep rt tb off ⟨m0, Host.addrOf kp⟩ q) ∨
      ∃ (p z : MachineState) (d : MachineData) (σO σL : RtState) (HO HL : BitVec 64 → Prop) (ebl kbl : List HeapBlock) (P : Nat),
        [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [p] ++ [⟨d, Host.addrOf (cd + 69)⟩] ++ [z] <+ L ∧ PagesOf (serialExec (Block := Block) program y es) P ∧
          AtPublished kp rt (publishVocab tb off σ m0 m0.dmem) bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m0 σO HO p ∧
          AtLayoutCall rt (publishVocab tb off σ m0 m0.dmem).topoed (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m0 σL HL d ∧
          ((z.pc = Host.addrOf (cd + 118) ∧ ∃ σB a, EntryImage.AtBuildStart rt tb off (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ m0 σL d σB HL a z.data) ∨
            OrOff (LayoutOwn r rt (execStack b) cd d) r z) := by
    obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
    obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
    have hlib := contracts_up B.contracts.1 (show rt.budget ≤ T - 1024 by omega)
    have hS : execStack b = T - 3968 := rfl
    have D := LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
    have hown : ∀ d g, CallOrStop AllocAbort (Kraken.label! layoutOfLabel) (LayoutEntry rt (execStack b) cd d g) (LayoutBack rt (execStack b) d g) := fun _ g m hm ↦ (layoutOf_placed_alloc D) g _ _ _ m hm.1
    have once : ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep rt tb off ⟨m0, Host.addrOf kp⟩ st) ∨ ¬ Runs Host.exe ⟨m0, Host.addrOf kp⟩ st) (publishVocab tb off σ m0 m0.dmem)
        (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) x (fun q ↦ callMine T m0 q ∨ HeldMem σ H q) σ m0 :=
      fun σ' H' program' bl' seg m' hm' ↦ (once_limit_exact (Block := Block) (W := W) (Et := Et) (Ep := Ep) (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) hpl hks hkm c1 c2 c3 hs I.loaded hM hv hser B.contracts B.df
        (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨m0, Host.addrOf kp⟩ hN σ' H' program' bl' seg m' hm').mono fun _ h ↦ h.imp_right (·.imp_left fun h ↦ by
          rcases h with h | h | h
          · exact .inl h
          · exact .inr h
          · exact Bool.noConfusion (h.1.symm.trans hfit))
    obtain ⟨_, hkx⟩ := K.executeWith
    obtain ⟨hml, hrl⟩ := run_sizes hv hM hser (Array.replicate program.decoded.prog.length 0) (Array.replicate (ProverAsm.Model.Segments.toExecution y).mem.len 0)
    obtain ⟨p1, p2, p3⟩ := prog_size hv hM
    have hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2 := by rw [p2, Nat.log2_two_pow]
    have hlog : program.decoded.prog.length.log2 ≤ 31 := by
      have h0 : program.decoded.prog.length ≠ 0 := by rw [p2]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
      exact Nat.le_of_lt_succ ((Nat.log2_lt h0).2 (by omega))
    have hpow : (serialExec (Block := Block) program y es).mem.len = 2 ^ (serialExec (Block := Block) program y es).mem.len.log2 := by
      show y.1.used.nextPowerOfTwo = 2 ^ y.1.used.nextPowerOfTwo.log2
      obtain ⟨k, hk⟩ := ProverAsm.Model.Bus.Leaves.nextPowerOfTwo_pow y.1.used
      rw [hk, Nat.log2_two_pow]
    refine .next (publish_placed_to (b := b) (Hm := fun _ ↦ H) (N := PagesOf) (Ly := fun d ↦ OrOff (LayoutOwn r rt (execStack b) cd d) r) (fun h ↦ h.1) hkp hkx hcd L.path A hs once hlog hml (hrl _ rfl) hpow hlen B.df hlib.1
      (by show S + segRunFrame + frameSize + 672 ≤ T - 1024; omega) (by show 3968 ≤ T; omega) fun d ↦ callOrStop_own (t := r) (hown d) fun _ _ h1 h2 ↦ noReturn_of hr (hown d) h1 h2) fun p h hr1 hr2 ↦ ?_
    rcases h with h | ⟨P, hP, ebl, kbl, σO, HO, h23, h⟩
    · exact .pure fun _ hL ↦ .inl ⟨p, last_mem hL, h.resolve_right fun h ↦ h (hr1.trans hr2)⟩
    refine .next (h hu) fun q h _ _ ↦ ?_
    obtain ⟨hpc, σL, HL, h69, h⟩ := h
    obtain ⟨d, pc⟩ := q
    obtain rfl : pc = _ := hpc
    refine .next h fun z hz _ _ ↦ .pure fun _ hL ↦ .inr ⟨p, z, d, σO, σL, HO, HL, ebl, kbl, P, hL, hP, h23, h69, ?_⟩
    rcases hz with hz | ⟨-, _, _, -, -, -, -, -, -, -, -, hz, -⟩ | hz
    · exact .inl hz
    · -- the range error: the stack of these sizes is the run's
      refine absurd ?_ fits
      have hrows : proveLayoutOfLoc.rows d = Vector.ofFn fun i : Fin 6 ↦ (ProverX64V3Clmul.Shim.ProveExec.rowCounts (serialExec (Block := Block) program y es).trace).getD i.val 0 :=
        Vector.ext fun i hi ↦ (h69.rows ⟨i, hi⟩).trans (by rw [Vector.getElem_ofFn]; rfl)
      unfold LayoutOfLoc.layoutRs at hz
      rw [h69.progLen, h69.memLen, hrows] at hz
      exact hz
    · exact .inr hz
  -- both on the states of `r`
  have both := calls.and pub
  obtain ⟨n, h1, L', h2, h⟩ : ∃ n, Met r _ n := CanEach.met (t := r) (i := 0) (by rw [h0]; exact fun T M st g1 g2 g3 ↦ both T M st g1 g2 ((List.sublist_append_right _ _).trans (hpc ▸ g3))) hr
  obtain ⟨l, rfl, hl'⟩ : ∃ l, L' = r 0 :: l ∧ Steps (r 0) l (r n) := h2.steps h1
  rw [h0] at hl'
  obtain ⟨j1, j2⟩ := h
  have ha : ∀ q ∈ r 0 :: l, Runs Host.exe ⟨m0, Host.addrOf kp⟩ q := fun q hq ↦ (hl'.onPath.mem (h0 ▸ hq)).1
  have on : ∀ {E : MachineState → Prop} {q : MachineState}, q ∈ r 0 :: l → OrOff E r q → E q := fun {E q} hq h ↦ by
    rcases List.mem_cons.1 (names_mem h2 hq) with rfl | hq
    · exact h.on
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
      exact h.on
  have setup : ∀ {q : MachineState}, q ∈ r 0 :: l → SetupStopOf Et Ep rt tb off ⟨m0, Host.addrOf kp⟩ q → SetupStopOf (TopoHere r rt tb m0) (PoolHere r rt tb off m0) rt tb off ⟨m0, Host.addrOf kp⟩ q := fun hq h ↦
    h.imp (fun ⟨S, h1, h2, σ, h⟩ ↦ ⟨S, h1, h2, σ, on hq h.1, h.2⟩) fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, on hq h.1, h.2⟩
  have wide : ∀ {q : MachineState}, SetupStopOf (TopoHere r rt tb m0) (PoolHere r rt tb off m0) rt tb off ⟨m0, Host.addrOf kp⟩ q → SetupStopOf Et Ep rt tb off ⟨m0, Host.addrOf kp⟩ q := fun h ↦
    h.imp (fun ⟨S, h1, h2, σ, h⟩ ↦ ⟨S, h1, h2, σ, .inl h.1, h.2⟩) fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, .inl h.1, h.2⟩
  refine ⟨n, h1, _, h2, ⟨?_, ?_, ?_, fun q hq ↦ ⟨on hq, on hq⟩⟩⟩
  · obtain ⟨m, bl', hm, hO, hS, -⟩ := j1
    exact ⟨m, bl', hm, hO, hS⟩
  · rcases j2 with ⟨q, hq, h⟩ | ⟨p, z, d, σO, σL, HO, HL, ebl, kbl, P, hp, hP, h23, h69, hz⟩
    · exact .inr ⟨q, hq, h.imp_right (setup hq)⟩
    · exact .inl ⟨p, z, d, σO, σL, HO, HL, ebl, kbl, P, hp, hP, h23, h69, hz.imp_right (on (last_mem hp))⟩
  · by_cases hn : ∃ q ∈ r 0 :: l, RunStop .alloc Et Ep AllocCause (Runs Host.exe ⟨m0, Host.addrOf kp⟩) b tb off cd q
    · obtain ⟨q, hq, h⟩ := hn
      refine .inr ⟨q, hq, h.allocOnly.imp id (Or.imp (setup hq) fun ⟨m, Si, hm, σ, T, h⟩ ↦ ⟨m, Si, hm, σ, T, on hq h.1, h.2⟩)⟩
    replace hn : ∀ q ∈ r 0 :: l, ¬ RunStop .alloc Et Ep AllocCause (Runs Host.exe ⟨m0, Host.addrOf kp⟩) b tb off cd q := fun q hq h ↦ hn ⟨q, hq, h⟩
    obtain ⟨m, _, -, -, -, -, q, hq, h⟩ := j1
    obtain ⟨c, hc, rfl, h⟩ := h.resolve_left fun h ↦ hn q (last_mem hq) (.way h)
    have hw := HeadsOnOf.map (End' := ReturnedWhole Ep False H Block PagesOf b tb off cd S k ke (fun _ ↦ H) x Rp program y es bl σ m0 m (r 0 :: l)) (Stop' := fun _ ↦ False) (fun q hq h ↦ hn q hq (.way h))
      (fun _ h ↦ ReturnedOnOf.whole_on h ha hn A I.loaded (fun _ hc ↦ ⟨hc, id, fun _ _ _ _ ↦ rfl⟩) fun h ↦ fits ((lateResult_iff hu).1 (h (by show 3968 ≤ T; omega)))) h
    obtain ⟨_, -, -, _, h'⟩ := id hw
    obtain ⟨_, h'⟩ := passesOn_end h'
    refine .inl ⟨m, c, hq, hc, hw, HeadsOnOf.joins hw, fun _ _ hp ↦ HeadsOnOf.pass hw hp, h'.ready hv hM hser, fun q hq h ↦ hn q hq ?_⟩
    rcases h with h | h | ⟨m, Si, hm, σ, T, h⟩
    · exact .alloc (.inl h)
    · exact .setup (wide h)
    · exact .pool hm ⟨σ, T, .inl h.1, h.2⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.not_stackTooLarge
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallHalt.warm
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_each
