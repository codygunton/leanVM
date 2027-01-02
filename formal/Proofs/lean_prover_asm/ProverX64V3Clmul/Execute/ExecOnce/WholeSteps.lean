module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePasses
public import ProverX64V3Clmul.Execute.ExecOnce.WholePath
public import ProverAsm.Contract.Prove.Handoff.BuildInPool
public import ProverX64V3Clmul.Execute.SegRun.Top.PassesHeads
public import ProverX64V3Clmul.Execute.ExecOnce.AtCommit
public import ProverAsm.Contract.Prove.Handoff.LateError
import ProverAsm.Heavy

/-!
# A path of Prove with no stop has all its steps (x86-64)

In `ProveSteps` and `ProvePasses` a stop ends a chain in the place of the next state, and the path may still go on. Here: if no state of the path is at one of the stops of `RunStop`, no chain ends early.
Each of them is at a stop entry or at a named end of `POOL`'s setup (`RunStop.stopFrom`), so this holds for a path with no such state (`NoStop`): `ProveSteps.whole`, `ProvePasses.whole`.

- `RunStop`: the stops of a call of Prove by their kinds: a failed allocation, a setup's stop, the entry of an allocation failure, of a capacity overflow or of `resume_unwind`, a stop inside `layout_of`;
- `BuildWhole`: 1856, 2009, the call and the return of each of the six fills, 2656 with a ready pool, 2658 with `AtCommit` (`EndWhole`), in one chain; `ExecutionInWhole`: 69, 118 and `BuildWhole`, or an end with
  an error; `EntryWhole`: `prove_execution`'s entry and `ExecutionInWhole`;
- `ReturnedWhole`: the return of the first call of `execute_once`; after `None` the second call, its walk, the walk's return and its return; then `EntryWhole`;
- **`ProveStepsOf.whole`**: with the first dispatch, its join and `finish`'s entry; **`ProvePassesWith.whole`**: with every pass of `segments::run`; `HeadsOnOf.pass` says that none is left out.

What is left are the ends with an error: Prove's return for a bad input (`ReturnK`), and `FrontErr` in `prove_execution`. The second is there only if the model gives an input error for the run
(`LateResult`): the premise `hEr` says what follows from that, so for a run with none `Er` is `False`.

**Not said**: that the run has no stop. The other clauses of `ProveSteps` and `ProvePasses` (`SeedOn`, `ReturnOn`, `BuildOn`) are not repeated.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall WarmDone ColdDone FillsTo)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch JoinedCut GoesOn FinishOr HeadsOn HeadsOnOf HeadsOnOf.map HeadsOnOf.pass PassHead)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open ProverX64V3Clmul.DispKit (Runs SetupStopOf namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok)
open ProverX64V3Clmul.Shim.ProveExec (At69)
open ProverX64V3Clmul.Shim (cpuProveLabel atStop_of_atAllocFailure)
open ProverX64V3Clmul.Shim.ExecuteWith (OnceLeft)
open scoped List

@[expose] public section

/-- **The stops of a call of Prove from `b`**, with `prove_execution` at `cd`, by their kinds. Each is a state where the run may stop; which of them are possible depends on the memory that the
allocator has and on the setups. `At`: the states that the run has come to. -/
inductive RunStop [Host] (md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode) (Et Ep : MachineState → Prop) (Lc : LayoutEnds) (At : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (st : MachineState) : Prop
  /-- A failed allocation. This case is no capacity overflow: that is in `segment`. -/
  | alloc (h : AllocAbort st ∨ AllocationStop st ∨ FailStop st)
  /-- An end inside the setup of `TOPOLOGY` (in `Et`) or of `POOL` (in `Ep`), in a call of `execute_once`. -/
  | setup (h : SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)
  /-- An end in `Ep` inside the setup of `POOL`, in the build from its start `m` (118), which the run came to. -/
  | pool {m : MachineData} {Si : Nat} (at_ : At ⟨m, Host.addrOf (cd + 118)⟩) (h : ProverAsm.Contract.Prove.EntryImage.PoolStopInOf Ep (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ st)
  /-- The entry of a failed allocation or of a capacity overflow, or of `resume_unwind` (`JoinStop`). These are the stops that a dispatch of `segments::run` can have, but nothing here ties the state to a call
  of `segments::run`: any state of the run at such an entry is one.
  `md`: how much is said of it (`SegMode`). -/
  | segment (h : md.Stops JoinStop st)
  /-- A stop inside `prove_execution`'s call of `layout_of`, from directive 69 at `d`, which the run came to. -/
  | layout {d : MachineData} (at_ : At ⟨d, Host.addrOf (cd + 69)⟩) (h : LayoutStopOf Lc b.rt (execStack b) cd d st)

/-- **The end `e` of the build (2656) and the end `f` of the trace's drop (2658)**, after the states `C`, for the cut `w` at 1856: what the process keeps at `e`, with a ready pool, and at `f`, with all that
the next stage gets (`AtCommit`). -/
def EndWhole [Host] (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat))
    (a : BuildArgs) (m : MachineData) (w : MachineState) (L C : List MachineState) : Prop :=
  ∃ e f, C ++ [e] ++ [f] <+ L ∧ e.pc = Host.addrOf (k + 2656) ∧ RetainedCut b.rt S k σ M tb tlsOff x pi hold a m w.data e ∧ PoolUpAt2656 tb tlsOff e.data ∧
    DropDone b.rt S k σ M tb tlsOff x pi hold a m w.data e f ∧ ∃ σd T pool wp sc v, AtCommit b H S k tb tlsOff x pi hold a m w.data σd T pool wp sc v f

/-- **The build from its start `m` at 118, the last of `D`, with no early end**: the window `w` (1856), the lanes' join `j` (2009), the call and the return of each of the six fills, and `EndWhole`. -/
def BuildWhole [Host] (Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (S Si k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  ∃ w j, D ++ [w] ++ [j] <+ L ∧ w.pc = Host.addrOf (k + 1856) ∧ (∃ σw, WindowAt b.rt S σ σw tb tlsOff a m w.data) ∧ j.pc = Host.addrOf (k + 2009) ∧
    ProverAsm.Statement.Commit.KsAt j.data.dmem (stateBase w.data) (keccakInputsOf a.blocks (shape a).n).toList ∧
    let rt' := holeRt b.rt m.dmem
    (FillsTo L (WarmCall FailStop rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a) (WarmDone rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a)
        (fun _ ↦ False) (EndWhole b H S k σ M tb tlsOff x pi hold a m w L) 6 0 (D ++ [w] ++ [j]) ∨
      PoolUninit m.dmem ∧ ∃ n, 2 ≤ n ∧ TopologyAt n m.dmem ∧
        let Stp := ColdEndStopOf Ep rt' Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩
        FillsTo L
          (fun t s ↦ ColdCall Stp rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s ∨ WarmCall Stp rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s)
          (fun t s r ↦ ColdDone rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s r ∨ WarmDone rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s r)
          (fun _ ↦ False) (EndWhole b H S k σ M tb tlsOff x pi hold a m w L) 6 0 (D ++ [w] ++ [j]))

/-- **From `prove_execution`'s entry `mx`, the last of `D`, with no early end**: 69, 118 with the build's arguments `a`, and `BuildWhole`. Or `prove_execution`'s end with an error (`Err`), at the
place of 69 or of 118. -/
def ExecutionInWhole [Host] (Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (S Si k : Nat) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (bl : List HeapBlock)
    (mx : MachineData) (Err : MachineState → Prop) (L D : List MachineState) : Prop :=
  (∃ s, D ++ [s] <+ L ∧ (Err s ∨ s.pc = Host.addrOf (k + 69) ∧ ∃ s', D ++ [s] ++ [s'] <+ L ∧ Err s')) ∨
  ∃ (d m1 : MachineData) (σ : RtState) (M : BitVec 64 → Prop) (a : BuildArgs), D ++ [⟨d, Host.addrOf (k + 69)⟩] ++ [⟨m1, Host.addrOf (k + 118)⟩] <+ L ∧ At69 mx d ∧
    ProverAsm.Contract.Prove.Handoff.Entry b.rt S σ tb off x (reg mx .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1 ∧
    BuildWhole Ep b H S Si k σ M tb off x (reg mx .r8) (bl ++ gPowBlocks m1.dmem) a m1 L (D ++ [⟨d, Host.addrOf (k + 69)⟩] ++ [⟨m1, Host.addrOf (k + 118)⟩])

/-- **`prove_execution`'s entry `q` with the published run**, after the states `D`, and `ExecutionInWhole` from it. An end with an error is there only if `Er`. -/
def EntryWhole [CallShape] [Host] (Ep : MachineState → Prop) (Er : Prop) (H : BitVec 64 → Prop) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 : MachineData) (L D : List MachineState) : Prop :=
  ∃ q, D ++ [q] <+ L ∧ q.pc = Host.addrOf cd ∧ ∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), N (serialExec (Block := Block) program y es) P ∧
    (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧
    AtExecutionWith (OwnBlocks σ0 (Hm m0.dmem)) C (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho q ∧
    ∃ σ1 ebl kbl T pool wp sc, ExecutionInWhole Ep b H (execStack b + 8) (b.rt.budget + 8) cd tb off x ex.memory Rp.steps bl0 q.data (fun s ↦ Er ∧ FrontErr (warmHold σ1 tb T pool wp sc q.data.dmem) C b.rt
      (execStack b) cd σ1 x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho q.data s) L (D ++ [q])

/-- **From a state in the first call of `execute_once` at `m`, the last of `D`, with no early end**: its return `r` with its postcondition. If the result is not `None`: `EntryWhole`. If it is `None`:
the second call at `m2` with its precondition for the runtime and the shared memory that the first call left (`OnceLeft`), its call `w` of `walk::<Mem>`, the walk's return `e`, the second call's return `r2`, each with what `SecondOn` says of it, and `EntryWhole`. -/
def ReturnedWhole [CallShape] [Host] (Ep : MachineState → Prop) (Er : Prop) (H : BitVec 64 → Prop) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S k ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState)
    (m0 m : MachineData) (L D : List MachineState) : Prop :=
  let Post := ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) b.rt (S + segRunFrame + frameSize)
  ∃ r, D ++ [r] <+ L ∧ r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧ Post σ0 (Hm m0.dmem) program true m r.data ∧
    ((fieldOf r.data.dmem (reg m .rdi) 0 ≠ 2 ^ 64 - 1 ∧ EntryWhole Ep Er H Block N b tb off cd Hm x Rp program y es bl0 σ0 m0 L (D ++ [r])) ∨
      fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1 ∧ ∃ (m2 : MachineData) (σ1 : RtState) (H1 : BitVec 64 → Prop) (w e r2 : MachineState),
        D ++ [r] ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w] ++ [e] ++ [r2] <+ L ∧
        OnceLeft (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r.data σ1 H1 ∧
        ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 callRepr b.rt (S + segRunFrame + frameSize) σ1 H1 x program bl0 false m2 ∧
        w.pc = Host.addrOf ke ∧ retOf w.data = Host.addrOf (k + 1250) ∧
        (∃ (K : WalkMem.MemWalkKit) (σ : RtState) (bl : List Region) (t : Option Hints.GPowHdr), K.Held = rowsHeld.Held ∧
          WalkCall K b.rt (S + 2448) σ (onePlan program) x.prog (firstState x program) [] .never bl t w ∧ e.pc = retOf w.data ∧ rspOf e.data = rspOf w.data + 8#64 ∧
          WalkMem.WalkMemPost K b.rt (S + 2448) σ (onePlan program) x.prog (firstState x program) [] .never bl w.data e.data) ∧
        r2.pc = retOf m2 ∧ rspOf r2.data = rspOf m2 + 8#64 ∧ Post σ1 H1 program false m2 r2.data ∧
        EntryWhole Ep Er H Block N b tb off cd Hm x Rp program y es bl0 σ0 m0 L (D ++ [r] ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w] ++ [e] ++ [r2]))

end

public section

section
variable {L D : List MachineState}

private theorem mem_last {α : Type} {L D : List α} {a : α} (h : D ++ [a] <+ L) : a ∈ L := h.subset (List.mem_append_right _ (List.mem_singleton_self a))

/-- With no stop on the path, the fills' chain does not end early. -/
theorem fillsTo_noStop {Call : Nat → MachineState → Prop} {Done : Nat → MachineState → MachineState → Prop} {Stp : MachineState → Prop} {P P' : List MachineState → Prop} (hS : ∀ q ∈ L, ¬ Stp q)
    (hP : ∀ C, P C → P' C) : ∀ {n t : Nat} {C : List MachineState}, FillsTo L Call Done Stp P n t C → FillsTo L Call Done (fun _ ↦ False) P' n t C
  | 0, _, _, h => hP _ h
  | _ + 1, _, _, ⟨c, h1, h2⟩ => ⟨c, h1, .inr (by
      obtain ⟨h3, r, h4, h5⟩ := h2.resolve_left (hS c (mem_last h1))
      obtain ⟨h6, h7⟩ := h5.resolve_left (hS r (mem_last h4))
      exact ⟨h3, r, h4, .inr ⟨h6, fillsTo_noStop hS hP h7⟩⟩)⟩

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off cd S k ks ke : Nat} {H : BitVec 64 → Prop} {W Et Ep At : MachineState → Prop} {Lc : LayoutEnds} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode}

/-- Where the setups' ends are those of the trusted contracts, each of these stops is one of the ends of `StopFrom`. -/
theorem RunStop.stopFrom {st : MachineState} (h : RunStop .any (TopologyInitEnd AtStop) (PoolStops b tb off) LayoutCause At b tb off cd st) : StopFrom b tb off st := by
  cases h with
  | alloc h => exact .inl <| .stop <| h.elim (fun h ↦ atStop_of_atAllocFailure h.1) (Or.elim · allocationStop_atStop FailStop.atStop)
  | setup h => exact SetupStopOf.ends h
  | pool _ h => exact coldEndStop_stopFrom (.inr h)
  | segment h => exact .inl (.stop (joinStop_ok.1 st h))
  | layout _ h => exact .inl (.stop (layoutStopIn_atStop h))

/-- What is said of a stop in `segments::run` is left out. -/
theorem RunStop.wide {st : MachineState} (h : RunStop md Et Ep Lc At b tb off cd st) : RunStop .any Et Ep Lc At b tb off cd st := by
  cases h with
  | alloc h => exact .alloc h
  | setup h => exact .setup h
  | pool hm h => exact .pool hm h
  | segment h => exact .segment (h.sub fun _ h ↦ .inl h.1)
  | layout hd h => exact .layout hd h

theorem RunStop.way {st : MachineState} (h : WayStopOf md Et Ep b tb off st) : RunStop md Et Ep Lc At b tb off cd st := h.elim .segment .setup

theorem RunStop.build {st : MachineState} {m : MachineData} (hm : At ⟨m, Host.addrOf (cd + 118)⟩) (h : BuildStopOf Ep b.rt cd tb off m st) : RunStop md Et Ep Lc At b tb off cd st :=
  h.elim (fun h ↦ .alloc (.inr (.inl h))) fun ⟨_, _, _, _, h⟩ ↦ .pool hm h

theorem RunStop.cold {st : MachineState} {m : MachineData} {Si : Nat} (hm : At ⟨m, Host.addrOf (cd + 118)⟩) (h : ColdEndStopOf Ep (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ st) : RunStop md Et Ep Lc At b tb off cd st :=
  h.elim (fun h ↦ .alloc (.inr (.inr h))) (.pool hm)

omit [Host] in
/-- `execStack b` is the stack that `cpu::prove` leaves for `prove_execution`. -/
theorem execStack_eq (hS : 3968 ≤ b.S) : b.S - 1024 = execStack b + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8 := by
  have : ProverX64V3Clmul.Shim.ProveExec.hF.P = 2936 := rfl
  show b.S - 1024 = b.S - 3968 + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8
  omega

/-- **The build's chain with no early end.** `hC`: what the process keeps at the end of the trace's drop. -/
theorem buildInCuts_whole {Si : Nat} {σ : RtState} {M : BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs}
    {m : MachineData} (h : BuildInCutsOf namedLeg Ep b.rt S Si cd σ M tb off x pi hold a m L D) (hm : At ⟨m, Host.addrOf (cd + 118)⟩) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc At b tb off cd q)
    (hC : ∀ {cut : MachineData} {e f : MachineState}, DropDone b.rt S cd σ M tb off x pi hold a m cut e f → ∃ σd T pool wp sc v, AtCommit b H S cd tb off x pi hold a m cut σd T pool wp sc v f) :
    BuildWhole Ep b H S Si cd σ M tb off x pi hold a m L D := by
  have fin : ∀ {w : MachineState} {C : List MachineState}, EndOn (BuildStopOf Ep b.rt cd tb off m) cd (KeptOn b.rt S cd σ M tb off x pi hold a m) w L C → EndWhole b H S cd σ M tb off x pi hold a m w L C := by
    rintro w C ⟨e, he, h⟩
    obtain ⟨e1, e2, f, hf, h⟩ := h.resolve_left fun h ↦ hn e (mem_last he) (.build hm h)
    have hd := h.resolve_left fun h ↦ hn f (mem_last hf) (.alloc (.inr (.inl h)))
    exact ⟨e, f, hf, e1, e2, e2.pool, hd, hC hd⟩
  rcases h with h | ⟨hu, n, h2, hT, h⟩ <;>
  · obtain ⟨w, hw, h⟩ := h
    obtain ⟨⟨w1, w2⟩, j, hj, h⟩ := h.resolve_left fun h ↦ hn w (mem_last hw) (.build hm h)
    obtain ⟨⟨j1, j2⟩, h⟩ := h.resolve_left fun h ↦ hn j (mem_last hj) (.build hm h)
    refine ⟨w, j, hj, w1, w2, j1, j2, ?_⟩
    first
    | exact .inl (fillsTo_noStop (fun q hq h ↦ hn q hq (.alloc (.inr (.inr h)))) (fun _ ↦ fin) h)
    | exact .inr ⟨hu, n, h2, hT, fillsTo_noStop (fun q hq h ↦ hn q hq (.cold hm h)) (fun _ ↦ fin) h⟩

/-- **`prove_execution` with no early end.** `hl`, `hI`, `hE`: what `cpu::prove`'s entry `m0` has. -/
theorem executionIn_whole {Block : Type} {H' : BitVec 64 → Prop} {cold : Option Nat} {C : Callees (EntryTypes RunTrace Block)} {Z R : BitVec 64 → Prop} {σ0 σ : RtState} {m0 mx : MachineData}
    {Si T unit cap n : Nat} {buf pool wp : BitVec 64} {sc : Scratches} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)}
    {kss : ProverAsm.Model.Orch.Blocks} {bl ebl kbl : List HeapBlock} {ρ κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (h : ExecutionInOf namedLeg Ep Lc (OwnBlocks σ0 H') cold C Z σ0 m0 b.rt (execStack b) Si cd σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc off x program e kss bl ebl kbl ρ img steps mx L D)
    (ha : ∀ q ∈ L, At q) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc At b tb off cd q) (hl : ExecLoaded Z σ0 m0 tb off) (hI : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hE : EntryBlocks b H H' σ0 m0) :
    ExecutionInWhole Ep b H (execStack b + 8) Si cd tb off x img steps bl mx (FrontErr (warmHold σ tb T pool wp sc mx.dmem) C b.rt (execStack b) cd σ x program e kss ebl kbl ρ mx) L D := by
  obtain ⟨s, hs, h | ⟨d, rfl, h69, s', hs', h⟩⟩ := h
  · exact .inl ⟨s, hs, .inl h⟩
  rcases h with h | h | ⟨m1, σ1, a, rfl, -, hEn, hrest, -, M, t, hr, hb, hc, -, hB⟩
  · exact .inl ⟨_, hs, .inr ⟨rfl, s', hs', h⟩⟩
  · exact absurd (.layout (ha _ (mem_last hs)) h) (hn s' (mem_last hs'))
  · exact .inr ⟨d, m1, σ1, M, a, hs', h69, hEn, buildInCuts_whole hB (ha _ (mem_last hs')) hn fun hd ↦ hd.atCommit hl hI hE hr hb hc hrest.image⟩

section
variable {Block : Type} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {program : ProverAsm.Model.Shim.Program}
  {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 m : MachineData} {Er : Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop}

/-- **`prove_execution`'s entry with no early end.** `hEr`: what follows from an input error of the model for this run, where the call's stack has room for
`prove_execution`. -/
theorem EntryOnOf.whole_on [CallShape] (h : EntryOnOf namedLeg Ep Lc Block N b tb off cd Hm x Rp program y es bl0 σ0 m0 L D) (ha : ∀ q ∈ L, At q) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc At b tb off cd q)
    (A : AtProve b tb cell off Hm x σ0 program bl0 m0) (hl : ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off) (hE : EntryBlocks b H (Hm m0.dmem) σ0 m0)
    (hEr : (3968 ≤ b.S → LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩) → Er) :
    EntryWhole Ep Er H Block N b tb off cd Hm x Rp program y es bl0 σ0 m0 L D := by
  obtain ⟨q, hq, mx, P, C, rfl, hP, hC, e1, -, σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩ := h
  obtain ⟨_, _, _, e', ks', _, _, hran, he, -⟩ := id e1
  obtain ⟨he', rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
  obtain rfl := Except.ok.inj he'
  have late : ∀ s, FrontErr (warmHold σ1 tb T pool wp sc mx.dmem) C b.rt (execStack b) cd σ1 x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho mx s → Er :=
    fun s hs ↦ hEr fun hS ↦ frontErr_result hs (by have hp := he.1; rwa [execStack_eq hS] at hp)
  refine ⟨_, hq, rfl, C, P, hP, hC, e1, σ1, ebl, kbl, T, pool, wp, sc, ?_⟩
  refine (executionIn_whole h ha hn hl A.shared.image hE).imp_left fun ⟨s, hs, h⟩ ↦ ⟨s, hs, ?_⟩
  exact h.imp (fun h ↦ ⟨late _ h, h⟩) fun ⟨h1, s', hs', h⟩ ↦ ⟨h1, s', hs', late _ h, h⟩

/-- **`whole_on` for the C entry's program** (`shimRepr`). -/
theorem EntryOnOf.whole (h : EntryOnOf namedLeg Ep Lc Block N b tb off cd Hm x Rp program y es bl0 σ0 m0 L D) (ha : ∀ q ∈ L, At q) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc At b tb off cd q)
    (A : AtProve b tb cell off Hm x σ0 program bl0 m0) (hl : ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off) (hE : EntryBlocks b H (Hm m0.dmem) σ0 m0)
    (hEr : (3968 ≤ b.S → LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩) → Er) :
    EntryWhole Ep Er H Block N b tb off cd Hm x Rp program y es bl0 σ0 m0 L D :=
  EntryOnOf.whole_on h ha hn A hl hE hEr

/-- **From a state in the first call of `execute_once` with no early end.** -/
theorem ReturnedOnOf.whole_on [CallShape] (h : ReturnedOnOf namedLeg md Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D) (ha : ∀ q ∈ L, At q) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc At b tb off cd q)
    (A : AtProve b tb cell off Hm x σ0 program bl0 m0) (hl : ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off) (hE : EntryBlocks b H (Hm m0.dmem) σ0 m0)
    (hEr : (3968 ≤ b.S → LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩) → Er) :
    ReturnedWhole Ep Er H Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨⟨r1, r2, r3⟩, h⟩ := h.resolve_left fun h ↦ hn r (mem_last hr) (.way h)
  refine ⟨r, hr, r1, r2, r3, h.imp (fun h ↦ ⟨h.1, h.2.whole_on ha hn A hl hE hEr⟩) fun ⟨h0, h⟩ ↦ ⟨h0, ?_⟩⟩
  obtain ⟨m2, σ1, H1, -, g0, g1, w, hw, h⟩ := h
  obtain ⟨⟨w1, w2⟩, K, σ, bl, t, w3, w4, e, he, h⟩ := h.resolve_left fun h ↦ hn w (mem_last hw) (.way h)
  obtain ⟨⟨e1, e2, e3⟩, r', hr', ⟨g2, g3, g4⟩, h⟩ := h.resolve_left fun h ↦ hn e (mem_last he) (.alloc (.inl h))
  exact ⟨m2, σ1, H1, w, e, r', hr', g0, g1, w1, w2, ⟨K, σ, bl, t, w3, w4, e1, e2, e3⟩, g2, g3, g4, h.whole_on ha hn A hl hE hEr⟩

/-- **`whole_on` for the C entry's program** (`shimRepr`). -/
theorem ReturnedOnOf.whole (h : ReturnedOnOf namedLeg md Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D) (ha : ∀ q ∈ L, At q) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc At b tb off cd q)
    (A : AtProve b tb cell off Hm x σ0 program bl0 m0) (hl : ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off) (hE : EntryBlocks b H (Hm m0.dmem) σ0 m0)
    (hEr : (3968 ≤ b.S → LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩) → Er) :
    ReturnedWhole Ep Er H Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D :=
  ReturnedOnOf.whole_on h ha hn A hl hE hEr

end

/-- `AllocationStop` gives `AllocAbort`: at `handle_error`, RDI is not `0` in both. -/
theorem allocAbort_of_allocation {st : MachineState} (h : AllocationStop st) : AllocAbort st := by
  obtain ⟨⟨l, hl, hpc⟩, hr, h0⟩ := h
  simp only [ProverAsm.Statement.allocFailureEntries, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact .of_alloc hpc hr
  · exact ⟨⟨_, by simp [ProverAsm.Statement.allocFailureEntries], hpc⟩, .inl ⟨_, by simp [ProverAsm.Runtime.abortEntries], hpc⟩, hr⟩
  · exact ⟨⟨_, by simp [ProverAsm.Statement.allocFailureEntries], hpc⟩, .inl ⟨_, by simp [ProverAsm.Runtime.abortEntries], hpc⟩, hr⟩
  · exact .of_raw hpc (h0 hpc) hr

/-- **Outside the two setups, `RunStop` lists only entries of a failed allocation**: with `SegMode.alloc` and `AllocCause`, a state that `RunStop` lists is at the entry of a failed allocation
(`AllocAbort`), or in `Et` or `Ep` inside a call of a setup. `AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's entry is not proved and not a premise here. -/
theorem RunStop.allocOnly {Et Ep At : MachineState → Prop} {tb : BitVec 64} {off cd : Nat} {st : MachineState}
    (h : RunStop .alloc Et Ep ProverAsm.Contract.Prove.EntryImage.AllocCause At b tb off cd st) :
    AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ ∃ (m : MachineData) (Si : Nat), At ⟨m, Host.addrOf (cd + 118)⟩ ∧
      ProverAsm.Contract.Prove.EntryImage.PoolStopInOf Ep (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ st := by
  cases h with
  | alloc h => exact .inl (h.elim id fun h ↦ h.elim allocAbort_of_allocation fun h ↦ .of_raw h.1 h.2.1 h.2.2)
  | setup h => exact .inr (.inl h)
  | pool hm h => exact .inr (.inr ⟨_, _, hm, h⟩)
  | segment h => exact .inl h
  | layout _ h => exact .inl (ProverAsm.Contract.Prove.EntryImage.LayoutStopAlloc.alloc h)

/-- **A path of Prove with no stop has all its steps, in order** (`ProveSteps`). `ha`: the run came to each state of the path. `hn`: none is at a stop (`RunStop`). `Sp`: the stops of `start`. `Er`: what follows from an input error that the
model gives for the run, where the call's stack has room for `prove_execution`. Else Prove returned with an error of the input. `J`: after the
launch the join and `finish`'s entry (`FinishOr`), if the path names a launch. -/
theorem ProveStepsOf.whole_on [CallShape] {Block : Type} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProveStepsOf W Et Ep Lc N Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ q ∈ L, ¬ Sp q) (ha : ∀ q ∈ L, At q) (hn : ∀ q ∈ L, ¬ RunStop .any Et Ep Lc At b tb off cd q) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned callRepr b tb x r ∧ (ReturnK C₀ b tb x q ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx) (u : MachineState) (J : List MachineState),
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        ((AtRet c u ∧ J = []) ∨ ∃ s t yp p n j c' f, AtLaunch c s t yp p n u ∧ GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ FinishOr c' s t yp p n f ∧ J = [j] ++ [f]) ∧
        ∀ Er : Prop, ((3968 ≤ b.S → LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩) → Er) → ReturnedWhole Ep Er H Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L
          (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [u] ++ J)) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨h1, q, hq, h⟩ := h.resolve_left fun h ↦ hSp r (mem_last hr) h
  refine ⟨r, q, hq, h1, h.imp_right ?_⟩
  rintro ⟨m0, σ0, program, bl0, m1, y, es, rfl, hA, -, hl, -, hE, -, m, _, -, -, -, -, q, hq, h⟩
  obtain ⟨c, hc, rfl, u, hu, h⟩ := h.resolve_left fun h ↦ hn q (mem_last hq) (.way h)
  rcases h.resolve_left fun h ↦ hn u (mem_last hu) (.way h) with ⟨h1, h⟩ | ⟨s, t, yp, p, n, -, h1, j, hj, h⟩
  · exact ⟨program, y, es, bl0, σ0, m0, m, c, u, [], rfl, hA, hc, .inl ⟨h1, rfl⟩, fun _ hEr ↦ by rw [List.append_nil]; exact h.whole_on ha hn hA hl hE hEr⟩
  · obtain ⟨c', h2, h3, f, hf, h⟩ := h.resolve_left fun h ↦ hn j (mem_last hj) (.way h)
    obtain ⟨h4, h⟩ := h.resolve_left fun h ↦ hn f (mem_last hf) (.way h)
    exact ⟨program, y, es, bl0, σ0, m0, m, c, u, [j] ++ [f], rfl, hA, hc, .inr ⟨s, t, yp, p, n, j, c', f, h1, h2, h3, h4, rfl⟩, fun _ hEr ↦ by rw [← List.append_assoc]; exact h.whole_on ha hn hA hl hE hEr⟩

/-- **`whole_on` for the C entry's program** (`shimRepr`). -/
theorem ProveStepsOf.whole {Block : Type} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProveStepsOf W Et Ep Lc N Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ q ∈ L, ¬ Sp q) (ha : ∀ q ∈ L, At q) (hn : ∀ q ∈ L, ¬ RunStop .any Et Ep Lc At b tb off cd q) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned shimRepr b tb x r ∧ (ReturnK C₀ b tb x q ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx) (u : MachineState) (J : List MachineState),
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        ((AtRet c u ∧ J = []) ∨ ∃ s t yp p n j c' f, AtLaunch c s t yp p n u ∧ GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ FinishOr c' s t yp p n f ∧ J = [j] ++ [f]) ∧
        ∀ Er : Prop, ((3968 ≤ b.S → LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩) → Er) → ReturnedWhole Ep Er H Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L
          (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [u] ++ J)) :=
  ProveStepsOf.whole_on h hSp ha hn

/-- **A path of Prove with no stop (`RunStop`) has every pass of `segments::run`, and all other steps, in order** (`ProvePasses`). The list of passes has no stop, and each pass of the model's run is in it: for
each `n` where the model's run has its pass `n` at `s`, a state of the path is at the loop's head for `s`. `Er`: what follows from an input error that the model gives for the
run, where the call's stack has room for `prove_execution`; the steps after `execute_once` have an end with an error only with it. -/
theorem ProvePassesWith.whole_on [CallShape] {ws : Bool} {Block : Type} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop}
    {Xr : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProvePassesWith namedLeg ws md W Et Ep Lc N Xr X Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ q ∈ L, ¬ Sp q) (ha : ∀ q ∈ L, At q) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc At b tb off cd q) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned callRepr b tb x r ∧ ((ReturnK C₀ b tb x q ∧ Xr q) ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx),
        (∃ m1, SerialRun x program m1 y es) ∧ X m0 program y es L (D ++ [r] ++ [q]) ∧
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] <+ L ∧
        (∀ Er : Prop, ((3968 ≤ b.S → LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩) → Er) →
          HeadsOnOf namedLeg ws (fun _ ↦ False) off (ReturnedWhole Ep Er H Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L) L c
            (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩])) ∧
        ∀ (n : Nat) (s : WalkState GPow), PassHead c.plan c.threads c.x0 n s → ∃ c' st, st ∈ L ∧ Face44 c' s st) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨h1, q, hq, h⟩ := h.resolve_left fun h ↦ hSp r (mem_last hr) h
  refine ⟨r, q, hq, h1, h.imp_right ?_⟩
  rintro ⟨m0, σ0, program, bl0, m1, y, es, rfl, hA, -, hl, -, hE, hser, ⟨m, _, -, -, -, -, q, hq, h⟩, hX⟩
  obtain ⟨c, hc, rfl, h⟩ := h.resolve_left fun h ↦ hn q (mem_last hq) (.way h)
  have h' := fun (Er : Prop) hEr ↦ HeadsOnOf.map (End' := ReturnedWhole Ep Er H Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L) (Stop' := fun _ ↦ False) (fun q hq h ↦ hn q hq (.way h))
    (fun _ h ↦ ReturnedOnOf.whole_on h ha hn hA hl hE hEr) h
  exact ⟨program, y, es, bl0, σ0, m0, m, c, ⟨_, hser⟩, hX, rfl, hA, hc, hq, h', fun _ _ hp ↦ HeadsOnOf.pass (h' True fun _ ↦ trivial) hp⟩

/-- **`whole_on` for the C entry's program** (`shimRepr`). -/
theorem ProvePassesWith.whole {ws : Bool} {Block : Type} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop}
    {Xr : MachineState → Prop} {X : MachineData → ProverAsm.Model.Shim.Program → WalkState GPow → List Emit → List MachineState → List MachineState → Prop} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProvePassesWith namedLeg ws md W Et Ep Lc N Xr X Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ q ∈ L, ¬ Sp q) (ha : ∀ q ∈ L, At q) (hn : ∀ q ∈ L, ¬ RunStop md Et Ep Lc At b tb off cd q) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned shimRepr b tb x r ∧ ((ReturnK C₀ b tb x q ∧ Xr q) ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx),
        (∃ m1, SerialRun x program m1 y es) ∧ X m0 program y es L (D ++ [r] ++ [q]) ∧
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] <+ L ∧
        (∀ Er : Prop, ((3968 ≤ b.S → LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩) → Er) →
          HeadsOnOf namedLeg ws (fun _ ↦ False) off (ReturnedWhole Ep Er H Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L) L c
            (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩])) ∧
        ∀ (n : Nat) (s : WalkState GPow), PassHead c.plan c.threads c.x0 n s → ∃ c' st, st ∈ L ∧ Face44 c' s st) :=
  ProvePassesWith.whole_on h hSp ha hn

/-- **A path of Prove with no state at a stop entry has all its steps, in order** (`ProveSteps`). `Sp`: the stops of `start`, which are stop entries. Else Prove returned with an error of the input. `J`: after the
launch the join and `finish`'s entry (`FinishOr`), if the path names a launch. -/
theorem ProveSteps.whole_on [CallShape] {Block : Type} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProveSteps Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ st, Sp st → AtStop st) (hn : NoStop b tb off L) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned callRepr b tb x r ∧ (ReturnK C₀ b tb x q ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx) (u : MachineState) (J : List MachineState),
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        ((AtRet c u ∧ J = []) ∨ ∃ s t yp p n j c' f, AtLaunch c s t yp p n u ∧ GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ FinishOr c' s t yp p n f ∧ J = [j] ++ [f]) ∧
        ReturnedWhole (PoolStops b tb off) True H Block PagesFrom b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L
          (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [u] ++ J)) := by
  obtain ⟨r, q, hq, h1, h⟩ := ProveStepsOf.whole_on h (fun q hq h ↦ hn q hq (.inl (.stop (hSp q h)))) (At := fun _ ↦ True) (fun _ _ ↦ trivial) fun q hq h ↦ hn q hq h.stopFrom
  refine ⟨r, q, hq, h1, h.imp_right ?_⟩
  rintro ⟨program, y, es, bl0, σ0, m0, m, c, u, J, a1, a2, a3, a4, a5⟩
  exact ⟨program, y, es, bl0, σ0, m0, m, c, u, J, a1, a2, a3, a4, a5 True fun _ ↦ trivial⟩

/-- **`whole_on` for the C entry's program** (`shimRepr`). -/
theorem ProveSteps.whole {Block : Type} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProveSteps Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ st, Sp st → AtStop st) (hn : NoStop b tb off L) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned shimRepr b tb x r ∧ (ReturnK C₀ b tb x q ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx) (u : MachineState) (J : List MachineState),
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        ((AtRet c u ∧ J = []) ∨ ∃ s t yp p n j c' f, AtLaunch c s t yp p n u ∧ GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ FinishOr c' s t yp p n f ∧ J = [j] ++ [f]) ∧
        ReturnedWhole (PoolStops b tb off) True H Block PagesFrom b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L
          (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [u] ++ J)) :=
  ProveSteps.whole_on h hSp hn

/-- **A path of Prove with no state at a stop entry has every pass of `segments::run`, and all other steps, in order** (`ProvePasses`). The list of passes has no stop, and each pass of the model's run is in it: for
each `n` where the model's run has its pass `n` at `s`, a state of the path is at the loop's head for `s`. -/
theorem ProvePasses.whole_on [CallShape] {Block : Type} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProvePasses Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ st, Sp st → AtStop st) (hn : NoStop b tb off L) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned callRepr b tb x r ∧ (ReturnK C₀ b tb x q ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx),
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] <+ L ∧
        HeadsOn (fun _ ↦ False) off (ReturnedWhole (PoolStops b tb off) True H Block PagesFrom b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L) L c
          (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩]) ∧
        ∀ (n : Nat) (s : WalkState GPow), PassHead c.plan c.threads c.x0 n s → ∃ c' st, st ∈ L ∧ Face44 c' s st) := by
  obtain ⟨r, q, hq, h1, h⟩ := (ProvePassesOf.extra h).whole_on (fun q hq h ↦ hn q hq (.inl (.stop (hSp q h)))) (At := fun _ ↦ True) (fun _ _ ↦ trivial) fun q hq h ↦ hn q hq h.stopFrom
  refine ⟨r, q, hq, h1, h.imp And.left ?_⟩
  rintro ⟨program, y, es, bl0, σ0, m0, m, c, -, -, a1, a2, a3, a4, a5, a6⟩
  exact ⟨program, y, es, bl0, σ0, m0, m, c, a1, a2, a3, a4, a5 True fun _ ↦ trivial, a6⟩

/-- **`whole_on` for the C entry's program** (`shimRepr`). -/
theorem ProvePasses.whole {Block : Type} {Sp : MachineState → Prop} {C₀ : Callees (EntryTypes RunTrace Block)} {H : BitVec 64 → Prop} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} (h : ProvePasses Sp C₀ b tb cell off cd S k ks ke H Hm x Rp L D) (hSp : ∀ st, Sp st → AtStop st) (hn : NoStop b tb off L) :
    ∃ r q, D ++ [r] ++ [q] <+ L ∧ StartReturned shimRepr b tb x r ∧ (ReturnK C₀ b tb x q ∨
      ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 m : MachineData) (c : SegRun.Top.Ctx),
        q = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ AtProve b tb cell off Hm x σ0 program bl0 m0 ∧ RunCall b.rt tb off S ks x program m c ∧
        D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩] <+ L ∧
        HeadsOn (fun _ ↦ False) off (ReturnedWhole (PoolStops b tb off) True H Block PagesFrom b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L) L c
          (D ++ [r] ++ [q] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩]) ∧
        ∀ (n : Nat) (s : WalkState GPow), PassHead c.plan c.threads c.x0 n s → ∃ c' st, st ∈ L ∧ Face44 c' s st) :=
  ProvePasses.whole_on h hSp hn

end

end

#guard_axioms allocAbort_of_allocation
#guard_axioms RunStop.allocOnly
#guard_axioms ProveStepsOf.whole
#guard_axioms ProvePassesWith.whole
#guard_axioms ProveSteps.whole
#guard_axioms ProvePasses.whole

end ProverX64V3Clmul.Execute.ExecOnce
