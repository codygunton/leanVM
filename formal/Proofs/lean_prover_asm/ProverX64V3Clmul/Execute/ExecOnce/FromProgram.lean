module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Heavy

/-!
# From `cpu::prove`'s entry to the cuts of `prove_execution`'s build (x86-64)

`prove_published` starts at the C entry. A Rust caller calls `cpu::prove` with a `Program` that it has in memory. **`prove_from_program`** is the theorem from there: a state at `cpu::prove`'s entry with the program, the runtime and the
image in memory (`ProgramCall`), on an input for which the statement's executor halts, runs into the build of `prove_execution` for the published run, or to a stop. It is the part of `prove_published_ends` after `start`.

**The ends** (`ProgramEndOf`) are those of `PublishedEndOf` without the two before `cpu::prove`'s entry, `final` and `startup`: no error of the input is left, and `start` does not run. They speak of the run from this entry: the context `progCtx`
has `cpu::prove`'s place and state where the C entry's context has Prove's.

**`programCall_of_prove`**: each call of `cpu::prove` that Prove makes has a `ProgramCall`. So the premise holds where `prove_published` comes by.

**Open**, against `prove_published`:

- gone: that the run starts in Prove's code, the C input (`LegalCall`), `start`'s contract and the random keys, the memory of an earlier call at Prove's entry. `ListPlaced` still asks that all ingested functions are placed,
  Prove's and `start`'s among them, so a binary without the C entry does not meet it;
- in their place: the program is one that `start` makes from `x`, with its hint map in any order (`hM`; `startProgram_iff` says it by the program's content); and on the caller's state (`ProgramCall`): the program is in memory (`pre`), the shared memory
  of the process is ready (`shared`), the objects are apart (`apart`), the executor's image is loaded (`loaded`) and `TABLES` is built (`tables`);
- as before: the other placed code, the linked file, the library's contracts and the stacks, that `DBG_PROF` is not set.

**The code is the pinned one**: `cpu::prove` and all that it calls are at places with the pinned instructions. A program that is compiled with other options has other code. That it has this code is an assumption of its own.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr shimShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (CpuProvePreGot ProgramApart StartProgram)

@[expose] public section

/-- **A call of `cpu::prove` from the state `m`** by any caller, with `S` bytes of stack and the runtime at `σ`: the program, the witness, the public input and the rate of `x` are its arguments. `H`: the memory that the process's calls share. -/
structure ProgramCall (shape : CallShape) [Host] (rt : Runtime) (S : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (tb : BitVec 64) (off : Nat)
    (H : BitVec 64 → Prop) (m : MachineData) : Prop where
  /-- `cpu::prove`'s precondition: among it, the `Program` at RSI holds `program` in the blocks `bl`. -/
  pre : CpuProvePreGot callRepr rt S σ x program bl x.rho m
  /-- The shared memory's state at this call, and the prover's image, off the stack and the objects. -/
  shared : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σ m H S σ program bl m
  /-- The result, the program and the public input are apart. -/
  apart : ProgramApart bl m
  /-- The executor's image, off all that the call may write. -/
  loaded : ExecLoaded (fun p ↦ callMine S m p ∨ HeldMem σ H p) σ m tb off
  /-- The tables of `g`'s powers are built. -/
  tables : TablesBuilt m.dmem

/-- The context of a run from `cpu::prove`'s entry: its place `k`, its state `m`. It has no output buffer. -/
def progCtx (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : ProverX64V3Clmul.Shim.Ctx where
  k := k
  m0 := m
  rt := rt
  S := S
  σ₀ := σ
  buf := 0
  cap := 0

/-- **The ends of a run through `cpu::prove`'s entry**, from the context `b`: `PublishedEndOf` without the ends before that entry (`final`, `startup`). -/
inductive ProgramEndOf [CallShape] [Host] (W Et Ep : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop
  | build {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)}
      {σ1 ebl kbl cold T pool wp sc} {mx : MachineData}
      (at_ : AtProve b tb cell off Hm x σ program bl m) (loaded : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off)
      (serial : SerialRun x program m1 y es) (pages : y.1.pages ≤ P)
      (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
      (runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩)
      (entry : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
      (tables : TablesBuilt mx.dmem)
      (run : FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl ebl kbl x.rho ex.memory Rp.steps mx
        (RetainedFromOf Ep (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg mx .r8) · · ·) st)
  | claim {σ program bl m} {y : WalkState GPow} {es : List Emit} (in_ : InExecuteOf W Block b tb cell off S Hm x σ program bl m y es st)
      (stop : AllocAbort st ∨ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
  | setup {σ program bl m} {y : WalkState GPow} {es : List Emit} (in_ : InExecuteOf W Block b tb cell off S Hm x σ program bl m y es st)
      (stop : SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **The ends as the trusted contracts give them**: a stop entry, or inside `POOL`'s setup one of its named ends (`PoolStops`). -/
abbrev ProgramEnd [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop :=
  ProgramEndOf (StopFrom b tb off) (TopologyInitEnd AtStop) (PoolStops b tb off) Block b tb cell off cd S Hm x Rp st

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off : Nat}
  {H : BitVec 64 → Prop} {m : MachineData}

/-- The places of the call's objects. -/
theorem ProgramCall.places [shape : CallShape] (h : ProgramCall shape rt S σ x program bl tb off H m) : CallerPlaces S σ m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hg, -⟩ := id h.pre
  have hl := h.shared.live
  have ha := h.apart
  exact {
    progRes := ha.res
    pubRes := ha.pubRes
    pubProg := ha.pub
    progGot := hg.2
    pubGot := ha.pubGot
    live := fun b hb q hq ↦ ⟨fun hx ↦ hl q (.inl hx) b hb hq, fun hx ↦ hl q (.inr ⟨(reg m .rsi, 216), .tail _ (.head _), hx⟩) b hb hq,
      fun hx ↦ hl q (.inr ⟨(reg m .r8, 48), .tail _ (.tail _ (.head _)), hx⟩) b hb hq⟩ }

/-- **The state of `prove_published`'s proof at `cpu::prove`'s entry**, with this call's own state as the start. -/
theorem ProgramCall.atProve [shape : CallShape] (h : ProgramCall shape rt S σ x program bl tb off H m) (hM : StartProgram x program) (k : Nat) :
    AtProve (progCtx k rt S σ m) tb (tb + addrOf workerIdDtpoffLabel) off (fun _ ↦ H) x σ program bl m :=
  ⟨hM, h.pre, h.shared, h.places⟩

end

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off : Nat} {Hm : DataMem → BitVec 64 → Prop}

/-- **Prove's own call is a `ProgramCall`** on a program that `start` made: where the run of Prove is at `cpu::prove`'s entry, the state has it, with the runtime and the shared memory of that state. -/
theorem programCall_of_prove [shape : CallShape] (hc : cell = tb + addrOf workerIdDtpoffLabel) {st : MachineState} (h : AtCpuProve b tb cell off Hm x st) :
    ∃ σ program bl, StartProgram x program ∧ ProgramCall shape b.rt b.S σ x program bl tb off (Hm st.data.dmem) st.data := by
  subst hc
  obtain ⟨-, σ, program, bl, A, -, hl, ht⟩ := h
  have hb : ∀ y ∈ bl, y ∈ σ.live := A.pre.2.2.2.1
  exact ⟨σ, program, bl, A.made, {
    pre := A.pre
    shared := {
      shared := ⟨vocab_restart A.shared.shared.1, A.shared.shared.2⟩
      inputs := A.shared.inputs
      hole := A.shared.hole
      image := A.shared.image
      off := A.shared.off
      live := A.shared.live }
    apart := {
      res := A.places.progRes
      blocks := fun y hy q hq ↦ (A.places.live y (hb y hy) q hq).2.1
      pub := A.places.pubProg
      pubRes := A.places.pubRes
      pubGot := A.places.pubGot }
    loaded := hl
    tables := ht }⟩

end

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc cd : Nat} {Hm : DataMem → BitVec 64 → Prop} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **From `cpu::prove`'s entry `m`, which the run from `b` has reached, to the ends.** The premises are `prove_published_ends`'s that the code after that entry uses. -/
theorem cpu_prove_ends [CallShape] {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st)
    -- The ends of the two setups.
    (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (L : BuildRunLink) (Es : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at `cpu::prove`'s entry, and the run to it.
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hs : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) (hb : TablesBuilt m.dmem)
    (hr : RunsBy Host.exe (AtPublishedEntry Block b tb (tb + addrOf workerIdDtpoffLabel) off Hm x) ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
    -- The statement: the input is valid and its executor halts, with the facts on its replay.
    (hv : ProverAsm.Statement.ValidInput x) (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (ProgramEndOf W Et Ep Block b tb (tb + addrOf workerIdDtpoffLabel) off cd S Hm x Rp) ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hr' : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ := hr.mono fun _ h ↦ h.elim
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have once := once_inside_of (G := fun st ↦ AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
    (fun st h ↦ h.elim (fun h ↦ hW st (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1)) fun h ↦ h.elim (·.ends.elim (hEt st) (hEp st)) fun h ↦ hW st (joinStop_ok.1 _ h.1))
    (once_ends hW hEt hEp (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ (fun _ ↦ hN))
  have front : Eventually (step1 Host.exe) (fun st ↦ AtPublishedEntry Block b tb (tb + addrOf workerIdDtpoffLabel) off Hm x st ∨
      (AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ∧
        InOnceOf W (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) x
          (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st) ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ :=
    (untie hr' ((publish_to_execution hcp hcw hs A.shared hb once hlib.1 (by omega) (by omega)).mono fun _ h ↦ h.symm)).mono fun _ ⟨h, _⟩ ↦
      h.symm.imp_left fun ⟨C, P, hP, hC, e1, e2⟩ ↦ ⟨σ, program, bl, m, m1, y, es, P, C, A, hld, hser, hP, hC, e1, e2⟩
  -- the run meets `prove_execution`'s entry at its end only
  refine (eventually_runsBy (R := AtPublishedEntry Block b tb (tb + addrOf workerIdDtpoffLabel) off Hm x) (fun _ ↦ .inl) front).bind fun st ⟨h, hx⟩ ↦ ?_
  have hr := hr.trans hx
  rcases h with ⟨σ, program, bl, m, m1, y, es, P, C, A, hld, hser, hP, hC, e1, e2⟩ | ⟨h, hi⟩
  · obtain ⟨mx, pc⟩ := st
    obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hran, hrun⟩ := prove_execution_retained_ends_on (hN.hole B.df (Nat.le_add_right _ 8) (pool_at_build B)) K L Es B hv (runsProg_of_serial hv A.made hser hex Rp hparts hP (hC _ _ _)) A e1 e2
    obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
    obtain rfl := Except.ok.inj he
    exact hrun.mono fun _ hx ↦ .build A hld hser hP hC (hr.mono fun _ h ↦ h.elim) e1 e2 hx
  · have hin : InExecuteOf W Block b tb (tb + addrOf workerIdDtpoffLabel) off S Hm x σ program bl m y es st := ⟨A, ⟨m1, hser⟩, hr', hi, hr⟩
    exact .done _ (h.elim (.claim hin <| .inl ·) (Or.elim · (.setup hin) (.claim hin <| .inr ·)))

end

section
variable [Host] {rt : Runtime} {T k : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {tb : BitVec 64} {off Sw S Sc cd : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`cpu::prove` from its entry, for any caller that has the program in memory**, to `prove_execution`'s entry and the cuts of its build for the published run, or to a stop. `T`: the stack below the call. -/
theorem prove_from_program_on [shape : CallShape]
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (ProgramEnd Block (progCtx k rt T σ m) tb (tb + addrOf workerIdDtpoffLabel) off cd S (fun _ ↦ H) x Rp) ⟨m, Host.addrOf k⟩ := by
  have hpc : Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel = Host.addrOf k := hk.label (j := 0) rfl
  have h := cpu_prove_ends (b := progCtx k rt T σ m) (Hm := fun _ ↦ H) (Block := Block) StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (SetupsEnd.wide (s0 := ⟨m, Host.addrOf k⟩)) hl hm hcd L E B hge h1 h2 h3 (I.atProve hM k)
    (publish_start I.pre I.shared I.apart hρ L.path) I.loaded I.tables (hpc ▸ .refl _) hv hex Rp hparts
  rwa [hpc] at h

/-- **`prove_from_program_on` for the C entry's program** (`shimRepr`). -/
theorem prove_from_program
    -- The placed code: `cpu::prove` at `k`, `prove_execution` at `cd`.
    (hl : ListPlaced) (hm : MorePlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shimShape rt T σ x program bl tb off H m) (hM : StartProgram x program) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (ProgramEnd Block (progCtx k rt T σ m) tb (tb + addrOf workerIdDtpoffLabel) off cd S (fun _ ↦ H) x Rp) ⟨m, Host.addrOf k⟩ :=
  prove_from_program_on hl hm hk hcd L E B hge h1 h2 h3 I hM hv hρ hex Rp hparts

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.programCall_of_prove
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.cpu_prove_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_from_program
