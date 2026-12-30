module

public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
public import ProverX64V3Clmul.Execute.ExecOnce.KeptJoin
public import ProverX64V3Clmul.Execute.ExecOnce.ExecAtCpu
public import ProverX64V3Clmul.Execute.ExecOnce.OnceOfExecution
public import ProverX64V3Clmul.Execute.ExecOnce.OnceStopIn
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTied
public import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
public import ProverX64V3Clmul.Execute.ExecOnce.RunsProgOf
public import ProverAsm.Contract.Prove.Handoff.FromProve
public import ProverAsm.Contract.Prove.Handoff.Window118
public import ProverAsm.Contract.Prove.PublishToExecution
public import ProverAsm.Contract.Prove.PublishCaller
public import ProverX64V3Clmul.Shim.StartK.OrStop
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# The caller's own heap blocks at the end of the trace's drop, on the run of Prove (x86-64)

**`prove_caller_kept`**: a legal call of Prove, on an input for which the statement's executor halts, runs to `prove_execution`'s entry for the published run with the caller's own heap blocks
kept, and from there to the build's cuts, or to a named end: `KeptEnd`. At 2656, before the drop of the trace, and at 2658, after it, each block that is live at Prove's entry and has no
byte of the memory that the calls share is live, and its bytes are as at the entry but for the output and its buffer (`CallerKept`), for the same runtime as `KeptState` (`CallerCuts`).

It stands beside `prove_published` and has its premises. That theorem says more of the ends before the build, for its entries of `cpu::prove` and `prove_execution` do not ask for the
caller's blocks.
The caller's blocks are stated at the two cuts only: not at a stop or a return before `cpu::prove`'s entry, not at `FrontErr`, and not at a stop inside `layout_of`. `CallerCuts` has
the run from 118 to its cut.

The parts: from the entry to `cpu::prove`'s the program's start frees none of these blocks and the entry code writes none (`EntryBlocks`); to `prove_execution`'s they are off all that
`cpu::prove` writes (`BlocksAt`); to the build's start they are so again (`BlocksFrom`); the build and the drop hand back none of them and write no byte of them (`StaysAt`).
**Open**: the state at Prove's return with a proof.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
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
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The caller's own heap blocks at the state `m`** of a call of Prove from `b`, with the runtime at `σ`: each block that is live at the entry and has no byte of `H` is live, and its bytes
are as at the entry, but for the output and its buffer. -/
def CallerKept (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (σ : RtState) (m : MachineData) : Prop :=
  ∀ c ∈ b.σ₀.live, ¬ Meets H c → c ∈ σ.live ∧ ∀ q, InRange c.1 c.2 q → ¬ InRange b.outp 32 q → ¬ InRange b.buf b.cap q → m.dmem.get? q = b.m0.dmem.get? q

/-- **`CallerKept` with `KeptState`, at 2656 and at 2658** of the build's run from its start `m`, at 118 (`Runs`): for the runtime, the pool and the scratches of the packet there. A run from 2656 that does
not reach 2658 is at a failed allocation. -/
def CallerCuts [Host] (b : ProverX64V3Clmul.Shim.Ctx) (H : BitVec 64 → Prop) (S k : Nat) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  Runs Host.exe ⟨m, Host.addrOf (k + 118)⟩ cut ∧ (BuildStop b.rt k tb tlsOff m cut ∨ (cut.pc = Host.addrOf (k + 1856) ∧
    Eventually (step1 Host.exe) (fun joined ↦ BuildStop b.rt k tb tlsOff m joined ∨ (joined.pc = Host.addrOf (k + 2009) ∧
      Eventually (step1 Host.exe) (fun stop ↦ BuildStop b.rt k tb tlsOff m stop ∨ (stop.pc = Host.addrOf (k + 2656) ∧ ∃ σb T pool wp sc w,
        PacketAt b.rt S σb tb tlsOff x pi a hold (traceBlocks stop.data.dmem (proveBuildLoc.trace m)) m cut.data T pool wp sc w stop.data ∧
        (∃ t, KeptState σb tb tlsOff (WarmMem σb T pool wp sc (tb + addrOf workerIdDtpoffLabel) stop.data.dmem) t stop.data) ∧ CallerKept b H σb stop.data ∧
        Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨ (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
          PacketAt b.rt S σd tb tlsOff x pi a hold [] m cut.data T pool wp sc w ret.data ∧
          (∃ t, KeptState σd tb tlsOff (WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) ret.data.dmem) t ret.data) ∧ CallerKept b H σd ret.data)) stop)) joined)) cut))

/-- **`cpu::prove`'s entry in Prove's call, with the caller's own blocks kept**: what `AtCpuProve` has, and `EntryBlocks`. -/
def AtCallerKept [CallShape] [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop :=
  st.pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ∃ σ program bl, AtProve b tb cell off Hm x σ program bl st.data ∧
    PublishStart b.rt tb off b.S x program bl x.rho σ (Hm st.data.dmem) st.data ∧
    ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (Hm st.data.dmem) p) σ st.data tb off ∧ TablesBuilt st.data.dmem ∧
    EntryBlocks b (Hm b.m0.dmem) (Hm st.data.dmem) σ st.data

/-- **The ends of the run with the caller's blocks**, from Prove's entry `b`:

- `build`: a run from `b` reaches `prove_execution`'s entry `mx` (`runs`) for the serial run of the program that `start` made, and at `cpu::prove`'s entry `m` it had the caller's blocks
  (`caller`). From `mx` (`run`): a cut of the build with `CallerCuts`, `FrontErr`, or a stop;
- `early`: Prove's return with an error of the input (`ReturnK`), or a failed allocation of `start` (`AllocAbort`). A run from `b` to it does not meet `cpu::prove`'s entry with the caller's
  blocks kept (`notMet`). It is not said that it did not meet that entry without them: that is in `PublishedEnd`;
- `inside`: a run from `b` reaches `cpu::prove`'s entry with the caller's blocks (`caller`, `called`), and by a run from there `st` is in that call at a failed allocation, or at a stop of a setup or of `segments::run`, in a
  call of `execute_once` (`in_`). -/
inductive KeptEndOf [CallShape] [Host] (W Et Ep : MachineState → Prop) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop
  | build {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)}
      {σ1 ebl kbl cold T pool wp sc} {mx : MachineData}
      (at_ : AtProve b tb cell off Hm x σ program bl m) (caller : EntryBlocks b (Hm b.m0.dmem) (Hm m.dmem) σ m)
      (serial : SerialRun x program m1 y es) (pages : y.1.pages ≤ P)
      (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
      (runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩)
      (entry : AtExecutionWith (OwnBlocks σ (Hm m.dmem)) C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
      (run : FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl ebl kbl x.rho ex.memory Rp.steps mx
        (fun _ ↦ CallerCuts b (Hm b.m0.dmem) (execStack b + 8) cd tb off x (reg mx .r8)) st)
  | early (end_ : ReturnK C₀ b tb x st ∨ AllocAbort st) (notMet : RunsBy Host.exe (AtCallerKept b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | inside {σ program bl m} {y : WalkState GPow} {es : List Emit} (at_ : AtProve b tb cell off Hm x σ program bl m) (caller : EntryBlocks b (Hm b.m0.dmem) (Hm m.dmem) σ m)
      (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (in_ : InOnceOf W (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st)
      (stop : AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)

/-- **`KeptEndOf` where the setups' stops are any stop entry**, as the trusted contracts allow. -/
abbrev KeptEnd [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop :=
  KeptEndOf AtStop AtStop AtStop C₀ b tb cell off cd S Hm x Rp st

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {M : BitVec 64 → Prop} {σ σ1 σ' : RtState} {m m1 m' : MachineData} {tb cell pool wp : BitVec 64} {off S T : Nat} {sc : Scratches}
  {t : Option GPowHdr} {a : BuildArgs} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- **The caller's blocks at a state `m'` after the build's start `m1`.** `E`: `cpu::prove`'s entry `m`; `hb`: the start. -/
theorem _root_.ProverAsm.Contract.Prove.EntryBlocks.kept {H H' : BitVec 64 → Prop} (E : EntryBlocks b H H' σ m)
    (hb : BlocksFrom (OwnBlocks σ H') m σ1 M a m1) (Y : StaysAt S σ1 M tb (buildFreed a m1) m1 σ' T pool wp sc m') :
    CallerKept b H σ' m' := fun c hc hn ↦ by
  obtain ⟨h1, h2, h3⟩ := E c hc
  obtain ⟨k1, k2, k3⟩ := hb c ⟨h1, h2 hn⟩
  obtain ⟨j1, j2⟩ := Y.block c k1 k2 fun q hq ↦ (k3 q hq).1
  exact ⟨j1, fun q hq ho hb ↦ ((j2 q hq).trans (k3 q hq).2).trans (h3 q hq ho hb)⟩

/-- **The caller's own heap blocks on the build's run**, at 2656 and at 2658, with `KeptState`, for the cuts of the build with the caller's blocks (`RetainedWith`). `A`, `E`, `hl`: what `cpu::prove`'s entry
`m` has (`AtCallerKept`). -/
theorem _root_.ProverAsm.Contract.Prove.Handoff.RetainedWithOf.caller [CallShape] {k : Nat} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {cut : MachineState}
    (h : RetainedWith (OwnBlocks σ (Hm m.dmem)) (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt S k σ1 tb off x pi hold a m1 cut) (A : AtProve b tb cell off Hm x σ program bl m)
    (E : EntryBlocks b (Hm b.m0.dmem) (Hm m.dmem) σ m) (hl : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) :
    CallerCuts b (Hm b.m0.dmem) S k tb off x pi hold a m1 cut := by
  obtain ⟨⟨-, hrun⟩, B, M, t, hr, hb, hc, h⟩ := h
  have kept : ∀ {σ' T pool wp sc w freed c m'}, PacketAt b.rt S σ' tb off x pi a hold freed m1 c T pool wp sc w m' → RetainedAt σ1 M m1 σ' tb off T pool wp sc m' →
      (∀ q, FixedByte q → m'.dmem.get? q = m1.dmem.get? q) → StaysAt S σ1 M tb (buildFreed a m1) m1 σ' T pool wp sc m' →
      (∃ t', KeptState σ' tb off (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem) t' m') ∧ CallerKept b (Hm b.m0.dmem) σ' m' := fun P K hf Y ↦ by
    obtain ⟨-, -, -, -, htb, hoff, -, hP, hpl, -⟩ := P
    exact ⟨KeptState.at_cut hl A.shared.image hr hb B.image K Y hf htb hoff hP hpl, E.kept hc Y⟩
  refine ⟨hrun, ?_⟩
  exact h.imp_right fun ⟨p, _, _, hx⟩ ↦ ⟨p, hx.mono fun _ hx ↦ hx.imp_right fun ⟨p, _, hx⟩ ↦ ⟨p, hx.mono fun _ hx ↦ hx.imp_right fun ⟨p, hx⟩ ↦
    let ⟨σb, T, pool, wp, sc, _, w, _, _, _, _, P, _, _, _, _, K, hf, Y, hx⟩ := hx
    ⟨p, σb, T, pool, wp, sc, w, P, (kept P K hf Y).1, (kept P K hf Y).2, hx.mono fun _ hs ↦ hs.imp_right fun ⟨p, σd, _, P', _, _, _, _, _, _, K', hf', Y'⟩ ↦
      ⟨p, σd, P', kept P' K' hf' Y'⟩⟩⟩⟩

/-- The ends of the run from `prove_execution`'s entry, for a weaker fact at the build's cuts. -/
theorem _root_.ProverAsm.Contract.Prove.Handoff.FromEntry.imp {Block : Type} {cold : Option Nat} {C : Callees (EntryTypes RunTrace Block)} {rt : Runtime} {S k : Nat} {σ : RtState}
    {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {off : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {bl ebl kbl : List HeapBlock} {ρ κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {mx : MachineData} {Q Q' : RtState → List (BitVec 64 × Nat) → BuildArgs → MachineData → MachineState → Prop} {st : MachineState}
    (h : FromEntry cold C rt S k σ T pool wp cell tb sc off x program e ks bl ebl kbl ρ img steps mx Q st) (hQ : ∀ σ hold a m, Q σ hold a m st → Q' σ hold a m st) :
    FromEntry cold C rt S k σ T pool wp cell tb sc off x program e ks bl ebl kbl ρ img steps mx Q' st := by
  cases h with
  | build d m1 σ1 a runs at_ entry cut => exact .build d m1 σ1 a runs at_ entry (hQ _ _ _ _ cut)
  | front err => exact .front err
  | layout d runs h69 stop => exact .layout d runs h69 stop

end

public section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_caller_kept_ends`, with one more end `E'`**: a state in `E'`, which the premise allows as a stop of `start`. Before it the run did not come to
`AtCallerKept`. -/
theorem prove_caller_kept_ends_or {E' : MachineState → Prop} {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ KeptEndOf W Et Ep C₀ b tb cell off cd S (callMem tb M t) x Rp st ∨ E' st ∧ RunsBy Host.exe (AtCallerKept b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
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
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh B.df hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  -- to `cpu::prove`'s entry
  refine (eventually_runsBy (R := AtCallerKept b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x) (fun _ ↦ .inl) ((prove_to_cpu_prove_blocks (S := fun st ↦ AllocAbort st ∨ E' st) (C := C₀)
    (G := fun PR' _ ↦ PR' = shimRepr) (X := InRegions execOnly.readOnly) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp
    hstart L.path
    I.keys I.inputMapped (fun _ _ _ _ _ _ ↦ ⟨shimRepr, hdrop, rfl, fun _ _ h ↦ h⟩) I.live hlib'.2.2.2.2.2.2.2.2.1).mono fun _ h ↦ h.imp_left fun ⟨hpc, PR', σ, program, bl, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ ↦ by
      subst a0
      exact ⟨hpc, σ, program, bl, ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩, publish_start a2 a3 a7 hρ L.path, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3,
        a4.2, fun c hc ↦ (a9 c hc).imp_right (.imp_left fun h hn ↦ h fun ⟨q, hq, hr⟩ ↦ hn ⟨q, hq.imp_left (.imp_left .inl), hr⟩)⟩)).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with ⟨hpc, σ, program, bl, A, hs, hld, hb, hcb⟩ | h
  swap
  · exact .done _ (h.elim (fun h ↦ .inl (.early (.inl h) hr)) fun h ↦ h.elim (fun h ↦ .inl (.early (.inr h) hr)) fun h ↦ .inr ⟨h, hr⟩)
  suffices h : Eventually (step1 Host.exe) (KeptEndOf W Et Ep C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S (callMem tb M t) x Rp) st from h.mono fun _ ↦ .inl
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  have hr := hr.mono (R' := fun _ ↦ False) fun _ h ↦ h.elim
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have once := once_inside_of (G := fun st ↦ AllocAbort st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf W (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
    (fun st h ↦ h.elim (fun h ↦ hW st (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1)) fun h ↦ h.elim (·.ends.elim (hEt st) (hEp st)) fun h ↦ hW st (joinStop_ok.1 _ h.1))
    (once_ends hW hEt hEp (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ (fun _ ↦ hN))
  -- to `prove_execution`'s
  refine (untie hr ((publish_to_execution_blocks hcp hcw hs A.shared hb once hlib.1 (by omega) (by omega)).mono fun _ h ↦ h.symm)).bind fun st ⟨h, hrx⟩ ↦ ?_
  rcases h with ⟨h, hi⟩ | ⟨C, P, hP, hC, e1, e2⟩
  · exact .done _ (.inside A hcb hr hi h)
  obtain ⟨mx, pc⟩ := st
  obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
  -- to the cuts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hran, hrun⟩ := prove_execution_retained_blocks K L E B hv (runsProg_of_serial hv A.made hser hex Rp hparts hP (hC _ _ _)) A e1 e2
  obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
  obtain rfl := Except.ok.inj he
  exact hrun.mono fun _ hx ↦ .build A hcb hser hP hC hrx e1 (hx.imp fun _ _ _ _ h ↦ h.caller A hcb hld)

/-- **`prove_caller_kept`, where the two setups end in `Et` and `Ep` only** (`hN`). `W`: any set with the stop entries and these ends. -/
theorem prove_caller_kept_ends {W Et Ep : MachineState → Prop} (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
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
    Eventually (step1 Host.exe) (KeptEndOf W Et Ep C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_caller_kept_ends_or (E' := fun _ ↦ False) (C₀ := C₀) hW hEt hEp hN hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hex Rp hparts).mono
    fun _ h ↦ h.resolve_right (·.1)

/-- **`leanvm_prover_prove` keeps the caller's own heap blocks** to the cuts at 2656 and 2658 of the build, or the run is at one of the other ends of `KeptEnd`. -/
theorem prove_caller_kept
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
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
    Eventually (step1 Host.exe) (KeptEnd C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_caller_kept_ends (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) .wide hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverAsm.Contract.Prove.EntryBlocks.kept
#guard_axioms ProverAsm.Contract.Prove.Handoff.RetainedWithOf.caller
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_caller_kept_ends_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_caller_kept_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_caller_kept
