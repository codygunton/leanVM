module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
public import ProverX64V3Clmul.Execute.ExecOnce.KeptAt
import ProverX64V3Clmul.Execute.ExecOnce.CallerAt
import ProverAsm.Heavy

/-!
# The whole `Witness` on the run of Prove, at the build's end and after the drop of the trace (x86-64)

**`prove_witness_kept`**: on a legal call of Prove, for an input on which the statement's executor halts, at 2656 and at 2658 of the build's run the `Witness` at `1824(%rsp)` holds the
witness `w` that the model builds (`WitnessKept`): the committed stack and also the 36 output and the 27 input columns of the `KECCAK` table, the layout, the memory's log and the words
of the `KECCAK` part (log of the steps, depth, number of steps), and the buffers of its `Vec`s share no byte. `PacketAt` speaks of the stack's words and of the liveness of the blocks.
These facts are for the packet's own `w`, and at the same state as `PacketAt` and `KeptState` for one runtime, pool and scratches.

From 2656 to 2658 the code drops the trace. It writes only the runtime's own bytes, unmapped bytes, the trace's blocks and the stack below the frame (`drop_same`). The 312 bytes of the
`Witness` are in the frame (`drop_frame`), and its blocks are live, none of the trace's, and off the stack (`drop_block`, `EndAt.witnessOff`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Contract.Prove (WitnessKept)

@[expose] public section

/-- **The build's end and the drop's end with the whole `Witness`**, for a run from the build's start `m`: at 2656 and at 2658 the packet, the memory that the process keeps (`KeptState`)
and `WitnessKept`, for the witness `w` that the model builds from `a`. A run from 2656 that does not reach 2658 is at a failed allocation. -/
def WitnessCuts [Host] (Ep : MachineState → Prop) (rt : Runtime) (S k : Nat) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs)
    (m : MachineData) (cut : MachineState) : Prop :=
  BuildStopOf Ep rt k tb tlsOff m cut ∨ (cut.pc = Host.addrOf (k + 1856) ∧
    Eventually (step1 Host.exe) (fun joined ↦ BuildStopOf Ep rt k tb tlsOff m joined ∨ (joined.pc = Host.addrOf (k + 2009) ∧
      Eventually (step1 Host.exe) (fun stop ↦ BuildStopOf Ep rt k tb tlsOff m stop ∨ (stop.pc = Host.addrOf (k + 2656) ∧ ∃ σb T pool wp sc chunk w, 0 < chunk ∧
        ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
        PacketAt rt S σb tb tlsOff x pi a hold (traceBlocks stop.data.dmem (proveBuildLoc.trace m)) m cut.data T pool wp sc w stop.data ∧
        (∃ t, KeptState σb tb tlsOff (WarmMem σb T pool wp sc (tb + addrOf workerIdDtpoffLabel) stop.data.dmem) t stop.data) ∧ WitnessKept a w stop.data ∧
        Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨ (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
          PacketAt rt S σd tb tlsOff x pi a hold [] m cut.data T pool wp sc w ret.data ∧
          (∃ t, KeptState σd tb tlsOff (WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) ret.data.dmem) t ret.data) ∧ WitnessKept a w ret.data)) stop)) joined)) cut)

/-- **The ends of the run** from Prove's entry `b`. `build` is that of `PublishedEnd`, with `WitnessCuts` at the build's cuts; the others are those of `PublishedEnd`. -/
inductive WitnessEnd [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd S : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (st : MachineState) : Prop
  | build {σ program bl m} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {P : Nat} {C : Callees (EntryTypes RunTrace Block)}
      {σ1 ebl kbl cold T pool wp sc} {mx : MachineData}
      (at_ : AtProve b tb cell off Hm x σ program bl m) (serial : SerialRun x program m1 y es) (pages : y.1.pages ≤ P)
      (gives : ∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩))
      (runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩)
      (entry : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩)
      (run : FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ bl ebl kbl x.rho ex.memory Rp.steps mx
        (fun _ ↦ WitnessCuts (PoolStops b tb off) b.rt (execStack b + 8) cd tb off x (reg mx .r8)) st)
  | final (end_ : ReturnK C₀ b tb x st) (early : RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
      (before : RunsBy Host.exe (AtPublishedEntry Block b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | startup (stop : AllocAbort st) (early : RunsBy Host.exe (AtCpuProve b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
      (before : RunsBy Host.exe (AtPublishedEntry Block b tb cell off Hm x) ⟨b.m0, Host.addrOf b.k⟩ st)
  | claim {σ program bl m} {y : WalkState GPow} {es : List Emit} (in_ : InExecute Block b tb cell off S Hm x σ program bl m y es st)
      (stop : AllocAbort st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
  | setup {σ program bl m} {y : WalkState GPow} {es : List Emit} (in_ : InExecute Block b tb cell off S Hm x σ program bl m y es st)
      (stop : SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)

end

public section

/-- **The whole `Witness` on the build's run**, at 2656 and at 2658, for the cuts that `PublishedEnd.build` has. -/
theorem _root_.ProverAsm.Contract.Prove.Handoff.RetainedFromOf.witness [Host] {Z R : BitVec 64 → Prop} {σ σ1 : RtState} {m m1 : MachineData} {tb buf : BitVec 64} {off S n unit cap k : Nat}
    {a : BuildArgs} {rt : Runtime} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {cut : MachineState} {Ep : MachineState → Prop}
    (h : RetainedFromOf Ep Z σ m rt S k σ1 tb off x pi hold a m1 cut) (hl : ExecLoaded Z σ m tb off) (hI : CallImage proveImageAll σ tb off n unit R buf cap m) :
    WitnessCuts Ep rt S k tb off x pi hold a m1 cut := by
  obtain ⟨-, B, M, t, hr, hb, h⟩ := h
  have kept : ∀ {σ' T pool wp sc w freed c m'}, PacketAt rt S σ' tb off x pi a hold freed m1 c T pool wp sc w m' → RetainedAt σ1 M m1 σ' tb off T pool wp sc m' →
      (∀ q, FixedByte q → m'.dmem.get? q = m1.dmem.get? q) → StaysAt S σ1 M tb (buildFreed a m1) m1 σ' T pool wp sc m' →
      ∃ t', KeptState σ' tb off (WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem) t' m' := fun P K hf Y ↦ by
    obtain ⟨-, -, -, -, htb, hoff, -, hP, hpl, -⟩ := P
    exact KeptState.at_cut hl hI hr hb B.image K Y hf htb hoff hP hpl
  exact h.imp_right fun ⟨p, _, _, hx⟩ ↦ ⟨p, hx.mono fun _ hx ↦ hx.imp_right fun ⟨p, _, hx⟩ ↦ ⟨p, hx.mono fun _ hx ↦ hx.imp_right fun ⟨p, hx⟩ ↦
    let ⟨σb, T, pool, wp, sc, chunk, w, h0, hw, _, _, P, W, _, _, _, K, hf, Y, _, hx⟩ := hx
    ⟨p, σb, T, pool, wp, sc, chunk, w, h0, hw, P, kept P K hf Y, W, hx.mono fun _ ⟨p, σd, _, P', W', _, _, _, _, _, K', hf', Y'⟩ ↦
      .inr ⟨p, σd, P', kept P' K' hf' Y', W'⟩⟩⟩⟩

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`leanvm_prover_prove` from its entry to the build's cuts with the whole `Witness`** (`WitnessCuts`), or to one of the other ends of `PublishedEnd`. The premises are those of
`prove_published`. -/
theorem prove_witness_kept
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
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (WitnessEnd C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_published hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ h ↦ by
    cases h with
    | build at_ loaded serial pages gives runs entry tables run =>
      exact .build at_ serial pages gives runs entry (run.imp fun _ _ _ _ h ↦ h.witness loaded at_.shared.image)
    | final end_ early before => exact .final end_ early before
    | startup stop early before => exact .startup stop early before
    | claim in_ stop => exact .claim in_ stop
    | setup in_ stop => exact .setup in_ stop

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverAsm.Contract.Prove.Handoff.RetainedFromOf.witness
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_witness_kept
