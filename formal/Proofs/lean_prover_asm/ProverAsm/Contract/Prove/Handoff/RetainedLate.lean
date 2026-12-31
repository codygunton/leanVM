module

public import ProverAsm.Contract.Prove.Handoff.PacketLate
public import ProverAsm.Contract.Prove.Handoff.Window118
import ProverAsm.Heavy

/-!
# What the commitment needs at the build's end and after the trace's drop, on the run

- `LateFacts`: `LateState`, `OodStart` and `ImageSource` at a state, for the start `m0` of the build;
- `PacketAt.late`: they follow from the packet and the memory that the process keeps, if the bytes that the image fixes are as at the start;
- **`RetainedCutsOf.late`**: they hold at 2656 and at 2658 of each run that has the cuts `RetainedCuts` (`LateCuts`), for the pool, the scratches and the witness of the packet there;
- **`prove_execution_late`**: so they do in a call of Prove, from `prove_execution`'s entry. The premises are those of `prove_execution_retained`.
-/

namespace ProverAsm.Contract.Prove.Handoff

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Commit.X64.Ood.Entry (OodStart)
open ProverAsm.Commit.X64.Keep (ImageSource)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF)
open NativeRustc.ElfWitness (Sizes FlatSec)

@[expose] public section

/-- **What the commitment and `ood_sample` need of the state `m`**, for the message `msg` and the start `m0` of the build: the message, the pool, the scratches, the stack, the frame
and the image (`state`), what the transcript's start needs (`start`), and the image as the callees read it (`image`). -/
structure LateFacts [Kraken.Labels] (rt : Runtime) (S : Nat) (m0 : MachineData) (σ : RtState) (tb : BitVec 64) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (msg : List LeanVM.Parameters.K) (m : MachineData) : Prop where
  state : LateState rt (imageM m0) S σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc msg msg.length m
  start : OodStart S σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc msg m
  image : ImageSource S σ T (tb + addrOf workerIdDtpoffLabel) sc m

/-- **The build's end and the trace's drop with `LateFacts`**: at 2656 and at 2658 the packet, the memory that the process keeps, and `LateFacts`, for the witness `w` that the model
builds; at 2658 also the image's fixed bytes as at the start, and what stays as it is (`StaysAt`). A run from 2656 that does not reach 2658 is at a failed allocation. -/
def LateCut [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m cut : MachineData) (stop : MachineState) : Prop :=
  ∃ σb T pool wp sc chunk w, 0 < chunk ∧
    ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
    PacketAt rt S σb tb tlsOff x pi a hold (traceBlocks stop.data.dmem (proveBuildLoc.trace m)) m cut T pool wp sc w stop.data ∧
    RetainedAt σ M m σb tb tlsOff T pool wp sc stop.data ∧
    LateFacts rt S m σb tb T pool wp sc w.q.toList stop.data ∧
    Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨
      (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
        PacketAt rt S σd tb tlsOff x pi a hold [] m cut T pool wp sc w ret.data ∧
        (ProgramPowersAt σd ret.data.dmem ∧ TablesBuilt ret.data.dmem) ∧
        RetainedAt σ M m σd tb tlsOff T pool wp sc ret.data ∧
        LateFacts rt S m σd tb T pool wp sc w.q.toList ret.data ∧
        (∀ q, FixedByte q → ret.data.dmem.get? q = m.dmem.get? q) ∧ StaysAt S σ M tb (buildFreed a m) m σd T pool wp sc ret.data)) stop

/-- **The cuts of the build's run with `LateFacts`** at its end and after the drop (`LateCut`). -/
def LateCutsOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  BuildStopOf Ep rt k tb tlsOff m cut ∨ (cut.pc = Host.addrOf (k + 1856) ∧
    Eventually (step1 Host.exe) (fun joined ↦ BuildStopOf Ep rt k tb tlsOff m joined ∨ (joined.pc = Host.addrOf (k + 2009) ∧
      Eventually (step1 Host.exe) (fun stop ↦ BuildStopOf Ep rt k tb tlsOff m stop ∨
        (stop.pc = Host.addrOf (k + 2656) ∧ LateCut rt S k σ M tb tlsOff x pi hold a m cut.data stop)) joined)) cut)

/-- **`LateCutsOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev LateCuts [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  LateCutsOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt S k σ M tb tlsOff x pi hold a m cut

/-- **`RetainedFrom` with `LateCuts`**, for the same memory `M` of the ready state at the build's start `m`. -/
def LateFrom [Host] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (cut : MachineState) : Prop :=
  BuildRest S σ tb tlsOff a m ∧ ∃ M, ReadyFrom Z σ0 m0 σ tb tlsOff M m ∧ RetainedCuts rt S k σ M tb tlsOff x pi hold a m cut ∧
    LateCuts rt S k σ M tb tlsOff x pi hold a m cut

end

public section

section
variable [Host] {rt : Runtime} {S k : Nat} {σ σ' : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat}
  {img : MemoryImage κ} {steps : Array Step} {hold freed : List (BitVec 64 × Nat)} {a : BuildArgs} {m cut m' : MachineData} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {M : BitVec 64 → Prop}

/-- **`LateFacts` from the packet and the memory that the process keeps.** `hb`: the witness is the build's. `hfix`: the bytes that the image fixes are as at the start. -/
theorem PacketAt.late (P : PacketAt rt S σ' tb tlsOff x pi a hold freed m cut T pool wp sc w m') (K : RetainedAt σ M m σ' tb tlsOff T pool wp sc m')
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (R : BuildRest S σ tb tlsOff a m) (h8 : 8 ≤ S)
    (hb : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w)
    (hfix : ∀ q, FixedByte q → m'.dmem.get? q = m.dmem.get? q) : LateFacts rt S m σ' tb T pool wp sc w.q.toList m' :=
  ⟨P.lateState K.ready.toReadyOff F R.image h8 hb hfix, P.oodStart K.ready.toReadyOff F R.image h8 hb hfix, P.imageSource K.ready.toReadyOff F R.image h8 hb hfix⟩

/-- `LateFacts` at 2656 and at 2658. -/
theorem RetainedCut.late {stop : MachineState} (h : RetainedCut rt S k σ M tb tlsOff x pi hold a m cut stop) (F : Entry rt S σ tb tlsOff x pi img steps hold a m)
    (R : BuildRest S σ tb tlsOff a m) (h8 : 8 ≤ S) : LateCut rt S k σ M tb tlsOff x pi hold a m cut stop := by
  obtain ⟨σb, T, pool, wp, sc, chunk, w, h1, h2, -, -, P, -, -, -, -, K, hf, -, h⟩ := h
  have hb : ∃ chunk, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w := ⟨chunk, h1, h2⟩
  exact ⟨σb, T, pool, wp, sc, chunk, w, h1, h2, P, K, P.late K F R h8 hb hf, h.mono fun _ hs ↦ hs.imp_right
    fun ⟨hpc, σd, _, P', _, hp, _, _, _, _, K', hf', Y'⟩ ↦ ⟨hpc, σd, P', hp, K', P'.late K' F R h8 hb hf', hf', Y'⟩⟩

/-- **`LateFacts` on the build's run**: each run with the cuts `RetainedCutsOf` has them at 2656 and at 2658. -/
theorem RetainedCutsOf.late {Ep : MachineState → Prop} {st : MachineState} (h : RetainedCutsOf Ep rt S k σ M tb tlsOff x pi hold a m st) (F : Entry rt S σ tb tlsOff x pi img steps hold a m)
    (R : BuildRest S σ tb tlsOff a m) (h8 : 8 ≤ S) : LateCutsOf Ep rt S k σ M tb tlsOff x pi hold a m st :=
  h.imp_right fun ⟨p, _, _, hx⟩ ↦ ⟨p, hx.mono fun _ hx ↦ hx.imp_right fun ⟨p, _, hx⟩ ↦ ⟨p, hx.mono fun _ hx ↦ hx.imp_right fun ⟨p, hx⟩ ↦ ⟨p, hx.late F R h8⟩⟩⟩

end

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_execution` in a call of Prove, from its entry to the cuts of the build, with what the commitment needs at 2656 and at 2658** (`LateFrom`), or to `FrontErr`, or to a
stop. The premises are those of `prove_execution_retained`. -/
theorem prove_execution_late_on [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (LateFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st := by
  obtain ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hrun⟩ := prove_execution_retained_on K L E B hv hX A h hb
  refine ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hrun.mono fun st hx ↦ ?_⟩
  cases hx with
  | build d m1 σ' a runs at_ entry cut =>
    obtain ⟨-, R, M, _, hM, -, hx⟩ := cut
    exact .build d m1 σ' a runs at_ entry ⟨R, M, hM, hx, hx.late entry R (Nat.le_add_left _ _)⟩
  | front err => exact .front err
  | layout d runs h69 stop => exact .layout d runs h69 stop

/-- **`prove_execution_late_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_late (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (LateFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) · · ·)) st :=
  prove_execution_late_on K L E B hv hX A h hb

end

end

#guard_axioms PacketAt.late
#guard_axioms RetainedCutsOf.late
#guard_axioms prove_execution_late

end ProverAsm.Contract.Prove.Handoff
