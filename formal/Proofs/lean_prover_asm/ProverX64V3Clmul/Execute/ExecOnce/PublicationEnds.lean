module

public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
public import ProverX64V3Clmul.Execute.ExecOnce.CallEnds
public import ProverX64V3Clmul.Execute.ExecOnce.PoolAtStart
public import ProverX64V3Clmul.Execute.ExecOnce.SetupsKnown
public import ProverX64V3Clmul.Execute.ExecOnce.StartTrace
import ProverX64V3Clmul.Execute.ExecOnce.CallRet
import ProverX64V3Clmul.Execute.ExecOnce.LateProve
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Contract.Prove.Handoff.FromProve
import ProverAsm.Heavy

/-!
# One given execution of Prove, for any valid input: the published run, and each return with an error (x86-64)

`r` is one execution from Prove's entry (`Trace`). **`publication_ends`**: for each valid input whose hints look at few cells, and each rate below `2 ^ 32`, `r` is in one of these cases (`PublicationEnds`), or it has a place in `Refused` (`start`'s random bytes):

| case | places of `r`, in this order |
|---|---|
| `early` | `start`'s return; Prove's return before `cpu::prove`'s call, with status 4 (or 16 for a rate that is not taken) |
| `startup` | the first failed allocation, before `cpu::prove`'s call |
| `rate`, `rateStop` | a rate outside `1..=4`: `cpu::prove`'s call; Prove's return with 16, or a failed allocation |
| `called` | a rate of 1 to 4: `cpu::prove`'s call, and what follows it (`CallEnds`): the published run at 23, 69 and 118; or 23, 69, 112 and the three returns, with 18; or 23 and the three returns, with 17; or `cpu::prove`'s and Prove's return with the fault; or a listed stop |

In `called` Prove's return is after `cpu::prove`'s (`ProveBack`), with the memory, the registers and the process there (`ErrorBack`).

**The number of pages** is a parameter (`N`). The theorem has `PagesOf`: the serial run's number, or one more if its cells fill their last page. Which form is wanted is undecided. All else is exact.

**The ends inside a setup** are in the sets `Et` and `Ep` of the premise `hN`. `publication_ends_known` has the ends of `POOL`'s setup by name (`SetupEndOn`), with premises that no theorem gives for a process: few threads, and the contract of a new thread's start. `publication_ends_run` has none of these premises, and says of an end only its call.
`TOPOLOGY`'s setup can end at any end of its contract (`TopologyInitEnd`) in both.

**Not said.** What `CallEnds.lean` does not say: the first arrivals, 23 for a run that fails, and what follows 118; so a return with status 0, 3 or 19 is not in this text. An input outside `eventsFit`, and one that is not valid. That only one case holds: a place after Prove's return is a place of the caller's code.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput faultStatus)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Orch (Callees Execution)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt)
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (NoneYet OrOff PoolOwn SetupEndOn SetupsEnd TopoOwn Trace)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt)

@[expose] public section

/-- **`cpu::prove`'s call in the execution `r`**: `start` returned at the place `i`, and at `c` the state is `cpu::prove`'s entry with the data `m`, on the `program` that `start` made. `ret`: the call returns to Prove. `known`: all that is known of the state there (`CallKnown`; its first part is `AtProve`). `tables`: the tables of `g`'s powers are built. `buffer`: nobody has written the output's buffer since Prove's entry. -/
structure CallPlace [Host] (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (R M : BitVec 64 → Prop) (t : Option GPowHdr) (x : ProverAsm.Statement.Input) (i c : Nat) (σ : RtState)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) : Prop where
  order : i ≤ c
  started : StartReturned shimRepr b tb x (r i)
  entry : r c = ⟨m, Kraken.label! cpuProveLabel⟩
  ret : retOf m = Host.addrOf (b.k + 75)
  known : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩
  tables : TablesBuilt m.dmem
  buffer : b.SameBuf b.m0 m

/-- **Prove's return after the place `f`**, with an error of status `s`: the return registers, the memory and the process there. -/
def ProveBack [Host] (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (x : ProverAsm.Statement.Input) (s f : Nat) : Prop :=
  ∃ n, f ≤ n ∧ ErrorBack b tb off M t x (r n) ∧ ProverAsm.Statement.status (r n).data = s

/-- **Prove returned at the place `j` before `cpu::prove`'s call**, after `start`'s return. -/
def EarlyAt [Host] (r : Nat → MachineState) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (j : Nat) : Prop :=
  ∃ i, i ≤ j ∧ StartReturned shimRepr b tb x (r i) ∧ EarlyBack (Block := Block) noRun b tb off M x (r j)

/-- **At the place `j` the execution `r` is past the part before `cpu::prove`**: it is at this call, or Prove returned before it. -/
def LeftStart [Host] (r : Nat → MachineState) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (R M : BitVec 64 → Prop) (t : Option GPowHdr) (x : ProverAsm.Statement.Input) (j : Nat) : Prop :=
  (∃ i σ program bl m, CallPlace r b tb off R M t x i j σ program bl m) ∨ EarlyAt r Block b tb off M x j

/-- **Prove's return at the place `j` for a rate that it does not take.** -/
def RateBack [Host] (r : Nat → MachineState) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (x : ProverAsm.Statement.Input) (j : Nat) : Prop :=
  ErrorBack b tb off M t x (r j) ∧ ProverAsm.Statement.status (r j).data = 16 ∨ EarlyAt r Block b tb off M x j

/-- **What one execution `r` of a call of Prove from `b` came to**, by the input `x`. The cases are in the table at the top of the file; each names places of `r` in their order. `Y`: what is known at the build's start (`CallReached`). -/
inductive PublicationEnds [Host] (r : Nat → MachineState) (Block : Type) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (Et Ep : MachineState → Prop) (Ly : MachineData → Nat → Nat → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx)
    (tb : BitVec 64) (off : Nat) (R M : BitVec 64 → Prop) (t : Option GPowHdr) (Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop) (x : ProverAsm.Statement.Input) : Prop
  /-- Prove returned before `cpu::prove`'s call. For a rate that is not taken the model can not tell this return from the one of `rate`. -/
  | early {i n : Nat} (order : i ≤ n) (started : StartReturned shimRepr b tb x (r i)) (back : EarlyBack (Block := Block) noRun b tb off M x (r n))
      (status : ProverAsm.Statement.status (r n).data = 4 ∨ ¬ x.RateOk ∧ ProverAsm.Statement.status (r n).data = 16 ∧ ProverAsm.Statement.OutputWritten (r n).data.dmem b.outp 0 0)
  /-- **The first failed allocation of `r`, before `cpu::prove`'s call**: at or before it `r` is not at that call, and Prove has not returned. -/
  | startup {n : Nat} (stop : AllocAbort (r n)) (first : ∀ j < n, ¬ AllocAbort (r j)) (before : NoneYet (LeftStart r Block b tb off R M t x) n)
  /-- A rate that Prove does not take. -/
  | rate {i c : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (at_ : CallPlace r b tb off R M t x i c σ program bl m) (bad : ¬ x.RateOk) (after : ProveBack r b tb off M t x 16 c)
  /-- A rate that Prove does not take, and **the first failed allocation from the call on, before Prove's return**. -/
  | rateStop {i c n : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (at_ : CallPlace r b tb off R M t x i c σ program bl m) (bad : ¬ x.RateOk) (order : c ≤ n) (stop : AllocAbort (r n))
      (first : ∀ j, c ≤ j → j < n → ¬ AllocAbort (r j)) (before : ∀ j, c ≤ j → j ≤ n → ¬ RateBack r Block b tb off M t x j)
  /-- **`cpu::prove`'s call, and what follows it.** After an error Prove returns with its status. -/
  | called {i c : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (at_ : CallPlace r b tb off R M t x i c σ program bl m) (taken : x.RateOk)
      (ends : CallEnds r Block N Et Ep Et Ly kp ke b tb off (callMem tb M t m.dmem) (ProveBack r b tb off M t x) Y x σ program bl m c)

end

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc kp ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Et Ep : MachineState → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
  {y : WalkState GPow} {es : List Emit}

/-- What the call's place gives of `ProveCall`. -/
theorem CallPlace.call {i c : Nat} (h : CallPlace r b tb off R M t x i c σ program bl m) : ProveCall r b tb off M t x i c σ program bl m :=
  ⟨h.order, h.started, h.entry, h.ret, h.known.1, h.known.2.1, h.known.2.2.1, h.tables⟩

/-- **From `cpu::prove`'s return `f` with an input error to Prove's return.** -/
theorem prove_late_return {So : Nat} {f : MachineState} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (K : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩)
    (hf : CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (callMem tb M t m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m f) :
    Eventually (step1 Host.exe) (fun st ↦ LateStatus (serialExec (Block := Block) program y es) program b.outp st.data ∧ (CallStatus x b.outp st.data → ErrorBack b tb off M t x st)) f := by
  have b1 := B.build
  have b2 := B.once
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain ⟨A, a7, hld, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, -, hfr⟩ := K
  exact (late_from_ret I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
    (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hf (by omega)) hlib'.1 hρ Z hM hup hnew hfr A (publish_start A.pre A.shared a7 hρ L.path) hld a9 hf).mono
      fun _ ⟨_, ret, hst, _, _, _, k3⟩ ↦ ⟨hst, fun hc ↦ ⟨ret.1, ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.2.2.2.2.2, hc, _, _, _, k3, k3.kept.laterCalls I hxo k3.rt.2.1 k3.rt.2.2⟩⟩

/-- **From any return `f` of `cpu::prove`, with a proof or with an error, Prove returns, and then a later call is legal.** `C`: callees for which the return has the model's result; for a proof, those whose
result is a proof. At Prove's return: what the model says of the output (`LateReturn`), the state that a later call needs with the caller's blocks (`LateKept`), and a later call's conditions (`LaterCalls`). -/
theorem prove_return_kept {So : Nat} {f : MachineState} {C : Callees (EntryTypes RunTrace Block)} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (K : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩)
    (hf : f.pc = retOf m ∧ rspOf f.data = rspOf m + 8#64 ∧ CpuSharedRet (publishVocab tb off σ m m.dmem) C b.rt b.S (callMine b.S m) x program x.rho σ (callMem tb M t m.dmem) m f.data) :
    Eventually (step1 Host.exe) (fun st ↦ LateReturn C b tb M t x st ∧ ∃ σe M' t', LateKept b tb off M t σe M' t' st.data ∧ LaterCalls b tb off σe M' t' st.data) f := by
  have b1 := B.build
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain ⟨A, a7, hld, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, -, hfr⟩ := K
  exact (return_from_ret I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
    (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hf (by omega)) hlib'.1
    Z hM hup hnew hfr A ⟨tabled_start (vocab_restart A.shared.shared.1), A.shared.shared.2⟩ hld a9 hf).mono
      fun _ ⟨ret, _, _, _, _, k3⟩ ↦ ⟨ret, _, _, _, k3, k3.kept.laterCalls I hxo k3.rt.2.1 k3.rt.2.2⟩

/-- **The same for the fault `e` of a run that fails.** -/
theorem prove_fault_return {So : Nat} {f : MachineState} {e : ExecError} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (K : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩)
    (hf : CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (callMem tb M t m.dmem) x program e m f) :
    Eventually (step1 Host.exe) (fun st ↦ (ProverAsm.Statement.status st.data = e.fault.code ∧ ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 e.pc) ∧ (CallStatus x b.outp st.data → ErrorBack b tb off M t x st)) f := by
  have b1 := B.build
  have b2 := B.once
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain ⟨A, a7, hld, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, -, hfr⟩ := K
  exact (return_from_ret I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
    (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hf (by omega)) hlib'.1 (C := faultCallees (Block := Block) e)
    Z hM hup hnew hfr A ⟨tabled_start (vocab_restart A.shared.shared.1), A.shared.shared.2⟩ hld a9 hf).mono
      fun _ ⟨ret, ⟨hrate, hbuf, _, _, hw⟩, _, _, _, k3⟩ ↦ ⟨fault_status hρ hrate hbuf hw, fun hc ↦ ⟨ret.1, ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.2.2.2.2.2, hc, _, _, _, k3, k3.kept.laterCalls I hxo k3.rt.2.1 k3.rt.2.2⟩⟩

/-- **One given execution of Prove, for any valid input and any rate**: a case of `PublicationEnds`, or a place in `Refused`.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem publication_ends {Refused : Nat → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry. `hstart`: `start`'s contract on `r`. It allows a refusal.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace r Refused shimRepr b tb x R)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the entry.
    (hN : PoolUninit b.m0.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    PublicationEnds r Block PagesOf Et Ep (LayoutStop r b.rt (execStack b) ke) kp ke b tb off R M t (PoolStartAt r b ke tb off x) x ∨ ∃ k, Refused k := by
  obtain rfl := I.cellEq
  have hbuf : ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) := fun ⟨h1, h2⟩ ↦ (I.hyp.output.2.2.2.2 h1).1 (BitVec.eq_of_toNat_eq h2)
  -- some place is past `start`, or an allocation failed
  have hx : (∃ k, LeftStart r Block b tb off R M t x k ∨ AllocAbort (r k)) ∨ ∃ k, Refused k := by
    refine (entry_on_start (G := fun _ ↦ (∃ k, LeftStart r Block b tb off R M t x k ∨ AllocAbort (r k)) ∨ ∃ k, Refused k) hp L I hr hbase h0 hstart (fun k h ↦ .inr ⟨k, h⟩) (fun i h ↦ .inl ⟨i, .inr h⟩)
      fun s hs _ ↦ .done _ fun i _ hi ↦ ⟨i, Nat.le_refl _, .inl ?_⟩).elim fun _ h ↦ h
    subst hi
    obtain ⟨c, hic, h⟩ := (call_of_started_kept (C₀ := noRun (Block := Block)) hl hp hlk hxo B I hMx hs).along_trace hr hbase rfl
    rcases h with (h | h) | ⟨hpc, σ, program, bl, C, htab, -, -, hsb⟩
    · exact ⟨c, .inl (.inr ⟨i, hic, hs, h⟩)⟩
    · exact ⟨c, .inr h⟩
    have hret := C.ret
    obtain ⟨m, hc⟩ : ∃ m, r c = ⟨m, Kraken.label! cpuProveLabel⟩ := ⟨(r c).data, by rw [← hpc]⟩
    rw [hc] at C htab hret hsb
    exact ⟨c, .inl (.inl ⟨i, σ, program, bl, m, hic, hs, hc, hret, C, htab, hsb⟩)⟩
  refine hx.imp_left fun ⟨n, h⟩ ↦ ?_
  -- the first of these places
  obtain ⟨c, -, -, h, hmin⟩ := first_place (B := fun k ↦ AllocAbort (r k)) (Nat.zero_le n) h
  rcases h with (⟨i, σ, program, bl, m, Q⟩ | ⟨i, hic, hs, h⟩) | ⟨h, hno⟩
  rotate_left
  · exact .early hic hs h (noRun_status hv hrate hbuf h.ret.2.2.2.2.1)
  · exact .startup h (fun j hj ↦ (hmin j (Nat.zero_le _) hj).2) fun j hj hL ↦ (Nat.lt_or_eq_of_le hj).elim (fun hlt ↦ (hmin j (Nat.zero_le _) hlt).1 hL) fun e ↦ hno (e ▸ hL)
  -- `cpu::prove`'s call
  have C := Q.known
  have htab := Q.tables
  have hc := Q.entry
  have A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ program bl m := C.1
  by_cases hρ : x.RateOk
  swap
  · -- a rate that is not taken: the first return or failed allocation
    have done : ∀ {n}, c ≤ n → (RateBack r Block b tb off M t x n ∨ AllocAbort (r n)) → PublicationEnds r Block PagesOf Et Ep (LayoutStop r b.rt (execStack b) ke) kp ke b tb off R M t (PoolStartAt r b ke tb off x) x := fun {n} hcn h ↦ by
      obtain ⟨k, h1, -, h3, h4⟩ := first_place (B := fun k ↦ AllocAbort (r k)) hcn h
      rcases h3 with (h3 | ⟨i, hik, hs, h3⟩) | ⟨h3, h5⟩
      · exact .rate Q hρ ⟨k, h1, h3⟩
      · exact .early hik hs h3 (noRun_status hv hrate hbuf h3.ret.2.2.2.2.1)
      · exact .rateStop Q hρ h1 h3 (fun j hj hlt ↦ (h4 j hj hlt).2) fun j hj hjk hL ↦ (Nat.lt_or_eq_of_le hjk).elim (fun hlt ↦ (h4 j hj hlt).1 hL) fun e ↦ h5 (e ▸ hL)
    obtain ⟨n, hcn, h | h | h⟩ := (rate_of_known (C₀ := noRun (Block := Block)) hl hm hp hke L.path hxo B I hρ (.inr ⟨rfl, σ, program, bl, C⟩)).along_trace hr hbase hc
    · refine done hcn (.inl (.inl ⟨h, ?_⟩))
      cases h.status with
      | rate _ status _ => exact status
      | unwritten rate _ _ _ => exact absurd rate hρ
      | stack rate _ _ _ _ => exact absurd rate hρ
      | fault rate _ _ _ _ => exact absurd rate hρ
      | after rate _ _ _ => exact absurd rate hρ
    · exact done hcn (.inl (.inr ⟨i, Q.order.trans hcn, Q.started, h⟩))
    · exact done hcn (.inr h)
  have b2 := B.once
  have hst : PublishStart b.rt tb off b.S x program bl x.rho σ (callMem tb M t m.dmem) m := publish_start A.pre A.shared C.2.1 hρ L.path
  have hN' : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off := fun hu ↦ hN (Classical.byContradiction fun h ↦ pool_at_call A h hu)
  refine .called Q hρ (call_ends (N := PagesOf) (fun h ↦ h.1) hl hm hke hkp L E B hv hρ hr hbase (fun n _ ↦ h0 ▸ hr.runs (Nat.zero_le n)) A C.2.1 htab hc
    (fun hser ↦ once_run (Sc := Sc) hf hl hm B hge h1 h2 h3 hv A.made hst C.2.2.1 hN' hser) (fun hrun ↦ once_fault (Sc := Sc) hf hl hm B hge h1 h2 h3 hv A.made hst C.2.2.1 hN' hrun)
    (fun {f m1 y es} hser hne hU h ↦ ?_) (fun {f m1 y es ex} hser hread hx hlarge h ↦ ?_) (fun {f pc ft e} hx hal hex h ↦ ?_)
    hrep fun hz h hR hM ↦ poolStart_of_known (runCode hl hm hke) B hr hbase hz h hR hM)
  · obtain ⟨n, hfn, hs, back⟩ := (prove_late_return hl hp L hxo B I hρ C h).along_trace hr hbase rfl
    have h17 := hs.1.elim (·.2) fun h ↦ absurd (Array.toList_eq_nil_iff.1 h.1) hne
    exact ⟨n, hfn, back (.unwritten hρ hU h17 hs.2), h17⟩
  · obtain ⟨n, hfn, hs, back⟩ := (prove_late_return hl hp L hxo B I hρ C h).along_trace hr hbase rfl
    have h18 := hs.1.elim (fun h ↦ absurd (Array.toList_eq_nil_iff.2 hread) h.1) (·.2.2)
    obtain ⟨Rp, hparts⟩ := hrep ex hx
    exact ⟨n, hfn, back (.stack hρ hx (hlarge.proof_none hv A.made hser hx Rp hparts) h18 hs.2), h18⟩
  · obtain ⟨n, hfn, hs, back⟩ := (prove_fault_return (Block := Block) hl hp L hxo B I hρ C h).along_trace hr hbase rfl
    refine ⟨n, hfn, back ?_, hs.1⟩
    by_cases hU : x.ReadsUnwritten
    · exact .after hρ hU (by rw [hs.1]; exact ⟨hal.1, hal.2.1⟩) hs.2
    · obtain ⟨g1, rfl⟩ := hex hU
      exact .fault hρ hx g1 hs.1 hs.2

/-- **`publication_ends` with no premise on the setups**: an end inside a setup is one of `TopologyInitEnd` (`TOPOLOGY`'s) or of `PoolInitEnd` (`POOL`'s), with its call in `r` (`TopoOwn`, `PoolOwn`). The random bytes may be refused, asked for again for ever, or a request may not return.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem publication_ends_run {V : Hrk.Seen} {eno : BitVec 64}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    PublicationEnds r Block PagesOf (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) (LayoutStop r b.rt (execStack b) ke) kp ke b tb off R M t (PoolStartAt r b ke tb off x) x ∨ ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k :=
  publication_ends hf hl hm hp hke hkp L E hlk hxo B hge h1 h2 h3 hrule I hMx hv hrate hr hbase h0 (startOnTrace_calls hl B hT0 hr hbase hL I.image hmask) (fun _ ↦ setupsEnd_run hr hbase B) hrep

/-- **`publication_ends` with the ends of `POOL`'s setup by name** (`SetupEndOn`): a failed allocation, a refused thread, an assertion on a thread's attributes, the used up thread ids, an end of a new thread's start in `W`, or no memory for a destructor's record. `hfew` and `H` have no supplier for a process. `TOPOLOGY`'s setup ends at any end of its contract (`TopologyInitEnd`). -/
theorem publication_ends_known {V : Hrk.Seen} {eno : BitVec 64} {Sp S0 k0 k1 kl St lib : Nat} {At : Attrs} {Ks : PthreadKeys} {W : MachineState → Prop}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- `POOL`'s setup: few threads at each entry of it on `r`, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : ∀ p T, (r p).pc = Kraken.label! poolInitLabel → TopologyAt T (r p).data.dmem → T < threadCap) (hpb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off At Ks St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec b.rt S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    PublicationEnds r Block PagesOf (TopoOwn r b.rt tb) (SetupEndOn kl W b.rt tb off r) (LayoutStop r b.rt (execStack b) ke) kp ke b tb off R M t (PoolStartAt r b ke tb off x) x ∨ ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k :=
  publication_ends hf hl hm hp hke hkp L E hlk hxo B hge h1 h2 h3 ⟨I.hyp.align, I.hyp.df⟩ I hMx hv hrate hr hbase h0 (startOnTrace_calls hl B hT0 hr hbase hL I.image hmask)
    (fun _ ↦ setupsEnd_known hr hbase B hfew hpb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt) hrep

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_return_kept
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_ends_run
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_ends_known
