module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverAsm.Contract.Prove.Handoff.LateReturn
public import ProverAsm.Contract.Prove.Handoff.LatePublish
public import ProverX64V3Clmul.Execute.ExecOnce.CallerAt
public import ProverX64V3Clmul.Execute.ExecOnce.AfterError
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Contract.Prove.ReadyVocab
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import all ProverAsm.Contract.Prove.HoldStarted
import all ProverAsm.Contract.Prove.LoadedImage
import all ProverAsm.Contract.Prove.FirstCall
import ProverAsm.Heavy

/-!
# Prove returns with an input error that `prove_execution` finds (x86-64)

**`prove_late_error`**: from a legal call of `leanvm_prover_prove` with a valid input on which the statement's executor halts (`hex`, with the facts on its replay), each run comes to one of these:

- the start of the build of `prove_execution` (118): the input has no error;
- **Prove's return with status 18**: the stack of the run's layout is too large. The process is in `KeptState`, and the caller's blocks are kept (`LateKept`). So a later call is legal if the
  caller meets `CallerKeeps` and `CallerInput`, as after an early error. The text of this end (`LateReturn`, `LateStatus`) has the model's two statuses, 17 for unconstrained reads and 18. But where the statement's executor halts, the serial run has no
  unwritten read (`serialRun_of_execute`), so 17 cannot occur under these premises. **An input that gives 17 is not covered by this theorem**: `hex` is false for it;
- Prove's return with an error before `cpu::prove`'s call, a failed allocation, or a stop of the pool's or of a segment's setup, or a stop inside `layout_of` (`LateStop`).

So, under these premises, a stack that is too large has no other end than the return, or a stop. The runtime at the return owns only what it owned at the call, what was unmapped there, or the memory that
the calls share (`LateByte`).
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
open ProverX64V3Clmul.Shim (EntryBase RunOk Hyp Ended Reported prove_back_from)
open ProverAsm.Statement (OutRegion)
open ProverX64V3Clmul.Shim.StartK (startWrites keysCell)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

@[expose] public section

/-- **A byte that a call of Prove may take or change beside its objects**: the runtime's at the call, unmapped there, or shared by the calls: the ready state's memory `M`, the image's statics and
`TABLE`, each with the live blocks that have a byte of it. -/
def LateByte [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (M : BitVec 64 → Prop) (t : Option GPowHdr) (q : BitVec 64) : Prop :=
  b.σ₀.own q ∨ (b.m0.dmem.get? q).isNone ∨ HeldMem b.σ₀ (sharedMem tb M t) q

/-- **Prove's return** with what the model says of the callees `C` (`EntryPost`: the status, the length and the fault's `pc`), RSP, the callee-saved registers and the direction flag; the memory is as at
the call but for the output, the call's stack, `LateByte` and the statics that `start` writes. -/
def LateReturn [Host] {Block : Type} (C : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (M : BitVec 64 → Prop) (t : Option GPowHdr)
    (x : ProverAsm.Statement.Input) (st : MachineState) : Prop :=
  st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64 ∧ SavedOff (LateByte b tb M t) b.m0 st.data ∧ st.data.df = false ∧ EntryPost C x b.outp b.buf b.cap st.data ∧
    SameOutside b.m0.dmem st.data.dmem fun a ↦ (OutRegion b.outp b.buf b.cap 1 a ∨ b.Stack a ∨ LateByte b tb M t a) ∨ InRegions (startWrites tb) a

/-- **What Prove reports for an input error of the run `e`** of `program`, at `m`: the status 17 (`status::UNCONSTRAINED_READS`) if the run has unconstrained reads; else 18
(`status::WITNESS_OUT_OF_RANGE`), if the stack of the layout, for the program's length, the memory's length and the six tables' row counts, is more than `maxLogStack`. The output's length and the fault's
`pc` are zero. -/
def LateStatus [Host] {Block : Type} (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)) (program : ProverAsm.Model.Shim.Program) (outp : BitVec 64) (m : MachineData) : Prop :=
  ((e.unconstrainedReads ≠ [] ∧ ProverAsm.Statement.status m = 17) ∨
    (e.unconstrainedReads = [] ∧ LeanVM.Parameters.Whir.maxLogStack < (ProverAsm.Model.Layout.layoutOf program.decoded.prog.length.log2 e.mem.len.log2
        (Vector.ofFn fun i : Fin 6 ↦ (ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace).getD i.val 0)).shape.mu ∧ ProverAsm.Statement.status m = 18)) ∧
  ProverAsm.Statement.OutputWritten m.dmem outp 0 0

/-- **The process at that return**, with the runtime at `σ`, the kept memory `M'` and `TABLE`'s blocks `t'`: the state that a later call finds (`KeptState`); the runtime owns only `LateByte`s; each of
the caller's blocks (live at the call, with no shared byte) is live, off the bytes that the process keeps, and has its bytes but for the output's; each other live block is of `LateByte`s. -/
structure LateKept [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (σ : RtState) (M' : BitVec 64 → Prop) (t' : Option GPowHdr)
    (m : MachineData) : Prop where
  rt : RtAt b.rt σ m.dmem
  own : ∀ q, σ.own q → LateByte b tb M t q
  kept : KeptState σ tb off M' t' m
  blocks : ∀ c ∈ b.σ₀.live, ¬ Meets (sharedMem tb M t) c → c ∈ σ.live ∧ ∀ q, InRange c.1 c.2 q → ¬ KeptByte σ tb M' t' q ∧ ¬ InRegions execOnly.readOnly q ∧
    (¬ InRange b.outp 32 q → ¬ InRange b.buf b.cap q → m.dmem.get? q = b.m0.dmem.get? q)
  new : ∀ c ∈ σ.live, c ∈ b.σ₀.live ∨ ∀ q, InRange c.1 c.2 q → LateByte b tb M t q

open Classical in
/-- The caller's blocks. -/
noncomputable def callerList [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (M : BitVec 64 → Prop) (t : Option GPowHdr) : List HeapBlock :=
  b.σ₀.live.filter fun c ↦ decide (¬ Meets (sharedMem tb M t) c)

/-- **`LateEnd` for any causes `Lc` of a stop in `layout_of`.** **The ends of a call of Prove from `b`** for the input `x`, with `prove_execution` at `cd`:

- `start`: the start of the build of `prove_execution`, with its entry and a state at 69 that a possible run from `b` comes to (`AtBuildStartFrom`): the input has no error;
- `returned`: **Prove's return with an input error that `prove_execution` finds.** `made`, `serial`: the program that `start` made from the input, and its run by the model's executor. `error`: the model's
  `prove_execution` gives unconstrained reads or a stack that is too large for that run. `ret`: the return, with the model's status. `status`: 17 or 18, by the run's reads; where the statement's executor halts the run has no unwritten read, and it is 18. `state`: the process there. `later`: after the caller's own steps
  (`CallerKeeps`) each new call `b'` of this thread is legal, with the premises `ExecOnlyAt` and `hMx` of `prove_published`, if the caller gives its own part (as after an early error);
- `early`: the return with an error that Prove finds before `cpu::prove`'s call, or a failed allocation of `start`;
- `inside`: a failed allocation in `cpu::prove`, or a stop inside the setup of the pool or of a segment;
- `layout`: a stop inside `prove_execution`'s call of `layout_of`, from a state `d` at 69 that a possible run from `b` comes to (`LayoutStopOf Lc`). -/
inductive LateEndOf [Host] (Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds) {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr)
    (x : ProverAsm.Statement.Input) (st : MachineState) : Prop
  | start (at_ : AtBuildStartFrom b tb cd ⟨b.m0, Host.addrOf b.k⟩ st)
  | returned {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {σ : RtState} {M' : BitVec 64 → Prop} {t' : Option GPowHdr}
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es)
      (error : LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩)
      (ret : LateReturn (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) b tb M t x st)
      (status : LateStatus (Block := Block) (serialExec program y es) program b.outp st.data) (state : LateKept b tb off M t σ M' t' st.data)
      (later : ∀ (b' : ProverX64V3Clmul.Shim.Ctx) (x' : ProverAsm.Statement.Input) (R' : BitVec 64 → Prop), b'.rt = b.rt → CallerKeeps b.rt σ tb M' t' st.data b'.σ₀ b'.m0 →
        Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b'.k → CallerInput b' x' R' →
        (∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 R' b'.buf b'.cap b'.m0 q → ¬ KeptByte σ tb M' t' q ∧ ¬ InRegions execOnly.readOnly q) →
        ∃ t'', LegalCall b' x' (InMem R' b'.m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off M' t'' ∧
          ExecOnlyAt b'.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 (InMem R' b'.m0.dmem) b'.buf b'.cap b'.m0 ∧ ∀ q, M' q → ¬ InRegions execOnly.readOnly q)
  | early (end_ : ReturnK C₀ b tb x st ∨ AllocAbort st)
  | inside {σ : RtState} {m : MachineData} (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (stop : AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
  | layout {d : MachineData} (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨d, Host.addrOf (cd + 69)⟩) (stop : LayoutStopOf Lc b.rt (execStack b) cd d st)

/-- **The ends of a call of Prove from `b`** for the input `x`, with `prove_execution` at `cd`:

- `start`: the start of the build of `prove_execution`: the input has no error;
- `returned`: **Prove's return with an input error that `prove_execution` finds.** `made`, `serial`: the program that `start` made from the input, and its run by the model's executor. `error`: the model's
  `prove_execution` gives unconstrained reads or a stack that is too large for that run. `ret`: the return, with the model's status. `status`: 17 or 18, by the run's reads; where the statement's executor halts the run has no unwritten read, and it is 18. `state`: the process there. `later`: after the caller's own steps
  (`CallerKeeps`) each new call `b'` of this thread is legal, with the premises `ExecOnlyAt` and `hMx` of `prove_published`, if the caller gives its own part (as after an early error);
- `early`: the return with an error that Prove finds before `cpu::prove`'s call, or a failed allocation of `start`;
- `inside`: a failed allocation in `cpu::prove`, or a stop inside the setup of the pool or of a segment;
- `layout`: a stop inside `prove_execution`'s call of `layout_of`. -/
inductive LateEnd [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr)
    (x : ProverAsm.Statement.Input) (st : MachineState) : Prop
  | start (at_ : AtBuildStart b tb cd st)
  | returned {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {σ : RtState} {M' : BitVec 64 → Prop} {t' : Option GPowHdr}
      (made : ProverX64V3Clmul.Shim.StartProgram x program) (serial : SerialRun x program m1 y es)
      (error : LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩)
      (ret : LateReturn (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) b tb M t x st)
      (status : LateStatus (Block := Block) (serialExec program y es) program b.outp st.data) (state : LateKept b tb off M t σ M' t' st.data)
      (later : ∀ (b' : ProverX64V3Clmul.Shim.Ctx) (x' : ProverAsm.Statement.Input) (R' : BitVec 64 → Prop), b'.rt = b.rt → CallerKeeps b.rt σ tb M' t' st.data b'.σ₀ b'.m0 →
        Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b'.k → CallerInput b' x' R' →
        (∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 R' b'.buf b'.cap b'.m0 q → ¬ KeptByte σ tb M' t' q ∧ ¬ InRegions execOnly.readOnly q) →
        ∃ t'', LegalCall b' x' (InMem R' b'.m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off M' t'' ∧
          ExecOnlyAt b'.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b'.S) 1 (InMem R' b'.m0.dmem) b'.buf b'.cap b'.m0 ∧ ∀ q, M' q → ¬ InRegions execOnly.readOnly q)
  | early (end_ : ReturnK C₀ b tb x st ∨ AllocAbort st)
  | inside {σ : RtState} {m : MachineData} (called : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩)
      (stop : AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
  | layout {d : MachineData} (stop : LayoutStopIn b.rt (execStack b) cd d st)

/-- `LateEndOf` gives `LateEnd`. -/
theorem LateEndOf.main [Host] {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {off cd S : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr}
    {x : ProverAsm.Statement.Input} {st : MachineState} (h : LateEndOf ProverAsm.Contract.Prove.EntryImage.LayoutCause C₀ b tb off cd S M t x st) :
    LateEnd C₀ b tb off cd S M t x st := by
  cases h with
  | start at_ => exact .start at_.start
  | returned made serial error ret status state later => exact .returned made serial error ret status state later
  | early end_ => exact .early end_
  | inside called stop => exact .inside called stop
  | layout _ stop => exact .layout stop

end

public section

/-- `cpu::prove`'s bytes for the one run, for a rate that it takes. -/
theorem late_bytes {Block : Type} (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (prog : LeanIsaProgram) (input : PublicInput)
    (program : ProverAsm.Model.Shim.Program) (hints : (EntryTypes RunTrace Block).Hints) {ρ : Nat} (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    ProverAsm.Model.End.proveBytes (lateCallees e ks) prog input program hints ρ = proveExecBytes (lateCallees e ks) prog input program e ks ρ := by
  unfold ProverAsm.Model.End.proveBytes proveExecBytes ProverAsm.Model.Orch.prove
  have he : (lateCallees e ks).executeWith program hints (input.word0, input.word1) = (.ok e, ks) := rfl
  simp only [ite_eq_right (not_not.2 hρ), he]
  cases ProverAsm.Model.Orch.proveExecution (lateCallees e ks) program e ks (input.word0, input.word1) ρ <;> rfl

/-- **The status by number**, from the writes of the run `r`. `hrate`, `hbuf`: the rate and the buffer pass Prove's checks. -/
theorem late_status [Host] {Block : Type} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {x : ProverAsm.Statement.Input}
    {c : ProverX64V3Clmul.Shim.Ctx} {r : ProverX64V3Clmul.Shim.Run} {m : MachineData} (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hrate : x.rho < 2 ^ 32) (hbuf : ¬ (c.cap ≠ 0 ∧ c.buf.toNat = 0))
    (h : LateResult (lateCallees e ks) x r.program e ks) (hR : Reported (r.W (lateCallees e ks) c x) c.outp m) : LateStatus e r.program c.outp m := by
  obtain ⟨err, h1, h2⟩ := h
  unfold Reported ProverX64V3Clmul.Shim.Run.W ProverAsm.Model.End.entryWrites at hR
  simp only [ite_eq_right (Nat.not_le.2 hrate), late_bytes e ks _ _ _ _ hρ, h1, ProverAsm.Model.Shim.proveWrites, ite_eq_right hbuf] at hR
  rcases h2 with ⟨h, rfl⟩ | ⟨h, hlt, rfl⟩
  · exact ⟨.inl ⟨h, hR.1⟩, hR.2⟩
  · exact ⟨.inr ⟨h, hlt, hR.1⟩, hR.2⟩

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {t : Option GPowHdr}
  {σ' σ : RtState} {m1 m' mc : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {q : BitVec 64}

/-- A block is one of the caller's exactly if it is live at the entry and has no byte of the shared memory. -/
theorem mem_callerList {c : HeapBlock} : c ∈ callerList b tb M t ↔ c ∈ b.σ₀.live ∧ ¬ Meets (sharedMem tb M t) c := by
  classical
  simp [callerList]

/-- The shared memory at the call is that of the restarted entry. -/
theorem held_up (hM : withTables M mc.dmem = withTables M d) (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live)
    (h : HeldMem σ (sharedMem tb (withTables M mc.dmem) t) q) : HeldMem (σ'.without L) (sharedMem tb (withTables M d) t) q := by
  rw [hM] at h
  exact h.imp_right fun ⟨c, hc, hm, hq⟩ ↦ ⟨c, hup c hc hm, hm, hq⟩

/-- A byte that is fresh at the restarted entry, or shared there, is a `LateByte`. -/
theorem late_byte [CallShape] (Z : Restarted callRepr b tb cell off x R M t σ' m1 m' L d)
    (h : (b.restart d (σ'.without L)).Fresh q ∨ HeldMem (σ'.without L) (sharedMem tb (withTables M d) t) q) : LateByte b tb M t q := by
  have block : ∀ {c}, c ∈ (σ'.without L).live → Meets (sharedMem tb (withTables M d) t) c → InRange c.1 c.2 q → LateByte b tb M t q := fun {c} hc hm hq ↦ by
    rcases Z.step.new c hc with h0 | hn
    · exact .inr (.inr (.inr ⟨c, h0, Classical.byContradiction fun hn ↦ Z.blocks c h0 hn hm, hq⟩))
    · exact (hn q hq).imp_right .inl
  rcases h with h | (((h | ⟨c, hc, hq⟩) | h) | h) | ⟨c, hc, hm, hq⟩
  · refine Classical.byContradiction fun hx ↦ ?_
    obtain ⟨h1, h2⟩ := not_or.1 hx
    obtain ⟨h3, h4⟩ := Z.step.keep q (Option.isSome_iff_ne_none.2 fun h ↦ h2 (.inl (Option.isNone_iff_eq_none.2 h))) h1
    exact h.elim h4 fun h ↦ isNone_not_some h h3
  · exact .inr (.inr (.inl (.inl (.inl h))))
  · exact block (gPow_live Z.ready.tables hc) ⟨q, .inl (.inl (.inr ⟨c, hc, hq⟩)), hq⟩ hq
  · exact .inr (.inr (.inl (.inl (.inr h))))
  · exact .inr (.inr (.inl (.inr h)))
  · exact block hc hm hq

/-- **The shared memory at the call is off what Prove's code uses.** -/
theorem lent_ok [CallShape] (Z : Restarted callRepr b tb cell off x R M t σ' m1 m' L d) (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hM : withTables M mc.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live)
    (A : AtProve b tb cell off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl mc) :
    LentOk (b.restart d (σ'.without L)) R (HeldMem σ (sharedMem tb (withTables M mc.dmem) t)) := by
  have hV := readyVocab_entry Z.image Z.ready Z.safe Z.mapped Z.step.apart Z.base.got hcw
  have no : ∀ {q}, HeldMem σ (sharedMem tb (withTables M mc.dmem) t) q → ¬ CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q := fun h ↦ Z.apart _ (held_up hM hup h)
  have ro : ∀ {q}, HeldMem σ (sharedMem tb (withTables M mc.dmem) t) q → ∀ r ∈ proveImageAll.fixed, ¬ InRange r.1 r.2 q := fun h r hr hx ↦ A.shared.off _ (.inr h) ⟨r, hr, hx⟩
  exact {
    objs := fun o ho q hq hF ↦ by
      simp only [ProverX64V3Clmul.Shim.Ctx.objs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · exact no hF (.inr (.inr (.inr (stack_call.mp hq))))
      · obtain ⟨i, hi, rfl⟩ := range_offset hq
        exact no hF (.inl (inp_area Z.base hi).1)
      · exact no hF (.inr (.inl hq))
      · obtain ⟨j, hj, e⟩ := List.mem_map.mp entry_jump
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have h := ro hF _ (jump_fixed hj)
        rw [e1, e2] at h
        exact h hq
      · exact no hF (.inr (.inr (.inl (by rw [Nat.one_mul]; exact hq))))
    hjt := fun q hq hF ↦ ro hF _ (startRo_fixed (b.hjt, 64) (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))) hq
    areas := fun p hp hF ↦ no hF (.inl hp)
    got := fun l hl i hi hF ↦ by
      rcases hF with h | ⟨c, hc, -, hq⟩
      · exact ((readyVocab tb cell off b.σ₀ b.m0).Sh.off A.shared.shared.1 _ h).2.2 l hl i hi (inRange_self (by decide))
      · exact A.pre.1.2.2.2.2.1.2.1 c hc l hl i hi hq
    mem := fun q hF ↦ by
      rcases held_up hM hup hF with h | ⟨c, hc, -, hq⟩
      · have h := (readyVocab tb cell off (σ'.without L) { b.m0 with dmem := d }).Sh.off hV q h
        exact ⟨h.1, h.2.1⟩
      · obtain ⟨i, hi, rfl⟩ := range_offset hq
        exact ⟨(Z.step.apart.2.2 c hc).1 i hi, Z.step.apart.1 c hc i hi⟩ }

/-- **Prove's return at the entry itself**, from the one at the entry that sees the shared memory. -/
theorem late_end {Block : Type} {r : ProverX64V3Clmul.Shim.Run} {C : Callees (EntryTypes RunTrace Block)} {N : HeapBlock → Prop} {st : MachineState}
    (I : LegalCall b x R tb cell off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0)
    (Z : Restarted shimRepr b tb cell off x R M t σ' m1 m' L d) (hM : withTables M mc.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live)
    (A : AtProve b tb cell off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl mc)
    (hl : ExecLoaded (fun p ↦ callMine b.S mc p ∨ HeldMem σ (sharedMem tb (withTables M mc.dmem) t) p) σ mc tb off)
    (hN : ∀ c, N c → c ∈ b.σ₀.live ∨ ∀ q, InRange c.1 c.2 q → LateByte b tb M t q)
    (hE : Ended C ((b.restart d (σ'.without L)).lent (lentRt b.rt (publishVocab tb off σ mc mc.dmem).Sh (outKept σ mc (sharedMem tb (withTables M mc.dmem) t)) (SrcByte σ mc) N
      (callerList b tb M t) mc.dmem) (HeldMem σ (sharedMem tb (withTables M mc.dmem) t)) (callerList b tb M t)) x r st) :
    LateReturn C b tb M t x st ∧ ∃ σe M' t', LateKept b tb off M t σe M' t' st.data := by
  obtain rfl := I.cellEq
  have O := lent_ok Z rfl hM hup A
  have hla0 := I.hyp.rt.2.2.1
  have hLl : ∀ c ∈ callerList b tb M t, c ∈ (σ'.without L).live := fun c hc ↦ Z.step.live c (mem_callerList.1 hc).1
  have hLF : ∀ c ∈ callerList b tb M t, ∀ q, InRange c.1 c.2 q → ¬ HeldMem σ (sharedMem tb (withTables M mc.dmem) t) q := fun c hc q hq hF ↦
    free_off Z.step.apart (hLl c hc) (Z.blocks c (mem_callerList.1 hc).1 (mem_callerList.1 hc).2) hq (held_up hM hup hF)
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨s, hn⟩, -⟩ := hE
  obtain ⟨r, H, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := lent_end hn Z.step.apart hLl hLF
  have late : ∀ {q}, (b.restart d (σ'.without L)).Fresh q ∨ HeldMem σ (sharedMem tb (withTables M mc.dmem) t) q → LateByte b tb M t q := fun h ↦
    late_byte Z (h.imp_right (held_up hM hup))
  -- a byte of the program that the call does not use is as at the restart
  have same : ∀ {q}, (d.get? q).isSome → ¬ (σ'.without L).own q → ¬ OutRegion b.outp b.buf b.cap 1 q → ¬ b.Stack q → ¬ HeldMem σ (sharedMem tb (withTables M mc.dmem) t) q →
      st.data.dmem.get? q = d.get? q := fun g1 g2 g3 g4 g5 ↦ h6 _ (by
    rintro (h | h | (h | h) | h)
    · exact g3 h
    · exact g4 h
    · exact g2 h
    · exact g5 h
    · exact isNone_not_some h g1)
  have out32 : ∀ {q}, OutRegion b.outp b.buf b.cap 1 q → InRange b.outp 32 q ∨ InRange b.buf b.cap q := fun h ↦ h.imp (fun h ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset h
    rw [ProverAsm.Statement.at', ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (show 16 + i < 32 by omega)) fun h ↦ by simpa using h
  have stk : ∀ {q}, b.Stack q → scratchRet b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S) q := fun h ↦ Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  have callb : ∀ {q}, ¬ CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q → ¬ OutRegion b.outp b.buf b.cap 1 q ∧ ¬ b.Stack q := fun hn ↦
    ⟨fun h ↦ hn ((out32 h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl (by rwa [Nat.one_mul])))), fun h ↦ hn (.inr (.inr (.inr (stk h))))⟩
  -- the fixed bytes of the image, and the executor's read-only objects
  obtain ⟨hX1, hXs⟩ := (ObjectsAt.extra hxo).restart Z.step
  have roE : ∀ {q}, InRegions execOnly.readOnly q → InRegions execImage.fixed q := fun ⟨r, hr, hx⟩ ↦ ⟨r, by
    simp only [execImage, Image.fixed, Image.readOnly, Image.loaderWords, Image.add, ProverAsm.Statement.tableRegions, List.map_append, List.mem_append] at hr ⊢
    tauto, hx⟩
  have fixed : ∀ {q}, InRegions proveImageAll.fixed q ∨ InRegions execOnly.readOnly q → (d.get? q).isSome ∧ d.get? q = b.m0.dmem.get? q ∧ ¬ (σ'.without L).own q ∧
      (¬ OutRegion b.outp b.buf b.cap 1 q ∧ ¬ b.Stack q) ∧ ¬ HeldMem σ (sharedMem tb (withTables M mc.dmem) t) q ∧ ¬ SrcByte σ mc q := fun {q} hq ↦ by
    rcases hq with ⟨r', hr, hx⟩ | hq
    · obtain ⟨g1, g2⟩ := Z.image.held.held r' (List.mem_append_left _ hr)
      obtain ⟨g3, g4⟩ := I.image.held.held r' (List.mem_append_left _ hr)
      obtain ⟨g5, g6⟩ := A.shared.image.held.held r' (List.mem_append_left _ hr)
      refine ⟨BarFix.mapped g1 hx, Z.step.same q (BarFix.mapped g3 hx) (g4 q hx).1 fun hw ↦ (writes_facts I.image hw).2.2.2.1 ⟨r', hr, hx⟩, (g2 q hx).1, callb (g2 q hx).2.2,
        fun h ↦ A.shared.off q (.inr h) ⟨r', hr, hx⟩, ?_⟩
      rintro (h | h | ⟨c, hc, h⟩)
      · exact (g6 q hx).1 h
      · exact isNone_not_some h (BarFix.mapped g5 hx)
      · exact (g6 q hx).2.1 c hc h
    · have g := hl.off q (roE hq)
      exact ⟨hX1.mapped q hq, hXs q hq, (hX1.off q hq).1, callb (hX1.off q hq).2.2, fun h ↦ g (.inr (.inr (.inr (.inr h)))), fun h ↦ g h.heap⟩
  have fsame : ∀ {q}, InRegions proveImageAll.fixed q ∨ InRegions execOnly.readOnly q → st.data.dmem.get? q = d.get? q := fun hq ↦
    let ⟨g1, _, g3, g4, g5, _⟩ := fixed hq
    same g1 g3 g4.1 g4.2 g5
  -- they are none of the runtime's, nor shared, nor in a live block
  have foff : ∀ {q}, InRegions proveImageAll.fixed q ∨ InRegions execOnly.readOnly q → ¬ (r.own q ∨ HeldMem r H q) := fun hq h ↦ by
    obtain ⟨g1, -, g3, -, g5, -⟩ := fixed hq
    rcases k7 _ h with (h | h) | h
    · exact g3 h
    · exact isNone_not_some h g1
    · exact g5 h
  have flive : ∀ {q}, InRegions proveImageAll.fixed q ∨ InRegions execOnly.readOnly q → ∀ c ∈ r.live, ¬ InRange c.1 c.2 q := fun hq c hc hx ↦ (fixed hq).2.2.2.2.2 (k5.live c hc _ hx)
  -- the ready state at the return
  have hR : (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σ mc).Sh.At r st.data.dmem H := k4.1
  obtain ⟨M2, t2, hv, hH⟩ := vocab_iff.1 hR
  have inH : ∀ {q}, (M2 q ∨ StatByte tb q) ∨ TableMem t2 q → H q := fun h ↦ (hH _).2 h
  have scr := A.shared.image.loader.scratch
  have image : ∀ r' ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb, ∀ q, InRange r'.1 r'.2 q →
      (st.data.dmem.get? q).isSome ∧ ¬ r.own q ∧ ∀ c ∈ r.live, ¬ InRange c.1 c.2 q := fun r' hr q hx ↦ by
    by_cases hf : r' ∈ proveImageAll.fixed
    · have hq : InRegions proveImageAll.fixed q ∨ InRegions execOnly.readOnly q := .inl ⟨r', hf, hx⟩
      exact ⟨by rw [fsame hq]; exact (fixed hq).1, fun h ↦ foff hq (.inl h), flive hq⟩
    have hw : InRegions (proveImageAll.writable ++ proveImageAll.cells tb) q := ⟨r', by
      simp only [List.mem_append] at hr ⊢
      tauto, hx⟩
    have hh := (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σ mc).Sh.off hR q (image_shared scr hR hw)
    refine ⟨hh.1, hh.2.1, fun c hc hin ↦ ?_⟩
    have g : (mc.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ∀ c ∈ σ.live, ¬ InRange c.1 c.2 q := by
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨g5, g6⟩ := A.shared.image.held.held r' hr
        exact ⟨BarFix.mapped g5 hx, (g6 q hx).1, (g6 q hx).2.1⟩
      · obtain ⟨g5, g6⟩ := A.shared.image.held.cells r' hr
        exact ⟨BarFix.mapped g5 hx, (g6 q hx).1, (g6 q hx).2.1⟩
    rcases k5.live c hc _ hin with h | h | ⟨a, ha, h⟩
    · exact g.2.1 h
    · exact isNone_not_some h g.1
    · exact g.2.2 a ha h
  have himg : ∀ r' ∈ imageList tb, ∀ q, InRange r'.1 r'.2 q → ∀ c ∈ r.live, ¬ InRange c.1 c.2 q := fun r' hr q hx ↦ (image r' hr q hx).2.2
  have hkey : ∀ q, OwnThread tb (tb + addrOf workerIdDtpoffLabel) off q → ¬ InRange (keysCell tb) 24 q := fun q hq hk ↦
    own_off_written I.image scr hq ⟨(keysCell tb, 24), by simp [startWrites, ProverX64V3Clmul.Shim.StartK.keysRegions], hk⟩
  have ready := hv.ready.trim (A.shared.image.imageLink hpath) scr himg (hv.ready.workersOff fun q hq hx ↦ hv.apart q (.inl hq) (.inl hx)) hkey
  have nM : ∀ {q}, M2 q → ¬ (InRegions proveImageAll.fixed q ∨ InRegions execOnly.readOnly q) := fun hq hf ↦ foff hf (.inr (.inl (inH (.inl (.inl hq)))))
  have hK : KeptState r tb off (fun q ↦ (M2 q ∧ ¬ InRegions proveImageAll.writable q) ∧ ¬ InRange (keysCell tb) 24 q) t2 st.data := {
    ready := ready
    safe := fun p hp ↦ ⟨(hv.off p (.inl hp.1.1)).2.1, (hv.off p (.inl hp.1.1)).2.2, fun ⟨r', hr, hx⟩ ↦ (List.mem_append.1 hr).elim (fun hr ↦ nM hp.1.1 (.inl ⟨r', hr, hx⟩))
      fun hr ↦ hp.1.2 ⟨r', hr, hx⟩⟩
    map := fun p hp ↦ (hv.off p (.inl hp.1.1)).1
    image := fun r' hr ↦ ⟨fun i hi ↦ (image r' hr _ (inRange_offset hi)).1, fun q hx ↦ (image r' hr q hx).2⟩
    hole := k6
    file := Z.image.file.of_same fun r' hr q hq ↦ fsame (.inl ⟨r', hr, hq⟩)
    loader := Z.image.loader.of_same fun r' hr q hq ↦ fsame (.inl ⟨r', hr, hq⟩)
    execFile := hxo.file.of_same fun r' hr q hq ↦ by
      have h : InRegions execOnly.readOnly q := ⟨r', by
        simpa only [Image.fixed, Image.loaderWords, execOnly_objects.got, execOnly_objects.weak, execOnly_objects.tls, List.map_nil, List.append_nil] using hr, hq⟩
      exact (fsame (.inr h)).trans (hXs q h)
    table := hv.table
    tableApart := fun p hp ↦ hv.apart p (.inl hp.1.1)
    keys := fun p hp ↦ hp.2
    objects := ⟨fun q hq hX ↦ nM hq.1.1 (.inr hX), fun q hq hX ↦ by
      rcases hq with hq | hq | ⟨c, hc, hq⟩
      · exact foff (.inr hX) (.inl hq)
      · rw [fsame (.inr hX)] at hq
        exact isNone_not_some hq (fixed (.inr hX)).1
      · exact flive (.inr hX) c hc hq⟩ }
  refine ⟨⟨h1.trans ?_, h2, ⟨h3.1, fun q hq hm ↦ ?_⟩, h4, h5, fun q hq ↦ ?_⟩, r, _, t2, ⟨k1, k2, k3⟩, fun q hq ↦ late (k7 q (.inl hq)), hK, fun c hc hn ↦ ?_, fun c hc ↦ ?_⟩
  · show retOf { b.m0 with dmem := d } = retOf b.m0
    refine ProverAsm.Runtime.LibcWitness.retOf_congr rfl fun q hq ↦ ?_
    refine Z.at_.entry _ (.inl (ProverX64V3Clmul.Shim.stack_of_frame I.hyp.toEntryBase (o := ProverX64V3Clmul.Shim.frameSize) (n := 8) (by omega) ?_))
    rwa [show b.base + BitVec.ofNat 64 ProverX64V3Clmul.Shim.frameSize = rspOf b.m0 by unfold ProverX64V3Clmul.Shim.Ctx.base; exact BitVec.sub_add_cancel _ _]
  · obtain ⟨g1, g2⟩ := Z.step.keep q hm fun h ↦ hq (.inl h)
    exact h3.2 q (fun h ↦ hq (late (h.imp_left .inl))) g1
  · have hU : ¬ (b.m0.dmem.get? q).isNone := fun h ↦ hq (.inl (.inr (.inr (.inr (.inl h)))))
    have hm : (b.m0.dmem.get? q).isSome := Option.isSome_iff_ne_none.2 fun h ↦ hU (Option.isNone_iff_eq_none.2 h)
    have ho : ¬ b.σ₀.own q := fun h ↦ hq (.inl (.inr (.inr (.inl h))))
    obtain ⟨g1, g2⟩ := Z.step.keep q hm ho
    exact (same g1 g2 (fun h ↦ hq (.inl (.inl h))) (fun h ↦ hq (.inl (.inr (.inl h)))) fun h ↦ hq (.inl (.inr (.inr (late (.inr h)))))).trans
      (Z.step.same q hm ho fun h ↦ hq (.inr h))
  · have hcl := mem_callerList.2 ⟨hc, hn⟩
    obtain ⟨g1, g2⟩ := k8 c hcl
    have hno : ¬ Meets (fun p ↦ ((M2 p ∧ ¬ InRegions proveImageAll.writable p) ∧ ¬ InRange (keysCell tb) 24 p) ∨ TableMem t2 p) c := fun ⟨p, hp, hx⟩ ↦
      g2 ⟨p, inH (hp.imp (fun h ↦ .inl h.1.1) id), hx⟩
    refine ⟨g1, fun q hq ↦ ⟨hK.off_block k2 g1 hno q hq, fun hX ↦ flive (.inr hX) c g1 hq, fun hq1 hq2 ↦ ?_⟩⟩
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    have g3 := (hla0.2.2 c hc).1 i hi
    have g4 := hla0.1 c hc i hi
    obtain ⟨g5, g6⟩ := Z.step.keep _ g3 g4
    refine (same g5 g6 (fun h ↦ (out32 h).elim hq1 hq2) (fun h ↦ ?_) (hLF c hcl _ hq)).trans (Z.step.same _ g3 g4 fun h ↦ writes_live I.image h c hc hq)
    exact Fragment.not_apart (hla0.2.2 c hc).2.1 (I.hyp.noWrap _ ProverX64V3Clmul.Shim.objs_stack) hq (stack_call.mpr (stk h)) (I.live c hc)
  · rcases k9 c hc with h | h
    · exact hN c h
    · exact .inr fun q hq ↦ late (h q hq)

/-- **A fact `Q` that the shared memory's state gives** holds at Prove's return, of the memory there. -/
theorem late_end_fact {Block : Type} {Sh : Shared} {Q : DataMem → Prop} (hQ : ∀ {r d H}, Sh.At r d H → Q d) {r : ProverX64V3Clmul.Shim.Run} {C : Callees (EntryTypes RunTrace Block)} {N : HeapBlock → Prop} {st : MachineState}
    (Z : Restarted shimRepr b tb cell off x R M t σ' m1 m' L d) (hM : withTables M mc.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live)
    (hE : Ended C ((b.restart d (σ'.without L)).lent (lentRt b.rt Sh (outKept σ mc (sharedMem tb (withTables M mc.dmem) t)) (SrcByte σ mc) N
      (callerList b tb M t) mc.dmem) (HeldMem σ (sharedMem tb (withTables M mc.dmem) t)) (callerList b tb M t)) x r st) :
    Q st.data.dmem := by
  have hLl : ∀ c ∈ callerList b tb M t, c ∈ (σ'.without L).live := fun c hc ↦ Z.step.live c (mem_callerList.1 hc).1
  have hLF : ∀ c ∈ callerList b tb M t, ∀ q, InRange c.1 c.2 q → ¬ HeldMem σ (sharedMem tb (withTables M mc.dmem) t) q := fun c hc q hq hF ↦
    free_off Z.step.apart (hLl c hc) (Z.blocks c (mem_callerList.1 hc).1 (mem_callerList.1 hc).2) hq (held_up hM hup hF)
  obtain ⟨-, ⟨s, hn⟩, -⟩ := hE
  obtain ⟨r, H, -, -, -, k4, -⟩ := lent_end hn Z.step.apart hLl hLF
  exact hQ k4

/-- **`POOL` set up at the start of a shared memory's vocabulary is set up in each of its states.** -/
theorem pool_kept {σs σ : RtState} {ms : MachineData} {w d : DataMem} {H : BitVec 64 → Prop} (h : (publishVocab tb off σs ms w).Sh.At σ d H) (hu : ¬ PoolUninit ms.dmem) : ¬ PoolUninit d := by
  have hR : (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σs ms).Sh.At σ d H := h.1
  obtain ⟨_, _, hv, -⟩ := vocab_iff.1 hR
  exact (hv.thr.2 hu).2

/-- `POOL` set up at the call of Prove is set up at `cpu::prove`'s call. -/
theorem pool_at_call {Hm : DataMem → BitVec 64 → Prop} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl mc) (hu : ¬ PoolUninit b.m0.dmem) : ¬ PoolUninit mc.dmem := by
  obtain ⟨_, _, hv, -⟩ := vocab_iff.1 A.shared.shared.1
  exact (hv.thr.2 hu).2

end

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`return_from_ret_fact`, and a buffer that is too small for the proof is as at Prove's entry**, if it is so at the call of `cpu::prove`. **From a return `f` of `cpu::prove` to Prove's return**, with a proof or with an error, for any callees `C`. `st`: the call. At the return Prove has written what the model gives (`Reported`), and the process
is in `LateKept`: the state that a later call needs, the caller's blocks kept, and no other block that is not of `LateByte`s. `Q`: a fact of the memory there, which `cpu::prove`'s return gives of the shared memory (`hV`). -/
theorem return_from_ret_kept {st f : MachineState} {σ σ' : RtState} {m1 m' : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {C : Callees (EntryTypes RunTrace Block)} {V' : ExecVocab} {Q : DataMem → Prop} {Sf : Nat}
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hfree : FreeSpec b.rt b.S) (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt, FreeSpec rt Sf → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S) (hmc : MemcpySpec b.rt b.S)
    (Z : Restarted shimRepr b tb (tb + addrOf workerIdDtpoffLabel) off x R M t σ' m1 m' L d) (hM : withTables M st.data.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live) (hnew : NewOrOld (b.restart d (σ'.without L)) σ.live)
    (hfr : CallFrame shimRepr (b.restart d (σ'.without L)) x σ program bl st)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data)
    (hsh : SharedAt (publishVocab tb off σ st.data st.data.dmem) b.S σ (sharedMem tb (withTables M st.data.dmem) t) [(reg st.data .rdi, 296), (reg st.data .rsi, 216), (reg st.data .r8, 48)] st.data)
    (hl : ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (sharedMem tb (withTables M st.data.dmem) t) p) σ st.data tb off)
    (hcb : EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data)
    (hV : ∀ {r d H}, V'.Sh.At r d H → (publishVocab tb off σ st.data st.data.dmem).Sh.At r d H ∧ Q d)
    (hcpu : f.pc = retOf st.data ∧ rspOf f.data = rspOf st.data + 8#64 ∧
      CpuSharedRet V' C b.rt b.S (callMine b.S st.data) x program x.rho σ (sharedMem tb (withTables M st.data.dmem) t) st.data f.data) :
    Eventually (step1 Host.exe) (fun st' ↦ LateReturn C b tb M t x st' ∧
      (x.rho < 2 ^ 32 ∧ ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) ∧ ∃ r : ProverX64V3Clmul.Shim.Run, r.program = program ∧ Reported (r.W C b x) b.outp st'.data ∧
        ∀ bs, (r.W C b x).bytes = some bs → NativeRustcX64.BytesAt st'.data.dmem b.buf bs) ∧ (∃ σe M' t', LateKept b tb off M t σe M' t' st'.data) ∧ Q st'.data.dmem ∧ (
      (∀ a, InRange b.buf b.cap a → st.data.dmem.get? a = b.m0.dmem.get? a) → ∀ bs, ProverAsm.Model.End.proveBytes C x.prog x.input program program.decoded.witness x.rho = .ok bs → b.cap < bs.length →
        ∀ a, InRange b.buf b.cap a → st'.data.dmem.get? a = b.m0.dmem.get? a)) f := by
  have O := lent_ok Z rfl hM hup A
  have hLl : ∀ c ∈ callerList b tb M t, c ∈ (σ'.without L).live := fun c hc ↦ Z.step.live c (mem_callerList.1 hc).1
  have late : ∀ {q}, (b.restart d (σ'.without L)).Fresh q ∨ HeldMem σ (sharedMem tb (withTables M st.data.dmem) t) q → LateByte b tb M t q := fun h ↦
    late_byte Z (h.imp_right (held_up hM hup))
  obtain ⟨r, g, s, rfl, rfl, hr, hA, hgw, hrate, hbuf, houtp, hm, hpc, hn, ht⟩ := hfr
  have hAt : (publishVocab tb off σ st.data st.data.dmem).Sh.At σ st.data.dmem (sharedMem tb (withTables M st.data.dmem) t) := hsh.1
  have hoff := fun p hp ↦ (publishVocab tb off σ st.data st.data.dmem).Sh.off hAt p hp
  have hx0 : Fixed (outKept σ st.data (sharedMem tb (withTables M st.data.dmem) t)) (SrcByte σ st.data) σ st.data.dmem :=
    ⟨fun p hp ↦ ⟨(hoff p hp.1).1, (hoff p hp.1).2.1, (hoff p hp.1).2.2, hp.2⟩, fun c hc _ hin ↦ .inr (.inr ⟨c, hc, hin⟩)⟩
  have hv := rtPre_view A.pre.1 hAt hx0 fun p hp ↦ (hsh.2 p (hp.elim id fun hp ↦ .inl hp.1)).1
  have hu := A.shared.hole
  -- the caller's blocks, and where each live block comes from
  have hL : ∀ c ∈ callerList b tb M t, c ∈ σ.live ∧ ¬ Meets (sharedMem tb (withTables M st.data.dmem) t) c := fun c hc ↦
    let ⟨h1, h2⟩ := mem_callerList.1 hc; ⟨(hcb c h1).1, (hcb c h1).2.1 h2⟩
  have hN : ∀ c ∈ σ.live, c ∈ b.σ₀.live ∨ ∀ q, InRange c.1 c.2 q → LateByte b tb M t q := fun c hc ↦ by
    rcases hnew c hc with h | h
    · exact (Z.step.new c h).imp_right fun h q hq ↦ (h q hq).imp_right .inl
    · refine .inr fun q hq ↦ ?_
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact late (.inl (h i hi))
  have hown : ∀ q, σ.own q → (b.restart d (σ'.without L)).Fresh q := hn.2.2.2
  have hkept := hA.kept.trans (hm.kept_ro hA.wf)
  have hn' := rtNow_lent (b := b.restart d (σ'.without L)) (F := HeldMem σ (sharedMem tb (withTables M st.data.dmem) t)) (L := callerList b tb M t)
    (N := fun c ↦ c ∈ b.σ₀.live ∨ ∀ q, InRange c.1 c.2 q → LateByte b tb M t q) hv hu (fun c hc ↦ mem_view.2 (hL c hc)) (fun c hc ↦ hN c (mem_view.1 hc).1)
    (fun q hq ↦ .inr (Z.hole q hq)) fun q hq ↦ hq.elim (fun h ↦ .inl (hown q h)) fun h ↦ .inr (h.elim id fun h ↦ .inl h.1)
  have hH : Hyp shimRepr ((b.restart d (σ'.without L)).lent (lentRt b.rt V'.Sh (outKept σ st.data (sharedMem tb (withTables M st.data.dmem) t)) (SrcByte σ st.data)
      (fun c ↦ c ∈ b.σ₀.live ∨ ∀ q, InRange c.1 c.2 q → LateByte b tb M t q) (callerList b tb M t) st.data.dmem) (HeldMem σ (sharedMem tb (withTables M st.data.dmem) t)) (callerList b tb M t)) x R r :=
    ⟨lent_base Z.base O hLl, runOk_lent hr, hp, free_lent hfree, hdrop _ (free_lent hfree'), memcpy_lent hmc⟩
  obtain ⟨a1, a2, σ2, H2, a3, a4, a5, a6, a7, a9⟩ := hcpu
  -- the buffer: `start` and `cpu::prove` leave it as it is
  have hbyte : ∀ a, InRange b.buf b.cap a → CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 a := fun a ha ↦ .inr (.inr (.inl (by rwa [Nat.one_mul])))
  have hsteady : ∀ a, InRange b.buf b.cap a → (b.restart d (σ'.without L)).Steady a := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (Z.base.noWrap (b.buf, b.cap) (by simp [ProverX64V3Clmul.Shim.Ctx.objs, ProverX64V3Clmul.Shim.Ctx.restart])) ha
    exact ProverX64V3Clmul.Shim.steady_buf' Z.base hj
  have hentry : ∀ a, InRange b.buf b.cap a → d.get? a = b.m0.dmem.get? a := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (I.hyp.noWrap (b.buf, b.cap) (by simp [ProverX64V3Clmul.Shim.Ctx.objs])) ha
    have hs := ProverX64V3Clmul.Shim.steady_buf' I.hyp.toEntryBase hj
    refine Z.step.same _ hs.1 hs.2.1 fun ⟨o, ho, hx⟩ ↦ ?_
    rcases List.mem_append.mp (startWrites_image o ho) with ho | ho
    · exact ((I.image.held.held o (List.mem_append_right _ ho)).2 _ hx).2.2 (hbyte _ ha)
    · exact ((I.image.held.cells o ho).2 _ hx).2.2 (hbyte _ ha)
  obtain ⟨hrsp, hrdi⟩ := ProverX64V3Clmul.Shim.callProve_regs hA hm
  have hcall : ∀ a, InRange b.buf b.cap a → f.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ by
    have hs := hsteady a ha
    have hfr := (ProverX64V3Clmul.Shim.buf_apart Z.base ha).1
    refine a3.2.2.2.1 a fun h ↦ ?_
    rcases h with h | h | (h | h) | h
    · exact hs.calm.1 (hown a h)
    · refine hs.2.2.1 ?_
      unfold scratch at h
      rwa [hrsp] at h
    · refine hfr ?_
      have h1 := ProverX64V3Clmul.Shim.EntryBase.rsp Z.base
      have h2 := ProverX64V3Clmul.Shim.Ctx.base_toNat Z.base
      have h3 : ProverX64V3Clmul.Shim.frameSize = 912 := rfl
      rw [hrdi] at h
      have h4 : ((b.restart d (σ'.without L)).base + BitVec.ofNat 64 48).toNat = (b.restart d (σ'.without L)).base.toNat + 48 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      rw [NativeRustcX64.Sym.inRange_iff (by omega), h4] at h
      rw [NativeRustcX64.Sym.inRange_iff (by omega)]
      omega
    · exact Z.apart _ (held_up hM hup h) (hbyte a ha)
    · exact isNone_not_some h (hkept.getRt hs.2.1 hs.1)
  refine (ProverX64V3Clmul.Shim.prove_back_from_at (C := C) (E := fun st' ↦ Ended C _ x r st' ∧ ((∀ a, InRange b.buf b.cap a → st.data.dmem.get? a = b.m0.dmem.get? a) → ∀ bs, ProverAsm.Model.End.proveBytes C x.prog x.input r.program r.program.decoded.witness x.rho = .ok bs → b.cap < bs.length →
        ∀ a, InRange b.buf b.cap a → st'.data.dmem.get? a = b.m0.dmem.get? a)) hH (at_lent Z.base O hA) hgw hrate hbuf houtp hm hpc hn' ⟨ht.1, fun l hl ↦ ?_⟩ (fun g dp rb hA' ↦ ?_)
    ⟨a1, a2, post_lent_at a9 hv hu (a7.holeUnmapped hu) (fun q hq ↦ ?_) (fun c hc ↦ mem_view.2 (hL c hc)) (fun c hc ↦ mem_view.2 (a5 c (hL c hc).1 (hL c hc).2)) fun c hc ↦ ?_⟩).mono fun st' ⟨h, hshort⟩ ↦
        have ⟨e1, e2⟩ := late_end I hxo hpath Z hM hup A hl (fun _ h ↦ h) (ended_weaken (fun h ↦ (hV h).1) h)
        ⟨e1, ⟨hrate, hbuf, r, rfl, h.2.2⟩, e2, late_end_fact (fun h ↦ (hV h).2) Z hM hup h, hshort⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ht.2 l hl
    refine ⟨?_, fun i hi ↦ (h2 i hi).imp_left .inl, h3, h4⟩
    rw [holeSet_live]
    refine mem_view.2 ⟨h1, fun ⟨p, hp, hx⟩ ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    obtain ⟨g1, g2⟩ := O.mem _ (.inl hp)
    exact (h2 i hi).elim g2 fun h ↦ isNone_not_some h g1
  · by_cases hB : ∀ a, InRange b.buf b.cap a → st.data.dmem.get? a = b.m0.dmem.get? a
    · exact (ProverX64V3Clmul.Shim.post_kept hH hA' fun a ha ↦ ((hcall a ha).trans (hB a ha)).trans (hentry a ha).symm).mono
        fun _ ⟨h1, h2⟩ ↦ ⟨h1, fun _ bs e l a ha ↦ (h2 bs e l a ha).trans (hentry a ha)⟩
    · exact (ProverX64V3Clmul.Shim.post_ended hH hA').mono fun _ h1 ↦ ⟨h1, fun h ↦ absurd h hB⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := id A.pre
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact (h11 (reg st.data .rdi, 296) (by simp)).1 i hi
  · obtain ⟨hc, hcm⟩ := mem_view.1 hc
    by_cases h0 : c ∈ σ.live
    · exact hN c h0
    refine .inr fun q hq ↦ ?_
    rcases a7.live c hc q hq with h | h | ⟨a, ha, h⟩
    · exact late (.inl (hown q h))
    · refine late (.inl (Classical.byContradiction fun hx ↦ ?_))
      obtain ⟨g1, g2⟩ := not_or.1 hx
      exact isNone_not_some h (hkept.off q g1 (Option.isSome_iff_ne_none.2 fun h ↦ g2 (Option.isNone_iff_eq_none.2 h)))
    · by_cases hma : Meets (sharedMem tb (withTables M st.data.dmem) t) a
      · exact late (.inr (.inr ⟨a, ha, hma, h⟩))
      · exact absurd (liveApart_eq a3.2.2.1 (a5 a ha hma).1 hc h hq ▸ ha) h0

/-- **From a return `f` of `cpu::prove` to Prove's return**, with a proof or with an error, for any callees `C`. `st`: the call. At the return Prove has written what the model gives (`Reported`), and the process
is in `LateKept`: the state that a later call needs, the caller's blocks kept, and no other block that is not of `LateByte`s. `Q`: a fact of the memory there, which `cpu::prove`'s return gives of the shared memory (`hV`). -/
theorem return_from_ret_fact {st f : MachineState} {σ σ' : RtState} {m1 m' : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {C : Callees (EntryTypes RunTrace Block)} {V' : ExecVocab} {Q : DataMem → Prop} {Sf : Nat}
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hfree : FreeSpec b.rt b.S) (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt, FreeSpec rt Sf → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S) (hmc : MemcpySpec b.rt b.S)
    (Z : Restarted shimRepr b tb (tb + addrOf workerIdDtpoffLabel) off x R M t σ' m1 m' L d) (hM : withTables M st.data.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live) (hnew : NewOrOld (b.restart d (σ'.without L)) σ.live)
    (hfr : CallFrame shimRepr (b.restart d (σ'.without L)) x σ program bl st)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data)
    (hsh : SharedAt (publishVocab tb off σ st.data st.data.dmem) b.S σ (sharedMem tb (withTables M st.data.dmem) t) [(reg st.data .rdi, 296), (reg st.data .rsi, 216), (reg st.data .r8, 48)] st.data)
    (hl : ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (sharedMem tb (withTables M st.data.dmem) t) p) σ st.data tb off)
    (hcb : EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data)
    (hV : ∀ {r d H}, V'.Sh.At r d H → (publishVocab tb off σ st.data st.data.dmem).Sh.At r d H ∧ Q d)
    (hcpu : f.pc = retOf st.data ∧ rspOf f.data = rspOf st.data + 8#64 ∧
      CpuSharedRet V' C b.rt b.S (callMine b.S st.data) x program x.rho σ (sharedMem tb (withTables M st.data.dmem) t) st.data f.data) :
    Eventually (step1 Host.exe) (fun st' ↦ LateReturn C b tb M t x st' ∧
      (x.rho < 2 ^ 32 ∧ ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) ∧ ∃ r : ProverX64V3Clmul.Shim.Run, r.program = program ∧ Reported (r.W C b x) b.outp st'.data) ∧ (∃ σe M' t', LateKept b tb off M t σe M' t' st'.data) ∧ Q st'.data.dmem) f :=
  (return_from_ret_kept I hxo hpath hp hfree hfree' hdrop hmc Z hM hup hnew hfr A hsh hl hcb hV hcpu).mono fun _ ⟨a1, ⟨a2, a3, r, a4, a5, _⟩, a6, a7, _⟩ ↦ ⟨a1, ⟨a2, a3, r, a4, a5⟩, a6, a7⟩

/-- **From a return `f` of `cpu::prove` to Prove's return**, with a proof or with an error, for any callees `C`. `st`: the call. At the return Prove has written what the model gives (`Reported`), and the
process is in `LateKept`. -/
theorem return_from_ret {st f : MachineState} {σ σ' : RtState} {m1 m' : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {C : Callees (EntryTypes RunTrace Block)} {Sf : Nat}
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hfree : FreeSpec b.rt b.S) (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt, FreeSpec rt Sf → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S) (hmc : MemcpySpec b.rt b.S)
    (Z : Restarted shimRepr b tb (tb + addrOf workerIdDtpoffLabel) off x R M t σ' m1 m' L d) (hM : withTables M st.data.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live) (hnew : NewOrOld (b.restart d (σ'.without L)) σ.live)
    (hfr : CallFrame shimRepr (b.restart d (σ'.without L)) x σ program bl st)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data)
    (hsh : SharedAt (publishVocab tb off σ st.data st.data.dmem) b.S σ (sharedMem tb (withTables M st.data.dmem) t) [(reg st.data .rdi, 296), (reg st.data .rsi, 216), (reg st.data .r8, 48)] st.data)
    (hl : ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (sharedMem tb (withTables M st.data.dmem) t) p) σ st.data tb off)
    (hcb : EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data)
    (hcpu : f.pc = retOf st.data ∧ rspOf f.data = rspOf st.data + 8#64 ∧
      CpuSharedRet (publishVocab tb off σ st.data st.data.dmem) C b.rt b.S (callMine b.S st.data) x program x.rho σ (sharedMem tb (withTables M st.data.dmem) t) st.data f.data) :
    Eventually (step1 Host.exe) (fun st' ↦ LateReturn C b tb M t x st' ∧
      (x.rho < 2 ^ 32 ∧ ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) ∧ ∃ r : ProverX64V3Clmul.Shim.Run, r.program = program ∧ Reported (r.W C b x) b.outp st'.data) ∧ ∃ σe M' t', LateKept b tb off M t σe M' t' st'.data) f :=
  (return_from_ret_fact (Q := fun _ ↦ True) I hxo hpath hp hfree hfree' hdrop hmc Z hM hup hnew hfr A hsh hl hcb (fun h ↦ ⟨h, trivial⟩) hcpu).mono fun _ ⟨a1, a2, a3, _⟩ ↦ ⟨a1, a2, a3⟩

/-- **`return_from_call` with a fact `Q` of the memory at Prove's return** (`return_from_ret_fact`). -/
theorem return_from_call_fact {st : MachineState} {G : MachineState → Prop} {σ σ' : RtState} {m1 m' : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {C : Callees (EntryTypes RunTrace Block)} {V' : ExecVocab} {Q : DataMem → Prop} {Sf : Nat}
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hfree : FreeSpec b.rt b.S) (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt, FreeSpec rt Sf → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S) (hmc : MemcpySpec b.rt b.S)
    (Z : Restarted shimRepr b tb (tb + addrOf workerIdDtpoffLabel) off x R M t σ' m1 m' L d) (hM : withTables M st.data.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live) (hnew : NewOrOld (b.restart d (σ'.without L)) σ.live)
    (hfr : CallFrame shimRepr (b.restart d (σ'.without L)) x σ program bl st)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data)
    (hsh : SharedAt (publishVocab tb off σ st.data st.data.dmem) b.S σ (sharedMem tb (withTables M st.data.dmem) t) [(reg st.data .rdi, 296), (reg st.data .rsi, 216), (reg st.data .r8, 48)] st.data)
    (hl : ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (sharedMem tb (withTables M st.data.dmem) t) p) σ st.data tb off)
    (hcb : EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data)
    (hV : ∀ {r d H}, V'.Sh.At r d H → (publishVocab tb off σ st.data st.data.dmem).Sh.At r d H ∧ Q d)
    (hcpu : Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
      CpuSharedRet V' C b.rt b.S (callMine b.S st.data) x program x.rho σ (sharedMem tb (withTables M st.data.dmem) t) st.data st'.data) ∨ G st') st) :
    Eventually (step1 Host.exe) (fun st' ↦ (LateReturn C b tb M t x st' ∧
      (x.rho < 2 ^ 32 ∧ ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) ∧ ∃ r : ProverX64V3Clmul.Shim.Run, r.program = program ∧ Reported (r.W C b x) b.outp st'.data) ∧ (∃ σe M' t', LateKept b tb off M t σe M' t' st'.data) ∧ Q st'.data.dmem) ∨ G st') st :=
  hcpu.bind fun _ h ↦ h.elim (fun h ↦ (return_from_ret_fact I hxo hpath hp hfree hfree' hdrop hmc Z hM hup hnew hfr A hsh hl hcb hV h).mono fun _ ↦ .inl) fun h ↦ .done _ (.inr h)

/-- **From `cpu::prove`'s call to Prove's return**, or to another end `G` of the call, with a proof or with an error, for any callees `C`. `hcpu`: the one call. At the return Prove has
written what the model gives (`Reported`), and the process is in `LateKept`. The proofs for an error of `prove_execution`, for a fault, and for a rate that is not taken are this one. -/
theorem return_from_call {st : MachineState} {G : MachineState → Prop} {σ σ' : RtState} {m1 m' : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {C : Callees (EntryTypes RunTrace Block)} {Sf : Nat}
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hfree : FreeSpec b.rt b.S) (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt, FreeSpec rt Sf → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S) (hmc : MemcpySpec b.rt b.S)
    (Z : Restarted shimRepr b tb (tb + addrOf workerIdDtpoffLabel) off x R M t σ' m1 m' L d) (hM : withTables M st.data.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live) (hnew : NewOrOld (b.restart d (σ'.without L)) σ.live)
    (hfr : CallFrame shimRepr (b.restart d (σ'.without L)) x σ program bl st)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data)
    (hsh : SharedAt (publishVocab tb off σ st.data st.data.dmem) b.S σ (sharedMem tb (withTables M st.data.dmem) t) [(reg st.data .rdi, 296), (reg st.data .rsi, 216), (reg st.data .r8, 48)] st.data)
    (hl : ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (sharedMem tb (withTables M st.data.dmem) t) p) σ st.data tb off)
    (hcb : EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data)
    (hcpu : Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
      CpuSharedRet (publishVocab tb off σ st.data st.data.dmem) C b.rt b.S (callMine b.S st.data) x program x.rho σ (sharedMem tb (withTables M st.data.dmem) t) st.data st'.data) ∨ G st') st) :
    Eventually (step1 Host.exe) (fun st' ↦ (LateReturn C b tb M t x st' ∧
      (x.rho < 2 ^ 32 ∧ ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) ∧ ∃ r : ProverX64V3Clmul.Shim.Run, r.program = program ∧ Reported (r.W C b x) b.outp st'.data) ∧ ∃ σe M' t', LateKept b tb off M t σe M' t' st'.data) ∨ G st') st :=
  hcpu.bind fun _ h ↦ h.elim (fun h ↦ (return_from_ret I hxo hpath hp hfree hfree' hdrop hmc Z hM hup hnew hfr A hsh hl hcb h).mono fun _ ↦ .inl) fun h ↦ .done _ (.inr h)

/-- **`late_from_ret` with a fact `Q` of the memory at Prove's return** (`return_from_ret_fact`). -/
theorem late_from_ret_fact {st f : MachineState} {σ σ' : RtState} {m1 m' : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {V' : ExecVocab} {Q : DataMem → Prop} {Sf : Nat}
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hfree : FreeSpec b.rt b.S) (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt, FreeSpec rt Sf → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S) (hmc : MemcpySpec b.rt b.S)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (Z : Restarted shimRepr b tb (tb + addrOf workerIdDtpoffLabel) off x R M t σ' m1 m' L d) (hM : withTables M st.data.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live) (hnew : NewOrOld (b.restart d (σ'.without L)) σ.live)
    (hfr : CallFrame shimRepr (b.restart d (σ'.without L)) x σ program bl st)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data)
    (hs : PublishStart b.rt tb off b.S x program bl x.rho σ (sharedMem tb (withTables M st.data.dmem) t) st.data)
    (hl : ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (sharedMem tb (withTables M st.data.dmem) t) p) σ st.data tb off)
    (hcb : EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data)
    (hV : ∀ {r d H}, V'.Sh.At r d H → (publishVocab tb off σ st.data st.data.dmem).Sh.At r d H ∧ Q d)
    (hcpu : CpuLateReturn V' b.rt b.S σ (sharedMem tb (withTables M st.data.dmem) t) x program e ks st.data f) :
    Eventually (step1 Host.exe) (fun st' ↦ LateResult (lateCallees e ks) x program e ks ∧ LateReturn (lateCallees e ks) b tb M t x st' ∧
      LateStatus e program b.outp st'.data ∧ (∃ σe M' t', LateKept b tb off M t σe M' t' st'.data) ∧ Q st'.data.dmem) f := by
  have hres := hcpu.2.2.2
  refine (return_from_ret_fact I hxo hpath hp hfree hfree' hdrop hmc Z hM hup hnew hfr A ⟨tabled_start hs.shared.1, hs.shared.2⟩ hl hcb hV ⟨hcpu.1, hcpu.2.1, hcpu.2.2.1⟩).mono
    fun _ ⟨e1, ⟨hrate, hbuf, r, hr, hw⟩, e2⟩ ↦ ?_
  subst hr
  exact ⟨hres, e1, late_status hρ hrate hbuf hres hw, e2⟩

/-- **From a return `f` of `cpu::prove` with an input error to Prove's return.** `st`: the call. -/
theorem late_from_ret {st f : MachineState} {σ σ' : RtState} {m1 m' : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {Sf : Nat}
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hfree : FreeSpec b.rt b.S) (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt, FreeSpec rt Sf → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S) (hmc : MemcpySpec b.rt b.S)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (Z : Restarted shimRepr b tb (tb + addrOf workerIdDtpoffLabel) off x R M t σ' m1 m' L d) (hM : withTables M st.data.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live) (hnew : NewOrOld (b.restart d (σ'.without L)) σ.live)
    (hfr : CallFrame shimRepr (b.restart d (σ'.without L)) x σ program bl st)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data)
    (hs : PublishStart b.rt tb off b.S x program bl x.rho σ (sharedMem tb (withTables M st.data.dmem) t) st.data)
    (hl : ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (sharedMem tb (withTables M st.data.dmem) t) p) σ st.data tb off)
    (hcb : EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data)
    (hcpu : CpuLateReturn (publishVocab tb off σ st.data st.data.dmem) b.rt b.S σ (sharedMem tb (withTables M st.data.dmem) t) x program e ks st.data f) :
    Eventually (step1 Host.exe) (fun st' ↦ LateResult (lateCallees e ks) x program e ks ∧ LateReturn (lateCallees e ks) b tb M t x st' ∧
      LateStatus e program b.outp st'.data ∧ ∃ σe M' t', LateKept b tb off M t σe M' t' st'.data) f :=
  (late_from_ret_fact (Q := fun _ ↦ True) I hxo hpath hp hfree hfree' hdrop hmc hρ Z hM hup hnew hfr A hs hl hcb (fun h ↦ ⟨h, trivial⟩) hcpu).mono fun _ ⟨a1, a2, a3, a4, _⟩ ↦ ⟨a1, a2, a3, a4⟩

/-- **`late_from_call` with a fact `Q` of the memory at Prove's return** (`late_from_ret_fact`). -/
theorem late_from_call_fact {st : MachineState} {G : MachineState → Prop} {σ σ' : RtState} {m1 m' : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {V' : ExecVocab} {Q : DataMem → Prop} {Sf : Nat}
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hfree : FreeSpec b.rt b.S) (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt, FreeSpec rt Sf → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S) (hmc : MemcpySpec b.rt b.S)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (Z : Restarted shimRepr b tb (tb + addrOf workerIdDtpoffLabel) off x R M t σ' m1 m' L d) (hM : withTables M st.data.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live) (hnew : NewOrOld (b.restart d (σ'.without L)) σ.live)
    (hfr : CallFrame shimRepr (b.restart d (σ'.without L)) x σ program bl st)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data)
    (hs : PublishStart b.rt tb off b.S x program bl x.rho σ (sharedMem tb (withTables M st.data.dmem) t) st.data)
    (hl : ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (sharedMem tb (withTables M st.data.dmem) t) p) σ st.data tb off)
    (hcb : EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data)
    (hV : ∀ {r d H}, V'.Sh.At r d H → (publishVocab tb off σ st.data st.data.dmem).Sh.At r d H ∧ Q d)
    (hcpu : Eventually (step1 Host.exe) (fun st' ↦ CpuLateReturn V' b.rt b.S σ (sharedMem tb (withTables M st.data.dmem) t) x program e ks st.data st' ∨ G st') st) :
    Eventually (step1 Host.exe) (fun st' ↦ (LateResult (lateCallees e ks) x program e ks ∧ LateReturn (lateCallees e ks) b tb M t x st' ∧
      LateStatus e program b.outp st'.data ∧ (∃ σe M' t', LateKept b tb off M t σe M' t' st'.data) ∧ Q st'.data.dmem) ∨ G st') st :=
  hcpu.bind fun _ h ↦ h.elim (fun h ↦ (late_from_ret_fact I hxo hpath hp hfree hfree' hdrop hmc hρ Z hM hup hnew hfr A hs hl hcb hV h).mono fun _ ↦ .inl) fun h ↦ .done _ (.inr h)

/-- **From `cpu::prove`'s call to Prove's return with an input error**, or to another end `G` of the call. `hcpu`: the one call. -/
theorem late_from_call {st : MachineState} {G : MachineState → Prop} {σ σ' : RtState} {m1 m' : MachineData} {L : List HeapBlock} {d : DataMem} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {Sf : Nat}
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hfree : FreeSpec b.rt b.S) (hfree' : FreeSpec b.rt Sf) (hdrop : ∀ rt, FreeSpec rt Sf → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S) (hmc : MemcpySpec b.rt b.S)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (Z : Restarted shimRepr b tb (tb + addrOf workerIdDtpoffLabel) off x R M t σ' m1 m' L d) (hM : withTables M st.data.dmem = withTables M d)
    (hup : ∀ c ∈ σ.live, Meets (sharedMem tb (withTables M d) t) c → c ∈ (σ'.without L).live) (hnew : NewOrOld (b.restart d (σ'.without L)) σ.live)
    (hfr : CallFrame shimRepr (b.restart d (σ'.without L)) x σ program bl st)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data)
    (hs : PublishStart b.rt tb off b.S x program bl x.rho σ (sharedMem tb (withTables M st.data.dmem) t) st.data)
    (hl : ExecLoaded (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (sharedMem tb (withTables M st.data.dmem) t) p) σ st.data tb off)
    (hcb : EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data)
    (hcpu : Eventually (step1 Host.exe) (fun st' ↦ CpuLateReturn (publishVocab tb off σ st.data st.data.dmem) b.rt b.S σ (sharedMem tb (withTables M st.data.dmem) t) x program e ks st.data st' ∨ G st') st) :
    Eventually (step1 Host.exe) (fun st' ↦ (LateResult (lateCallees e ks) x program e ks ∧ LateReturn (lateCallees e ks) b tb M t x st' ∧
      LateStatus e program b.outp st'.data ∧ ∃ σe M' t', LateKept b tb off M t σe M' t' st'.data) ∨ G st') st :=
  hcpu.bind fun _ h ↦ h.elim (fun h ↦ (late_from_ret I hxo hpath hp hfree hfree' hdrop hmc hρ Z hM hup hnew hfr A hs hl hcb h).mono fun _ ↦ .inl) fun h ↦ .done _ (.inr h)

/-- **`prove_late_error` for any causes `Lc` of a stop in `layout_of`, where `start` may also stop in `E'`**. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_late_error_causes_or {E' : MachineState → Prop}
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ LateEndOf Lc C₀ b tb off cd S M t x st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ := by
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
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  -- to `cpu::prove`'s entry
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (prove_to_cpu_call (S := fun st ↦ AllocAbort st ∨ E' st) (C := C₀)
    (G := fun PR' _ ↦ PR' = shimRepr) (X := InRegions execOnly.readOnly) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart hp
    hstart L.path
    I.keys I.inputMapped (fun _ _ _ _ _ _ ↦ ⟨shimRepr, hdrop, rfl, fun _ _ h ↦ h⟩) I.live hlib'.2.2.2.2.2.2.2.2.1)).bind fun st ⟨h, hr⟩ ↦ ?_
  rcases h with ⟨hpc, PR', σ, program, bl, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, -, hfr⟩ | h | h | h
  rotate_left
  · exact .done _ (.inl (.early (.inl h)))
  · exact .done _ (.inl (.early (.inr h)))
  · exact .done _ (.inr h)
  subst a0
  refine Eventually.mono (?_ : Eventually (step1 Host.exe) (LateEndOf Lc C₀ b tb off cd S M t x) st) fun _ h ↦ .inl h
  have A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun d ↦ sharedMem tb (withTables M d) t) x σ program bl st.data := ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩
  have hs := publish_start a2 a3 a7 hρ L.path
  have hld := ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = _ := hpc
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have once := once_inside_of (W := StopFrom b tb off) (G := fun st ↦ AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)
    (fun _ h ↦ h.elim (fun h ↦ .inl (.stop (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1))) fun h ↦ h.elim (·.ends) fun h ↦ .inl (.stop (joinStop_ok.1 _ h.1)))
    (once_tied (Block := Block) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩)
  have hcpu := publish_late_error_causes hLc K.front L E B hcp hcw A hs once hlib.1 (by omega) fun P hP C hC ↦ runsProg_of_serial hv A.made hser hex Rp hparts hP (hC _ _ _)
  have hret := late_from_call I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
    (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hf (by omega)) hlib'.1 hρ Z hM hup hnew hfr A hs hld a9
    (hcpu.mono fun _ h ↦ (or_left_comm.1 h))
  refine (untie (G := fun st ↦ (AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ∧
      InOnceOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedRepr Block) b.rt (S + segRunFrame + frameSize) x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (sharedMem tb (withTables M m.dmem) t) p) σ m ⟨b.m0, Host.addrOf b.k⟩ st) (P := LateEndOf Lc C₀ b tb off cd S M t x)
    hr (hret.mono fun _ h ↦ ?_)).mono fun _ hx ↦ hx.1.elim (fun h ↦ .inside hr h.1) id
  rcases h with ⟨k1, k2, k4, σe, M', t', k3⟩ | h | h | h
  · refine .inr (.returned A.made hser k1 k2 k4 k3 fun b' x' R' hrt k hp' C hobj ↦ ?_)
    obtain ⟨t'', hK', hs⟩ := k3.kept.keep k3.rt.2.1 k3.rt.2.2 k
    exact ⟨t'', I.later hK' hp' (C.toProve (hrt ▸ k.rt) k.hole) fun q hq hx ↦ (hobj q hq).1 (hs q hx), hK'.execOnlyAt hxo fun q hq ↦ (hobj q (hq.imp_left And.left)).2, hK'.mem_off⟩
  · exact .inr (.start (h.1.after hr))
  · exact .inr (let ⟨_, h1, h⟩ := h; .layout (hr.trans h1) h)
  · exact .inl h

/-- **`prove_late_error`, where `start` may also stop in `E'`**. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem prove_late_error_or {E' : MachineState → Prop}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E'`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ LateEnd C₀ b tb off cd S M t x st ∨ E' st) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_late_error_causes_or ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts).mono fun _ ↦ Or.imp_left LateEndOf.main

/-- **`prove_late_error` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_late_error_causes
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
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
    Eventually (step1 Host.exe) (LateEndOf Lc C₀ b tb off cd S M t x) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_late_error_causes_or (E' := fun _ ↦ False) hLc hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m h hm ↦ (hstart m h hm).mono fun _ ↦ Or.imp_right .inl) hex Rp hparts).mono fun _ h ↦ h.resolve_right id

/-- **Each legal call of Prove with a valid input on which the statement's executor halts comes to the build, or to an end of `LateEnd`**: a stack that is too large is reported by Prove's return with
status 18, and a later call is legal on the conditions of `later`. The premises are those of `prove_caller_kept`. One of them is `hex`, so the run has no unwritten read: an input that gives status 17 does not have these premises. -/
theorem prove_late_error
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
    Eventually (step1 Host.exe) (LateEnd C₀ b tb off cd S M t x) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_late_error_or (E' := fun _ ↦ False) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m h hm ↦ (hstart m h hm).mono fun _ ↦ Or.imp_right .inl) hex Rp hparts).mono fun _ h ↦ h.resolve_right id

/-- **The status by number**, to compare with `cpu::prove_execution` and `status` of the Rust: at each end of `prove_late_error`, Prove has returned for the program that `start` made and its run `y`, `es`
by the model's executor, with 17 if a read of the run was never written, and with 18 if each was and the stack is too large, and with no length and no `pc` (`prove_late_error` has these ends only for inputs on which
the statement's executor halts, and there each read was written, so of the two only 18 occurs); or the end is the build's start, an earlier
return, or a stop. -/
theorem LateEnd.status {st : MachineState} (h : LateEnd (Block := Block) C₀ b tb off cd S M t x st) :
    (st.pc = retOf b.m0 ∧ ∃ program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ ProverAsm.Statement.OutputWritten st.data.dmem b.outp 0 0 ∧
      (((serialExec (Block := Block) program y es).unconstrainedReads ≠ [] ∧ ProverAsm.Statement.status st.data = 17) ∨
        ((serialExec (Block := Block) program y es).unconstrainedReads = [] ∧ LeanVM.Parameters.Whir.maxLogStack < (ProverAsm.Model.Layout.layoutOf program.decoded.prog.length.log2
            (serialExec (Block := Block) program y es).mem.len.log2 (Vector.ofFn fun i : Fin 6 ↦ (ProverX64V3Clmul.Shim.ProveExec.rowCounts (serialExec (Block := Block) program y es).trace).getD i.val 0)).shape.mu ∧
          ProverAsm.Statement.status st.data = 18))) ∨
    AtBuildStart b tb cd st ∨ (ReturnK C₀ b tb x st ∨ AllocAbort st) ∨
    (∃ σ m, AllocAbort st ∨ SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ∨
    ∃ d, LayoutStopIn b.rt (execStack b) cd d st := by
  cases h with
  | start h => exact .inr (.inl h)
  | returned made serial _ ret status _ _ => exact .inl ⟨ret.1, _, _, _, _, made, serial, status.2, status.1⟩
  | early h => exact .inr (.inr (.inl h))
  | inside _ h => exact .inr (.inr (.inr (.inl ⟨_, _, h⟩)))
  | layout h => exact .inr (.inr (.inr (.inr ⟨_, h⟩)))

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.lent_ok
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.late_end
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.return_from_ret_fact
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.late_from_call
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.late_status
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.return_from_call
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_late_error
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_late_error_causes
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_late_error_causes_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_late_error_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.LateEnd.status
