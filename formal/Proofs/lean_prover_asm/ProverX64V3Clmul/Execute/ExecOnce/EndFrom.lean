module

public import ProverX64V3Clmul.Execute.ExecOnce.CallPublication
public import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
public import ProverAsm.Contract.Prove.Handoff.LatePublish
public import ProverAsm.Contract.Prove.Handoff.StartOnLeg
public import ProverX64V3Clmul.Execute.ExecOnce.RunsProgOf
import ProverAsm.Contract.Prove.Handoff.EntryBack
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Model.Bus.Leaves.Arith
import ProverAsm.Heavy

/-!
# What one given execution comes to from `prove_execution`'s entry (x86-64)

`r` is an execution with `prove_execution`'s entry at its place `q`, with the run `y`, `es` of the program in `P` pages. **`end_from_entry`**: `r` comes to an end (`EndFrom`), one of

- `built`: 69, then 118 with the build's arguments; the stack fits;
- `large`: 69, 112 with the range error, `prove_execution`'s return, `cpu::prove`'s return with status 18;
- `unwritten`: `prove_execution`'s return, `cpu::prove`'s return with status 17;

or to a failed allocation in the call of `layout_of` that it makes after 69 (`LayoutStop`). That an end comes first is not said here: the users take the first place (`first_place`). The two users are `call_ends_from` (from `cpu::prove`'s call) and `after_23` (from directive 23).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Along Own OnTo69 OnTo118 Passed StopInCall along_seg callEnds_named Trace)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headPre_of headRepr_run)

@[expose] public section

/-- **The build's precondition at the state `m`** (118), for the statement's execution of the input and the steps of its replay, in the runtime state `σB`, with the public input at `pi`, the kept blocks `hold` and the arguments `a`. -/
def BuildKnown [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (σB : RtState) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) : Prop :=
  ∃ (ex : LeanVM.Semantics.Execution x.prog) (Rp : ReplayFacts x.prog x.input ex), x.execution = .ok ex ∧ Handoff.Entry b.rt (execStack b + 8) σB tb off x pi ex.memory Rp.steps hold a m ∧ BuildRest (execStack b + 8) σB tb off a m ∧ ProgramPowersAt σB m.dmem

/-- **69 of `prove_execution` at the place `d`**, after its entry at `q`, with the run `y`, `es` in the blocks `ebl`, `kbl`; each read of it was written, and the statement's executor halts. `σL`, `HL`: the runtime and the shared memory there. -/
structure EntryAt69 [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (m : MachineData) (q d : Nat) (y : WalkState GPow) (es : List Emit) (P : Nat) (ebl kbl : List HeapBlock) (σL : RtState) (HL : BitVec 64 → Prop) : Prop where
  order : q ≤ d
  read : y.1.unwrittenReads = #[]
  halts : ∃ ex, x.execution = .ok ex
  pc : (r d).pc = Host.addrOf (ke + 69)
  at_ : AtLayoutCall b.rt (publishVocab tb off σ m m.dmem).topoed (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL (r d).data
  own : Own r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) q d

/-- **`prove_execution`'s entry `mx` in the call of `cpu::prove` at `m`**, with the run `e` and the lanes `ks` in the blocks `ebl`, `kbl`: the arguments and the shared memory there (`SharedEntry`), what the call left (`AtCall`), and the tables of `g`'s powers, built. `σL`, `HL`: the runtime and the shared memory; `σ`, `H0`: those at the call. -/
structure ExecutionHere [ProverAsm.Model.End.Repr.CallShape] [Host] {Block : Type} (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (σ : RtState) (H0 : BitVec 64 → Prop) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData)
    (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock) (σL : RtState) (HL : BitVec 64 → Prop) (mx : MachineData) : Prop where
  shared : SharedEntry (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ H0 p) σ m (b.S - 1024) σL HL x program bl e ks ebl kbl x.rho mx
  call : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx
  tables : TablesBuilt mx.dmem

/-- **An end of `r` after `prove_execution`'s entry at the place `q`**, at the last place. The cases are at the top of the file. `X s f`: what the caller adds after `cpu::prove`'s return at `f` with status `s`. `Y z σB pi hold a M`: what is known at the build's start at `z`, with the same arguments `a` as in `args` and `known`.
`tp`: with `true`, a return leaves `TOPOLOGY` set. -/
inductive EndFrom [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (H0 : BitVec 64 → Prop) (X : Nat → Nat → Prop)
    (Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (tp : Bool)
    (y : WalkState GPow) (es : List Emit) (P : Nat) (ebl kbl : List HeapBlock) (q : Nat) : Nat → Prop
  /-- **The build's start**, and the stack fits. -/
  | built {d z : Nat} {σL σB : RtState} {HL : BitVec 64 → Prop} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop} (at69 : EntryAt69 r Block kp ke b tb off x σ program bl m q d y es P ebl kbl σL HL)
      (fits : ¬ StackTooLarge Block program y es) (order : d ≤ z) (pc : (r z).pc = Host.addrOf (ke + 118)) (args : BuildStartFrom b tb off program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ H0 m σL (r d).data σB HL a M (r z).data)
      (own : Own r (OnTo118 ke) (Kraken.label! layoutOfLabel) (Host.addrOf (ke + 104)) d z) (known : BuildKnown b tb off x σB pi hold a (r z).data) (ready : Y z σB pi hold a M)
      (entry : ∃ mx, r q = ⟨mx, Host.addrOf ke⟩ ∧ ExecutionHere b tb off x σ H0 program bl m (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL HL mx) : EndFrom r Block kp ke b tb off H0 X Y x σ program bl m tp y es P ebl kbl q z
  /-- **The stack is too large**: 112 at `w`, `prove_execution`'s return at `z`, `cpu::prove`'s at `f`. -/
  | large {d w z f : Nat} {σL : RtState} {HL : BitVec 64 → Prop} {mx : MachineData} (at69 : EntryAt69 r Block kp ke b tb off x σ program bl m q d y es P ebl kbl σL HL) (large : StackTooLarge Block program y es) (order : d ≤ w ∧ w ≤ z ∧ z ≤ f)
      (entry : r q = ⟨mx, Host.addrOf ke⟩) (pc : (r w).pc = Host.addrOf (ke + 112)) (range : LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc (r d).data (r w).data)
      (own : Own r (OnTo118 ke) (Kraken.label! layoutOfLabel) (Host.addrOf (ke + 104)) d w) (error : LateError (OwnBlocks σ H0) m b.rt (b.S - 1024) σL HL (withPages (serialExec (Block := Block) program y es) P) ebl kbl mx (r z))
      (ret : CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ H0 x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f)) (after : X 18 f) : EndFrom r Block kp ke b tb off H0 X Y x σ program bl m tp y es P ebl kbl q f
  /-- **An unwritten read**: `prove_execution`'s return with the error at `z`, `cpu::prove`'s at `f`. -/
  | unwritten {z f : Nat} {σ1 : RtState} {H1 : BitVec 64 → Prop} {mx : MachineData} (reads : y.1.unwrittenReads ≠ #[] ∧ x.ReadsUnwritten) (fails : ∃ pc ft, x.execution = .error (pc, ft)) (order : q ≤ z ∧ z ≤ f) (entry : r q = ⟨mx, Host.addrOf ke⟩)
      (error : LateError (OwnBlocks σ H0) m b.rt (b.S - 1024) σ1 H1 (withPages (serialExec (Block := Block) program y es) P) ebl kbl mx (r z))
      (ret : CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ H0 x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f)) (after : X 17 f) : EndFrom r Block kp ke b tb off H0 X Y x σ program bl m tp y es P ebl kbl q f

/-- **`EndFrom` with nothing of what the caller adds.** -/
abbrev PlainEnd [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (H0 : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (tp : Bool)
    (y : WalkState GPow) (es : List Emit) (P : Nat) (ebl kbl : List HeapBlock) (q e : Nat) : Prop :=
  EndFrom r Block kp ke b tb off H0 (fun _ _ ↦ True) (fun _ _ _ _ _ _ ↦ True) x σ program bl m tp y es P ebl kbl q e

end

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw So kp ke q P : Nat} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Hm : DataMem → BitVec 64 → Prop} {H0 : BitVec 64 → Prop} {X : Nat → Nat → Prop} {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop}
  {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {m : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {tp : Bool}

/-- An end with `TOPOLOGY` set is an end. -/
theorem EndFrom.plain [ProverAsm.Model.End.Repr.CallShape] {e : Nat} (h : EndFrom r Block kp ke b tb off H0 X Y x σ program bl m tp y es P ebl kbl q e) : EndFrom r Block kp ke b tb off H0 X Y x σ program bl m false y es P ebl kbl q e := by
  have low : ∀ {f}, CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ H0 x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) →
      CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ H0 x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) := fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3.weaken fun h ↦ ExecVocab.topoIf_base h, h4⟩
  cases h with
  | built at69 fits order pc args own known ready entry => exact .built at69 fits order pc args own known ready entry
  | large at69 large order entry pc range own error ret after => exact .large at69 large order entry pc range own error (low ret) after
  | unwritten reads fails order entry error ret after => exact .unwritten reads fails order entry error (low ret) after

/-- An end is at or after the entry. -/
theorem EndFrom.le [ProverAsm.Model.End.Repr.CallShape] {e : Nat} (h : EndFrom r Block kp ke b tb off H0 X Y x σ program bl m tp y es P ebl kbl q e) : q ≤ e := by
  cases h with
  | built at69 _ order => exact at69.order.trans order
  | large at69 _ order => exact at69.order.trans (order.1.trans (order.2.1.trans order.2.2))
  | unwritten _ _ order => exact order.1.trans order.2

/-- **A failed allocation in the call of `layout_of`** is one. -/
theorem layoutStop_abort {d z : Nat} (h : LayoutStop r b.rt (execStack b) ke (r d).data d z) : AllocAbort (r z) :=
  let ⟨_, _, _, h, _⟩ := h
  h.2.1

/-- **An end, with what the caller adds.** -/
theorem PlainEnd.fill [ProverAsm.Model.End.Repr.CallShape] {e : Nat} (h : PlainEnd r Block kp ke b tb off H0 x σ program bl m tp y es P ebl kbl q e)
    (next17 : ∀ {f : Nat}, y.1.unwrittenReads ≠ #[] → x.ReadsUnwritten → CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ H0 x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 17 f)
    (next18 : ∀ {f : Nat} {ex : LeanVM.Semantics.Execution x.prog}, y.1.unwrittenReads = #[] → x.execution = .ok ex → StackTooLarge Block program y es →
      CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ H0 x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 18 f)
    (start : ∀ {z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}, (r z).pc = Host.addrOf (ke + 118) → BuildKnown b tb off x σB pi hold a (r z).data →
      ReadyState σB tb (tb + addrOf workerIdDtpoffLabel) off M (r z).data.dmem → MemSafe proveImageAll σB M → Y z σB pi hold a M) :
    EndFrom r Block kp ke b tb off H0 X Y x σ program bl m tp y es P ebl kbl q e := by
  cases h with
  | built at69 fits order pc args own known _ entry =>
    obtain ⟨_, h1, -⟩ := args.memory
    exact .built at69 fits order pc args own known (start pc known h1.ready h1.safe) entry
  | large at69 large order entry pc range own error ret _ =>
    obtain ⟨_, hx⟩ := at69.halts
    exact .large at69 large order entry pc range own error ret (next18 at69.read hx large ret)
  | unwritten reads fails order entry error ret _ => exact .unwritten reads fails order entry error ret (next17 reads.1 reads.2 ret)

/-- **From `prove_execution`'s entry at the place `q` of the execution `r`**, with the run `y`, `es` in the blocks `ebl`, `kbl`: an end, or a failed allocation in the call of `layout_of`. -/
theorem end_from_entry [ProverAsm.Model.End.Repr.CallShape] {mx : MachineData} {σ1 : RtState} {H1 : BitVec 64 → Prop} (hPp : (serialExec (Block := Block) program y es).mem.pages ≤ P)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks.
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution; the call of `cpu::prove` was at `m`.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (htab : TablesBuilt m.dmem) (hser : SerialRun x program m1 y es)
    -- The state at the entry.
    (hq : r q = ⟨mx, Host.addrOf ke⟩) (hn : (ebl ++ kbl).Nodup) (ha : ExecutionArgs m mx)
    (he : SharedEntry (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H1 x program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho mx)
    (hat : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx)
    (E0 : ExecEntry b.rt (publishVocab tb off σ m m.dmem).topoed tb off (b.S - 1024) x program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ1 H1 mx)
    (hkb : EntryImage.BlocksAt (OwnBlocks σ (Hm m.dmem)) m (b.S - 1024) σ1 H1 (ebl ++ kbl) mx)
    -- From each return with an error the run comes to `cpu::prove`'s return with it.
    (hafter : ∀ u, LateError (OwnBlocks σ (Hm m.dmem)) m b.rt (b.S - 1024) σ1 H1 (withPages (serialExec (Block := Block) program y es) P) ebl kbl mx u →
      Eventually (step1 Host.exe) (CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m) u)
    -- The statement's executor halts, or the run read a cell that is never written; and the replay of an execution.
    (hrd : (y.1.unwrittenReads ≠ #[] ∧ x.ReadsUnwritten ∧ ∃ pc ft, x.execution = .error (pc, ft)) ∨ (y.1.unwrittenReads = #[] ∧ ∃ ex, x.execution = .ok ex))
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∃ e, PlainEnd r Block kp ke b tb off (Hm m.dmem) x σ program bl m tp y es P ebl kbl q e) ∨
      ∃ d z σL HL, EntryAt69 r Block kp ke b tb off x σ program bl m q d y es P ebl kbl σL HL ∧ d ≤ z ∧ LayoutStop r b.rt (execStack b) ke (r d).data d z := by
  have b1 := B.build
  have b3 := B.layout
  have hS : execStack b = b.S - 3968 := rfl
  have hP : hF.P = 2936 := rfl
  have hb : execStack b + hF.P + 8 = b.S - 1024 := by omega
  have K := runCode hl hm hke
  have D := LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨_, hlo⟩ := D.code.code
  have hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2 := by rw [(prog_size hv A.made).2.1, Nat.log2_two_pow]
  have hpass : Passed r q (fun _ ↦ True) (step1 Host.exe) := fun i _ P h ↦ have h := h ((hr.base i).trans hbase); ⟨((hr i).resolve_right fun h' ↦ h'.1 ⟨_, h⟩).2 P h, trivial⟩
  have hrho : (reg m .r9).toNat = x.rho := A.pre.2.2.2.2.2.2.2.2.2.1
  have G := legSteps_place (Stp := fun _ ↦ False)
    (B := fun d u ↦ ∃ n, (StopInCall r AllocAbort (Kraken.label! layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d) (LayoutBack b.rt (execStack b) d) u n ∧ LayoutNamedStop (r u).data (r n)) ∧ Along r (fun _ ↦ True) u n) hr hkp hke K.layout.code (hrho ▸ hρ) hpass
  rcases hrd with ⟨hne, hU, hfails⟩ | ⟨hread, ex, hx⟩
  · -- an unwritten read
    have hu : (serialExec (Block := Block) program y es).unconstrainedReads ≠ [] := fun h ↦ hne (Array.toList_eq_nil_iff.1 h)
    obtain ⟨z, hqz, hz⟩ := (execution_unwritten K.head B he hkb hu).along_trace hr hbase hq
    obtain ⟨f, hzf, hf⟩ := (hafter _ hz).along_trace hr hbase rfl
    exact .inl ⟨f, .unwritten ⟨hne, hU⟩ hfails ⟨hqz, hzf⟩ hq hz hf trivial⟩
  have hu : (serialExec (Block := Block) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 hread
  have hmem : (serialExec (Block := Block) program y es).mem.len = 2 ^ (serialExec (Block := Block) program y es).mem.len.log2 := by
    show y.1.used.nextPowerOfTwo = 2 ^ y.1.used.nextPowerOfTwo.log2
    obtain ⟨k, hk⟩ := ProverAsm.Model.Bus.Leaves.nextPowerOfTwo_pow y.1.used
    rw [hk, Nat.log2_two_pow]
  -- to 69
  have E1 := E0.mono (Nat.le_of_eq hb)
  obtain ⟨_, _, hh, hur, -⟩ := headPre_of (headRepr_run Block) E1.pre
  rcases along_seg (G.head hh (hur.trans (congrArg List.length hu))) (Nat.le_refl q) hq with ⟨d, hqd, od, hpc, hA⟩ | ⟨_, -, -, h⟩
  swap
  · exact h.elim
  have H69 := E1.layoutCall ha hA hn
  have A69 : EntryAt69 r Block kp ke b tb off x σ program bl m q d y es P ebl kbl σ1 H1 := ⟨hqd, hread, ⟨ex, hx⟩, hpc, H69, od.1⟩
  -- to 118, or to 112
  rcases along_seg (entry_to_start_leg (e := withPages (serialExec (Block := Block) program y es) P) (G.layoutStart (r d).data) (G.layoutEnd (r d).data) (G.layout (r d).data) hke L.path A hb (by omega) hmem hlen ha he hat E1 hn hu hA hkb hv L.build htab
    fun g ↦ callEnds_named (E := AllocAbort) (G := LayoutNamedStop) (P := LayoutEntry b.rt (execStack b) ke (r d).data) (Q := LayoutBack b.rt (execStack b) (r d).data) hpass (fun _ _ h ↦ h.abort)
      fun m hm ↦ ((layoutOf_placed_named D hlo) g _ _ _ m hm.1).mono fun _ h ↦ h.imp_right fun h ↦ ⟨_, hlo, h⟩) hqd (show r d = ⟨(r d).data, Host.addrOf (ke + 69)⟩ by rw [← hpc])
    with ⟨w, hdw, o, ⟨hw, σB, a, hs118, hknown⟩ | ⟨hw, herr⟩ | h⟩ | ⟨u, hdu, o, w, hst, -⟩
  · obtain ⟨Rp, hparts⟩ := hrep ex hx
    obtain ⟨hrun, hspan⟩ := runsProg_of_serial (C := lateCallees (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩) hv A.made hser hx Rp hparts hPp rfl _ _ rfl
    obtain ⟨hold, a1, M, F, R, hpow, hat'⟩ := hknown hrun hspan
    refine .inl ⟨w, .built A69 (fun h ↦ absurd (fits_of_start hs118) (Nat.not_le.2 ?_)) hdw hw hat' o.1 ⟨ex, Rp, hx, F, R, hpow⟩ trivial ⟨mx, hq, he, hat, E0.shared.1.1.2.built htab⟩⟩
    rw [stack_at69 H69]
    exact h
  · have hlarge : StackTooLarge Block program y es := by
      obtain ⟨_, _, -, -, -, -, -, -, -, -, hmu, -⟩ := id herr
      rw [stack_at69 H69] at hmu
      exact hmu
    obtain ⟨z, hwz, hz⟩ := (execution_range_error K B he hkb hu hA H69.pre hw herr).along_trace hr hbase rfl
    obtain ⟨f, hzf, hf⟩ := (hafter _ hz).along_trace hr hbase rfl
    exact .inl ⟨f, .large A69 hlarge ⟨hdw, hwz, hzf⟩ hq hw herr o.1 hz hf trivial⟩
  · exact h.elim
  · exact .inr ⟨d, w, σ1, H1, A69, hdu.trans hst.1.1, ⟨u, hdu, o.1, hst⟩⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.PlainEnd.fill
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.end_from_entry
