module

public import ProverX64V3Clmul.Execute.ExecOnce.EndFrom
public import ProverX64V3Clmul.Execute.ExecOnce.CallPublication
public import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
public import ProverAsm.Contract.Prove.Handoff.FaultPublish
public import ProverAsm.Contract.Prove.Handoff.LatePublish
public import ProverAsm.Contract.Prove.Handoff.StartOnLeg
import ProverAsm.Contract.Prove.Handoff.EntryBack
import ProverAsm.Contract.Prove.RunSizes
import ProverAsm.Contract.Prove.RunLibs
import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultNarrow
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
public import ProverX64V3Clmul.Execute.ExecOnce.RunsProgOf
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverAsm.Model.Segments.SegEmitsMore
import ProverAsm.Heavy

/-!
# What one given execution comes to from a call of `cpu::prove`, for any valid input (x86-64)

`r` is an execution (`Trace`) with `cpu::prove`'s entry at its place `c`, at a rate of 1 to 4. The state at the call is a premise (`AtProve`); no caller is shown to meet it. **`call_ends`**: `r` comes to a result with no listed stop before it (`CallReached`), or to its first listed stop from `c` on, with no result at or before it (`CallEnds`):

| the run of the program | the case | places of `r` after `c`, in this order |
|---|---|---|
| halts, each read written | `built` | 23 and 69 with the published run, 118 with the build's arguments; the stack fits |
| halts, each read written | `large` | 23, `prove_execution`'s entry, 69, 112 with the range error, `prove_execution`'s return, `cpu::prove`'s return; the stack is too large |
| halts, each read written | `layoutStop` | 23, 69, a failed allocation in the call of `layout_of`, which has not returned |
| fails in the statement: a read of a cell that is never written; the machine goes on to `prove_execution` | `unwritten` | 23, `prove_execution`'s entry, its return, `cpu::prove`'s return |
| fails | `fault` | `cpu::prove`'s return with the fault |
| halts | `publishedStop` | 23, a listed stop |
| halts | `stopped` | a listed stop, and 23 with the run is not at or before it |
| fails | `faultStop` | a listed stop; no place has a published run |

`X s f`: what the caller adds after `cpu::prove`'s return at the place `f` with an error of status `s`. `Y z σB pi hold a M`: what is known at the build's start at the place `z`, with one choice of the build's arguments `a` for all that is said there.

What follows `prove_execution`'s entry is `end_from_entry` (`EndFrom.lean`), which `after_23` has too.

**`call_ends`** takes the two contracts of `execute_once` for this call as premises, for a run that halts (`once`) and for one that fails (`onceF`), each with its own ends of `TOPOLOGY`'s setup. `once_run` and `once_fault` supply them from `SetupsEnd`, asked only where the pool is not set up at the call; a call that finds `TOPOLOGY` set can have a better `once`.

**`CallEndsTo69`**, `call_endsTo69`, `call_endsTo69_from`: the same with the way of a listed stop. After 23, `r` also comes to 69 if each read was written (`GoesTo69`); a stop with no such 23 before it is on the way to 23 (`Before23`). `call_ends_from` is `call_endsTo69_from` with the way
forgotten (`CallEndsTo69.ends`). **Not said there**: which of the stop and 69 is first; in `stopped`, that no 23 from which `r` does not go on to 69 is before the stop.

**`call_ends_from`** has `tp`. For `tp = true` a result of `cpu::prove` is a return with `TOPOLOGY` set, so "no result" means no such return: a return without it is not excluded. `call_ends` is the case `tp = false`.

A listed stop inside a setup is by its set of ends: with `TopoOwn`, `PoolOwn` the place is the entry of the setup's call that does not return.

**The program is the C entry's** (`shimShape`): nothing is said here of one with function ranges and source lines.

**Not said**: in `publishedStop`, where after 23 `r` was; the first arrival at a place (`Own` says how `r` went, outside the calls); for `fault`, whether 23 is on `r`; what follows 118. The number of pages is the parameter `N`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput faultStatus)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Orch (Callees Execution)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Along NoneYet Own OnTo23 OnTo69 OnTo118 Passed StopInCall along_seg callEnds_of CallOrStop OrOff Runs SetupStopOf SetupsEnd Trace)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headPre_of headRepr_run)

@[expose] public section

/-- **23 at the place `p`**, after the call at `c`: the serial run `y`, `es` of the program is published, in `P` pages (`N`). `own`: how `r` came there. -/
structure RunAt23 [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (kp : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (m : MachineData) (c p : Nat) (y : WalkState GPow) (es : List Emit) (P : Nat) (ebl kbl : List HeapBlock) : Prop where
  order : c ≤ p
  serial : ∃ m1, SerialRun x program m1 y es
  pages : N (serialExec (Block := Block) program y es) P
  at_ : ∃ σO HO, AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σO HO (r p)
  own : Own r (OnTo23 kp) (Kraken.label! executeWithLabel) (Host.addrOf (kp + 23)) c p

/-- **69 of `prove_execution` at the place `d`**, after 23 at `p`, with the same run in the same blocks; each read of it was written, and the statement's executor halts. `σL`, `HL`: the runtime and the shared memory there. -/
structure RunAt69 [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (m : MachineData) (p d : Nat) (y : WalkState GPow) (es : List Emit) (P : Nat) (ebl kbl : List HeapBlock) (σL : RtState) (HL : BitVec 64 → Prop) : Prop where
  order : p ≤ d
  read : y.1.unwrittenReads = #[]
  halts : ∃ ex, x.execution = .ok ex
  pc : (r d).pc = Host.addrOf (ke + 69)
  at_ : AtLayoutCall b.rt (publishVocab tb off σ m m.dmem).topoed (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL (r d).data
  own : Own r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p d

/-- **`r` has no listed stop from the place `c` on and before `n`.** -/
def CleanTo [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Et Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off c n : Nat) : Prop := ∀ j, c ≤ j → j < n → ¬ ListedStop Et Ep b tb off (r j)

/-- **The run is published at the place `j`** (`RunAt23`), for some run and blocks. -/
def PublishedBy [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (kp : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) (j : Nat) : Prop :=
  ∃ y es P ebl kbl, RunAt23 r Block N kp b tb off x σ program bl m c j y es P ebl kbl

/-- **Where each read was written, `r` comes from 23 at `p` to 69**, on the same run in the same blocks. The only call on this way is `memcpy` (`RunAt69.own`), and it returns. -/
def GoesTo69 [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (p : Nat) (y : WalkState GPow) (es : List Emit) (P : Nat) (ebl kbl : List HeapBlock) : Prop :=
  y.1.unwrittenReads = #[] → ∃ d σL HL, RunAt69 r Block kp ke b tb off x σ program bl m p d y es P ebl kbl σL HL

/-- **The run is published at the place `j`** (`RunAt23`), for some run and blocks, and `r` goes on to 69 (`GoesTo69`). -/
def PublishedTo69 [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) (j : Nat) : Prop :=
  ∃ y es P ebl kbl, RunAt23 r Block N kp b tb off x σ program bl m c j y es P ebl kbl ∧ GoesTo69 r Block kp ke b tb off x σ program bl m j y es P ebl kbl

/-- **The place `n` is on the way to 23**: 23 comes after it, or `r` came by `cpu::prove`'s own code to `u`, and the call of `execute_with` ended in a listed stop at `n'`, which is not before `n`. -/
def Before23 [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (Et Ep : MachineState → Prop) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c n : Nat) : Prop :=
  (∃ p, n < p ∧ PublishedTo69 r Block N kp ke b tb off x σ program bl m c p) ∨
    ∃ u n', u ≤ n' ∧ n ≤ n' ∧ Own r (OnTo23 kp) (Kraken.label! executeWithLabel) (Host.addrOf (kp + 23)) c u ∧ ListedStop Et Ep b tb off (r n')

/-- **At the last place the execution `r` came to a result of `cpu::prove`'s call at `c`**: the build's start, or `cpu::prove`'s return with an error. No case is a stop. `X s f`: what the caller adds after the return at `f` with status `s`. `Y z σB pi hold a M`: what is known at the build's start at `z`, for the runtime state `σB`, the public input at `pi`, the blocks `hold` that the caller keeps, the ready state's memory `M`, and **the same arguments `a`** as in `args` and `known`.
`tp`: with `true`, a return with 17 or 18 leaves `TOPOLOGY` set. -/
inductive CallReached [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat)
    (H0 : BitVec 64 → Prop) (X : Nat → Nat → Prop) (Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) (tp : Bool) : Nat → Prop
  /-- **The published run comes to the build's start**, and its stack fits. `entry`: `prove_execution`'s entry at `q`, between 23 and 69. -/
  | built {p d z P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} {σL σB : RtState} {HL : BitVec 64 → Prop} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop} (at23 : RunAt23 r Block N kp b tb off x σ program bl m c p y es P ebl kbl)
      (at69 : RunAt69 r Block kp ke b tb off x σ program bl m p d y es P ebl kbl σL HL) (fits : ¬ StackTooLarge Block program y es) (order : d ≤ z) (pc : (r z).pc = Host.addrOf (ke + 118))
      (args : BuildStartFrom b tb off program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ H0 m σL (r d).data σB HL a M (r z).data)
      (own : Own r (OnTo118 ke) (Kraken.label! layoutOfLabel) (Host.addrOf (ke + 104)) d z) (known : BuildKnown b tb off x σB pi hold a (r z).data) (ready : Y z σB pi hold a M)
      (entry : ∃ q mx, p ≤ q ∧ q ≤ d ∧ r q = ⟨mx, Host.addrOf ke⟩ ∧ ExecutionHere b tb off x σ H0 program bl m (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL HL mx) : CallReached r Block N kp ke b tb off H0 X Y x σ program bl m c tp z
  /-- **The stack is too large**: `prove_execution`'s entry at `q`, 112 at `w`, `prove_execution`'s return at `z`, `cpu::prove`'s at `f`. No stop is after 112. -/
  | large {p q d w z f P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} {σL : RtState} {HL : BitVec 64 → Prop} {mx : MachineData} (at23 : RunAt23 r Block N kp b tb off x σ program bl m c p y es P ebl kbl)
      (at69 : RunAt69 r Block kp ke b tb off x σ program bl m p d y es P ebl kbl σL HL) (large : StackTooLarge Block program y es) (order : p ≤ q ∧ q ≤ d ∧ d ≤ w ∧ w ≤ z ∧ z ≤ f) (entry : r q = ⟨mx, Host.addrOf ke⟩)
      (pc : (r w).pc = Host.addrOf (ke + 112)) (range : LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc (r d).data (r w).data) (own : Own r (OnTo118 ke) (Kraken.label! layoutOfLabel) (Host.addrOf (ke + 104)) d w)
      (error : LateError (OwnBlocks σ H0) m b.rt (b.S - 1024) σL HL (withPages (serialExec (Block := Block) program y es) P) ebl kbl mx (r z))
      (ret : CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ H0 x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f)) (after : X 18 f) : CallReached r Block N kp ke b tb off H0 X Y x σ program bl m c tp f
  /-- **An unwritten read**: `prove_execution`'s entry at `q`, its return with the error at `z`, `cpu::prove`'s at `f`. No stop is after 23. -/
  | unwritten {p q z f P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} {σ1 : RtState} {H1 : BitVec 64 → Prop} {mx : MachineData} (at23 : RunAt23 r Block N kp b tb off x σ program bl m c p y es P ebl kbl)
      (reads : y.1.unwrittenReads ≠ #[] ∧ x.ReadsUnwritten) (fails : ∃ pc ft, x.execution = .error (pc, ft)) (order : p ≤ q ∧ q ≤ z ∧ z ≤ f) (entry : r q = ⟨mx, Host.addrOf ke⟩) (own : Own r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p q)
      (error : LateError (OwnBlocks σ H0) m b.rt (b.S - 1024) σ1 H1 (withPages (serialExec (Block := Block) program y es) P) ebl kbl mx (r z))
      (ret : CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ H0 x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f)) (after : X 17 f) : CallReached r Block N kp ke b tb off H0 X Y x σ program bl m c tp f
  /-- **The run fails with `e`**, a fault that the statement allows; if the input reads no unwritten cell, it is the statement's `ft` at `pc`. `cpu::prove` returns with it at `f`. -/
  | fault {f pc : Nat} {ft : Exec.Fault} {e : ExecError} (order : c ≤ f) (fails : x.execution = .error (pc, ft)) (run : RunFails x program e) (allowed : x.FaultsWith e.fault.code e.pc) (exact_ : ¬ x.ReadsUnwritten → faultStatus ft = some e.fault.code ∧ e.pc = pc)
      (ret : CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ H0 x program e m (r f)) (after : X e.fault.code f) : CallReached r Block N kp ke b tb off H0 X Y x σ program bl m c tp f

/-- **A result of the call at the place `j`**, with nothing of what the caller adds. -/
def ResultAt [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat)
    (H0 : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) (tp : Bool) (j : Nat) : Prop :=
  CallReached r Block N kp ke b tb off H0 (fun _ _ ↦ True) (fun _ _ _ _ _ _ ↦ True) x σ program bl m c tp j

/-- **What the execution `r` comes to from its place `c`, `cpu::prove`'s entry with the state `m`**, on `program` in the blocks `bl` with the runtime at `σ` and the shared memory `H0`: a result, with no listed stop before it, or **the first listed stop from `c` on, with no result at or before it**.
So a failed allocation after the build's start, or after the return, is in no case. The cases are in the table at the top of the file.

`Et`, `Ep`: the ends of the setups of `TOPOLOGY` and `POOL`, `Ef`: of `TOPOLOGY`'s for a run that fails. `Ly d₀ d z`: a stop at `z` in the call of `layout_of` that `r` makes from the state `d₀` at its place `d`. `X`, `Y`, `tp`: as in `CallReached`. -/
inductive CallEnds [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (Et Ep Ef : MachineState → Prop) (Ly : MachineData → Nat → Nat → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat)
    (H0 : BitVec 64 → Prop) (X : Nat → Nat → Prop) (Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) (tp : Bool := false) : Prop
  /-- A result: the build's start, or a return with an error. -/
  | reached {z : Nat} (at_ : CallReached r Block N kp ke b tb off H0 X Y x σ program bl m c tp z) (clean : (∃ m1 y es, SerialRun x program m1 y es) → CleanTo r Et Ep b tb off c z) (cleanF : (∃ e, RunFails x program e) → CleanTo r Ef Ep b tb off c z)
  /-- **A failed allocation in the call of `layout_of`**, after 23 at `p` and 69 at `d`. -/
  | layoutStop {p d z P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} {σL : RtState} {HL : BitVec 64 → Prop} (at23 : RunAt23 r Block N kp b tb off x σ program bl m c p y es P ebl kbl)
      (at69 : RunAt69 r Block kp ke b tb off x σ program bl m p d y es P ebl kbl σL HL) (order : d ≤ z) (stop : Ly (r d).data d z) (first : CleanTo r Et Ep b tb off c z) (before : NoneYet (ResultAt r Block N kp ke b tb off H0 x σ program bl m c tp) z)
  /-- A listed stop at `n` **after 23** at `p`. Where between them `r` was is not said. -/
  | publishedStop {p n P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} (at23 : RunAt23 r Block N kp b tb off x σ program bl m c p y es P ebl kbl) (order : p ≤ n) (stop : ListedStop Et Ep b tb off (r n))
      (first : CleanTo r Et Ep b tb off c n) (before : NoneYet (ResultAt r Block N kp ke b tb off H0 x σ program bl m c tp) n)
  /-- A listed stop **with no published run at or before it**, for a run that halts. -/
  | stopped {n : Nat} {y : WalkState GPow} {es : List Emit} (order : c ≤ n) (serial : ∃ m1, SerialRun x program m1 y es) (stop : ListedStop Et Ep b tb off (r n)) (first : CleanTo r Et Ep b tb off c n)
      (before : NoneYet (ResultAt r Block N kp ke b tb off H0 x σ program bl m c tp) n) (unpublished : NoneYet (PublishedBy r Block N kp b tb off x σ program bl m c) n)
  /-- A listed stop, for a run that fails. No place of `r` has a published run then (`not_published`). -/
  | faultStop {n : Nat} {e : ExecError} (order : c ≤ n) (fails : ∃ pc ft, x.execution = .error (pc, ft)) (run : RunFails x program e) (stop : ListedStop Ef Ep b tb off (r n)) (first : CleanTo r Ef Ep b tb off c n) (before : NoneYet (ResultAt r Block N kp ke b tb off H0 x σ program bl m c tp) n)

/-- **`CallEnds` with the way of a listed stop** (`PublishedTo69`, `Before23`). Two cases differ: `publishedStop` has `to69`, and `stopped` has `way`. In `stopped`, `unpublished` speaks only of a 23 from which `r` goes on to 69; `CallEndsTo69.ends` gives `CallEnds`,
where it speaks of each 23. -/
inductive CallEndsTo69 [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (N : Execution (EntryTypes RunTrace Block) → Nat → Prop) (Et Ep Ef : MachineState → Prop) (Ly : MachineData → Nat → Nat → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat)
    (H0 : BitVec 64 → Prop) (X : Nat → Nat → Prop) (Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) (tp : Bool := false) : Prop
  /-- A result: the build's start, or a return with an error. -/
  | reached {z : Nat} (at_ : CallReached r Block N kp ke b tb off H0 X Y x σ program bl m c tp z) (clean : (∃ m1 y es, SerialRun x program m1 y es) → CleanTo r Et Ep b tb off c z) (cleanF : (∃ e, RunFails x program e) → CleanTo r Ef Ep b tb off c z)
  /-- **A failed allocation in the call of `layout_of`**, after 23 at `p` and 69 at `d`. -/
  | layoutStop {p d z P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} {σL : RtState} {HL : BitVec 64 → Prop} (at23 : RunAt23 r Block N kp b tb off x σ program bl m c p y es P ebl kbl)
      (at69 : RunAt69 r Block kp ke b tb off x σ program bl m p d y es P ebl kbl σL HL) (order : d ≤ z) (stop : Ly (r d).data d z) (first : CleanTo r Et Ep b tb off c z) (before : NoneYet (ResultAt r Block N kp ke b tb off H0 x σ program bl m c tp) z)
  /-- A listed stop at `n` **after 23** at `p`. **From 23 `r` comes to 69** (`to69`), if each read was written: so a stop before 69 is passed, not an end. -/
  | publishedStop {p n P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} (at23 : RunAt23 r Block N kp b tb off x σ program bl m c p y es P ebl kbl) (order : p ≤ n) (stop : ListedStop Et Ep b tb off (r n))
      (first : CleanTo r Et Ep b tb off c n) (before : NoneYet (ResultAt r Block N kp ke b tb off H0 x σ program bl m c tp) n) (to69 : GoesTo69 r Block kp ke b tb off x σ program bl m p y es P ebl kbl)
  /-- A listed stop **on the way to 23** (`Before23`), for a run that halts. No place at or before it has a published run from which `r` goes on to 69. -/
  | stopped {n : Nat} {y : WalkState GPow} {es : List Emit} (order : c ≤ n) (serial : ∃ m1, SerialRun x program m1 y es) (stop : ListedStop Et Ep b tb off (r n)) (first : CleanTo r Et Ep b tb off c n)
      (before : NoneYet (ResultAt r Block N kp ke b tb off H0 x σ program bl m c tp) n) (unpublished : NoneYet (PublishedTo69 r Block N kp ke b tb off x σ program bl m c) n) (way : Before23 r Block N kp ke b tb off Et Ep x σ program bl m c n)
  /-- A listed stop, for a run that fails. No place of `r` has a published run then (`not_published`). -/
  | faultStop {n : Nat} {e : ExecError} (order : c ≤ n) (fails : ∃ pc ft, x.execution = .error (pc, ft)) (run : RunFails x program e) (stop : ListedStop Ef Ep b tb off (r n)) (first : CleanTo r Ef Ep b tb off c n) (before : NoneYet (ResultAt r Block N kp ke b tb off H0 x σ program bl m c tp) n)

end

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S So Sc kp ke c : Nat} {Block : Type} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Et Ep Ef : MachineState → Prop} {Ly : MachineData → Nat → Nat → Prop} {Hm : DataMem → BitVec 64 → Prop} {H0 : BitVec 64 → Prop} {X : Nat → Nat → Prop} {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop}
  {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}

omit [Host] in
/-- **The first place from `c` on in `A` or in `B`**, if there is one. -/
theorem first_place {A B : Nat → Prop} {i n : Nat} (hi : i ≤ n) (h : A n ∨ B n) : ∃ k, i ≤ k ∧ k ≤ n ∧ (A k ∨ B k ∧ ¬ A k) ∧ ∀ j, i ≤ j → j < k → ¬ A j ∧ ¬ B j := by
  classical
  have hx : ∃ j, i ≤ j ∧ (A j ∨ B j) := ⟨n, hi, h⟩
  refine ⟨Nat.find hx, (Nat.find_spec hx).1, Nat.find_min' hx ⟨hi, h⟩, ?_, fun j h1 h2 ↦ not_or.1 fun h ↦ Nat.find_min hx h2 ⟨h1, h⟩⟩
  by_cases ha : A (Nat.find hx)
  · exact .inl ha
  · exact .inr ⟨(Nat.find_spec hx).2.resolve_left ha, ha⟩

variable {tp : Bool} {X' : Nat → Nat → Prop} {Y' : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop}

/-- A result is at or after the call. -/
theorem CallReached.le [ProverAsm.Model.End.Repr.CallShape] {z : Nat} (h : CallReached r Block N kp ke b tb off H0 X Y x σ program bl m c tp z) : c ≤ z := by
  cases h with
  | built at23 at69 _ order => exact at23.order.trans (at69.order.trans order)
  | large at23 _ _ order => exact at23.order.trans (order.1.trans (order.2.1.trans (order.2.2.1.trans (order.2.2.2.1.trans order.2.2.2.2))))
  | unwritten at23 _ _ order => exact at23.order.trans (order.1.trans (order.2.1.trans order.2.2))
  | fault order => exact order

theorem CallReached.mono [ProverAsm.Model.End.Repr.CallShape] {z : Nat} (hX : ∀ s f, X s f → X' s f) (hY : ∀ z σB pi hold a M, Y z σB pi hold a M → Y' z σB pi hold a M) (h : CallReached r Block N kp ke b tb off H0 X Y x σ program bl m c tp z) : CallReached r Block N kp ke b tb off H0 X' Y' x σ program bl m c tp z := by
  cases h with
  | built at23 at69 fits order pc args own known ready entry => exact .built at23 at69 fits order pc args own known (hY _ _ _ _ _ _ ready) entry
  | large at23 at69 large order entry pc range own error ret after => exact .large at23 at69 large order entry pc range own error ret (hX _ _ after)
  | unwritten at23 reads fails order entry own error ret after => exact .unwritten at23 reads fails order entry own error ret (hX _ _ after)
  | fault order fails run allowed exact_ ret after => exact .fault order fails run allowed exact_ ret (hX _ _ after)

theorem CallReached.result [ProverAsm.Model.End.Repr.CallShape] {z : Nat} (h : CallReached r Block N kp ke b tb off H0 X Y x σ program bl m c tp z) : ResultAt r Block N kp ke b tb off H0 x σ program bl m c tp z := h.mono (fun _ _ _ ↦ trivial) fun _ _ _ _ _ _ _ ↦ trivial

omit [Host] in
/-- A run does not both halt and fail. -/
theorem serial_not_fails {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} {e : ExecError} (h : SerialRun x program m1 y es) (h' : RunFails x program e) : False := by
  rcases h' with ⟨m2, h'⟩ | ⟨h', -⟩
  · obtain rfl : m1 = m2 := Except.ok.inj (h.start.symm.trans h'.start)
    cases ProverAsm.Model.Segments.Walk.det h.walk h'.walk
  · exact absurd h.frame (Nat.not_lt.2 h')

/-- **A run that fails is published nowhere.** -/
theorem not_published [ProverAsm.Model.End.Repr.CallShape] {e : ExecError} (h : RunFails x program e) (n : Nat) : NoneYet (PublishedBy r Block N kp b tb off x σ program bl m c) n := fun _ _ ⟨_, _, _, _, _, h'⟩ ↦ by
  obtain ⟨_, h'⟩ := h'.serial
  exact serial_not_fails h' h

/-- 69 after `prove_execution`'s entry at `q`, seen from 23 at `p`. -/
theorem EntryAt69.run [ProverAsm.Model.End.Repr.CallShape] {p q d P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} {σL : RtState} {HL : BitVec 64 → Prop} (h : EntryAt69 r Block kp ke b tb off x σ program bl m q d y es P ebl kbl σL HL) (hpq : p ≤ q)
    (o : Own r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p q) : RunAt69 r Block kp ke b tb off x σ program bl m p d y es P ebl kbl σL HL :=
  ⟨hpq.trans h.order, h.read, h.halts, h.pc, h.at_, o.trans h.own⟩

/-- **An end after `prove_execution`'s entry at `q` is a result of the call at `c`**, with 23 at `p`. -/
theorem PlainEnd.reached [ProverAsm.Model.End.Repr.CallShape] {p q e P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} (h : PlainEnd r Block kp ke b tb off H0 x σ program bl m tp y es P ebl kbl q e) (at23 : RunAt23 r Block N kp b tb off x σ program bl m c p y es P ebl kbl) (hpq : p ≤ q)
    (o : Own r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p q) : ResultAt r Block N kp ke b tb off H0 x σ program bl m c tp e := by
  cases h with
  | built at69 fits order pc args own known ready entry => exact .built at23 (at69.run hpq o) fits order pc args own known ready (let ⟨mx, h1, h2⟩ := entry; ⟨q, mx, hpq, at69.order, h1, h2⟩)
  | large at69 large order entry pc range own error ret after => exact .large at23 (at69.run hpq o) large ⟨hpq, at69.order, order⟩ entry pc range own error ret after
  | unwritten reads fails order entry error ret after => exact .unwritten at23 reads fails ⟨hpq, order⟩ entry o error ret after

/-- A stop of the run from `b`'s entry, at a place of `r`, is a listed one. -/
private theorem listed {n : Nat} (hs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n)) (h : ListedStop (OrOff Et r) (OrOff Ep r) b tb off (r n) ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n)) : ListedStop Et Ep b tb off (r n) :=
  (h.resolve_right fun h ↦ h hs).imp_right fun h ↦
    h.imp (fun ⟨S, h1, h2, σ, h⟩ ↦ ⟨S, h1, h2, σ, h.1.on, h.2⟩) fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, h.1.on, h.2⟩

/-- **`execute_once`'s contract in this call for a run that halts**, with the ends `Et`, `Ep` of the setups, asked where the pool is not set up. -/
theorem once_run [ProverAsm.Model.End.Repr.CallShape] (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hl : ListPlaced) (hm : MorePlaced) (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program)
    (hst : PublishStart b.rt tb off b.S x program bl x.rho σ H0 m) (hld : ExecLoaded (fun q ↦ callMine b.S m q ∨ HeldMem σ H0 q) σ m tb off) (hN : PoolUninit m.dmem → SetupsEnd Et Ep b.rt tb off)
    {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es) :
    ExecuteOnceSharedIn (fun st ↦ ListedStop Et Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (oneRun (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩)
      (pagedReprOf Block PagesOf) b.rt (S + segRunFrame + frameSize) x (fun q ↦ callMine b.S m q ∨ HeldMem σ H0 q) σ m := by
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  exact fun σ' H program' bl' seg m' hm' ↦ (once_limit_exact (Block := Block) (W := fun st ↦ AtStop st ∨ Et st ∨ Ep st) (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) hpl hps hkm c1 c2 c3 hst hld made hv hser B.contracts B.df
    (envLookup_once hvar hget hge hst B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ hN σ' H program' bl' seg m' hm').mono fun _ h ↦ h.imp_right (·.imp_left fun h ↦ by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr h
      · exact Bool.noConfusion (h.1.symm.trans hf))

/-- **The same for a run that fails.** -/
theorem once_fault [ProverAsm.Model.End.Repr.CallShape] (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hl : ListPlaced) (hm : MorePlaced) (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ValidInput x) (made : ProverX64V3Clmul.Shim.StartProgram x program)
    (hst : PublishStart b.rt tb off b.S x program bl x.rho σ H0 m) (hld : ExecLoaded (fun q ↦ callMine b.S m q ∨ HeldMem σ H0 q) σ m tb off) (hN : PoolUninit m.dmem → SetupsEnd Ef Ep b.rt tb off)
    {e : ExecError} (hrun : RunFails x program e) :
    ExecuteOnceSharedIn (fun st ↦ ListedStop Ef Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (faultRun e)
      (faultRepr Block) b.rt (S + segRunFrame + frameSize) x (fun q ↦ callMine b.S m q ∨ HeldMem σ H0 q) σ m := by
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  exact once_tied_fault_ends (Block := Block) hpl hps hkm c1 c2 c3 hst hld made hv hrun B.contracts B.df (envLookup_once hvar hget hge hst B.contracts h1 h3) h1 h2 h3 hf ⟨b.m0, Host.addrOf b.k⟩ hN

/-- **Such an end has 69 before it**, or the run read a cell that is never written. -/
theorem PlainEnd.goesTo69 [ProverAsm.Model.End.Repr.CallShape] {p q e P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} (h : PlainEnd r Block kp ke b tb off H0 x σ program bl m tp y es P ebl kbl q e) (hpq : p ≤ q)
    (o : Own r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p q) : GoesTo69 r Block kp ke b tb off x σ program bl m p y es P ebl kbl := fun hu ↦ by
  cases h with
  | built at69 _ _ _ _ _ _ _ => exact ⟨_, _, _, at69.run hpq o⟩
  | large at69 _ _ _ _ _ _ _ _ _ => exact ⟨_, _, _, at69.run hpq o⟩
  | unwritten reads _ _ _ _ _ _ => exact absurd hu reads.1

/-- **`call_endsTo69` for an entry that may have `TOPOLOGY` set** (`hT`), from the contract of `execute_once` for such calls. For `tp = true` this is a premise on the state at the entry; no caller is shown to meet it. -/
theorem call_endsTo69_from [ProverAsm.Model.End.Repr.CallShape] {tp : Bool} (hNp : ∀ {e : Execution (EntryTypes RunTrace Block)} {P : Nat}, N e P → e.mem.pages ≤ P)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks.
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution, with the call of `cpu::prove` at the place `c`, on the way from the entry `b`.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hs : ∀ n, c ≤ n → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n)) (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m) (htab : TablesBuilt m.dmem) (hT : tp = true → ∃ T, TopologyAt T m.dmem) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩)
    -- `execute_once`'s contract in this call, for a run that halts and for one that fails.
    (once : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es →
      ExecuteOnceSharedIn (fun st ↦ ListedStop (OrOff Et r) (OrOff Ep r) b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ((publishVocab tb off σ m m.dmem).topoIf tp) (ProverAsm.Model.End.Repr.callRepr.only (· = program))
        (oneRun (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) b.rt So x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m)
    (onceF : ∀ {e : ExecError}, RunFails x program e → ExecuteOnceSharedIn (fun st ↦ ListedStop (OrOff Ef r) (OrOff Ep r) b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program))
        (faultRun e) (faultRepr Block) b.rt So x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m)
    -- What the caller does after each error return at the place `f`.
    (next17 : ∀ {f : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es → y.1.unwrittenReads ≠ #[] → x.ReadsUnwritten →
      CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 17 f)
    (next18 : ∀ {f : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {ex : LeanVM.Semantics.Execution x.prog}, SerialRun x program m1 y es → y.1.unwrittenReads = #[] → x.execution = .ok ex → StackTooLarge Block program y es →
      CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 18 f)
    (nextF : ∀ {f pc : Nat} {ft : Exec.Fault} {e : ExecError}, x.execution = .error (pc, ft) → x.FaultsWith e.fault.code e.pc → (¬ x.ReadsUnwritten → faultStatus ft = some e.fault.code ∧ e.pc = pc) →
      CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e m (r f) → X e.fault.code f)
    -- The replay of an execution, and what is known at the build's start at the place `z`.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    (start : ∀ {z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}, (r z).pc = Host.addrOf (ke + 118) → BuildKnown b tb off x σB pi hold a (r z).data →
      ReadyState σB tb (tb + addrOf workerIdDtpoffLabel) off M (r z).data.dmem → MemSafe proveImageAll σB M → Y z σB pi hold a M) :
    CallEndsTo69 r Block N Et Ep Ef (LayoutStop r b.rt (execStack b) ke) kp ke b tb off (Hm m.dmem) X Y x σ program bl m c tp := by
  have b1 := B.build
  have b2 := B.once
  have K := runCode hl hm hke
  obtain ⟨_, hkx⟩ := K.executeWith
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hst : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m := publish_start A.pre A.shared hap hρ L.path
  -- the sizes of the program
  obtain ⟨p1, p2, p3⟩ := prog_size hv A.made
  have hlog : program.decoded.prog.length.log2 ≤ 31 := by
    have h0 : program.decoded.prog.length ≠ 0 := by rw [p2]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
    exact Nat.le_of_lt_succ ((Nat.log2_lt h0).2 (by omega))
  -- a result, with what the caller adds
  have full : ∀ {k}, ResultAt r Block N kp ke b tb off (Hm m.dmem) x σ program bl m c tp k → CallReached r Block N kp ke b tb off (Hm m.dmem) X Y x σ program bl m c tp k := fun {k} h ↦ by
    cases h with
    | built at23 at69 fits order pc args own known _ entry =>
      obtain ⟨_, h1, -⟩ := args.memory
      exact .built at23 at69 fits order pc args own known (start pc known h1.ready h1.safe) entry
    | large at23 at69 large order entry pc range own error ret _ =>
      obtain ⟨_, hser⟩ := at23.serial
      obtain ⟨_, hx⟩ := at69.halts
      exact .large at23 at69 large order entry pc range own error ret (next18 hser at69.read hx large ret)
    | unwritten at23 reads fails order entry own error ret _ =>
      obtain ⟨_, hser⟩ := at23.serial
      exact .unwritten at23 reads fails order entry own error ret (next17 hser reads.1 reads.2 ret)
    | fault order fails run allowed exact_ ret _ => exact .fault order fails run allowed exact_ ret (nextF fails allowed exact_ ret)
  have none : ∀ {k}, (∀ j, c ≤ j → j < k → ¬ ResultAt r Block N kp ke b tb off (Hm m.dmem) x σ program bl m c tp j) → ¬ ResultAt r Block N kp ke b tb off (Hm m.dmem) x σ program bl m c tp k → NoneYet (ResultAt r Block N kp ke b tb off (Hm m.dmem) x σ program bl m c tp) k := fun h1 h2 j hj h ↦
    (Nat.lt_or_eq_of_le hj).elim (fun hlt ↦ h1 j h.le hlt h) fun e ↦ h2 (e ▸ h)
  have hpass : Passed r c (fun _ ↦ True) (step1 Host.exe) := fun i _ P h ↦ have h := h ((hr.base i).trans hbase); ⟨((hr i).resolve_right fun h' ↦ h'.1 ⟨_, h⟩).2 P h, trivial⟩
  -- a run that halts
  have halt {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es)
      (hrd : (y.1.unwrittenReads ≠ #[] ∧ x.ReadsUnwritten ∧ ∃ pc ft, x.execution = .error (pc, ft)) ∨ (y.1.unwrittenReads = #[] ∧ ∃ ex, x.execution = .ok ex)) :
      CallEndsTo69 r Block N Et Ep Ef (LayoutStop r b.rt (execStack b) ke) kp ke b tb off (Hm m.dmem) X Y x σ program bl m c tp := by
    -- the first place with a result or a listed stop; the last premise says how a stop with no published run before it is on the way to 23
    have stop : ∀ {k}, c ≤ k → ListedStop Et Ep b tb off (r k) → CleanTo r Et Ep b tb off c k → NoneYet (ResultAt r Block N kp ke b tb off (Hm m.dmem) x σ program bl m c tp) k → ((¬ ∃ p, p ≤ k ∧ PublishedTo69 r Block N kp ke b tb off x σ program bl m c p) → Before23 r Block N kp ke b tb off Et Ep x σ program bl m c k) → CallEndsTo69 r Block N Et Ep Ef (LayoutStop r b.rt (execStack b) ke) kp ke b tb off (Hm m.dmem) X Y x σ program bl m c tp := fun {k} h1 h2 h3 h4 h5 ↦ by
      by_cases hp : ∃ p, p ≤ k ∧ PublishedTo69 r Block N kp ke b tb off x σ program bl m c p
      · obtain ⟨p, hpk, _, _, _, _, _, h, h'⟩ := hp
        exact .publishedStop h hpk h2 h3 h4 h'
      · exact .stopped h1 ⟨m1, hser⟩ h2 h3 h4 (fun j hj h ↦ hp ⟨j, hj, h⟩) (h5 hp)
    have ends : ∀ {n}, c ≤ n → (ResultAt r Block N kp ke b tb off (Hm m.dmem) x σ program bl m c tp n ∨ ListedStop Et Ep b tb off (r n)) → (∀ k, k ≤ n → (¬ ∃ p, p ≤ k ∧ PublishedTo69 r Block N kp ke b tb off x σ program bl m c p) → Before23 r Block N kp ke b tb off Et Ep x σ program bl m c k) → (CleanTo r Et Ep b tb off c n → NoneYet (ResultAt r Block N kp ke b tb off (Hm m.dmem) x σ program bl m c tp) n → CallEndsTo69 r Block N Et Ep Ef (LayoutStop r b.rt (execStack b) ke) kp ke b tb off (Hm m.dmem) X Y x σ program bl m c tp) → CallEndsTo69 r Block N Et Ep Ef (LayoutStop r b.rt (execStack b) ke) kp ke b tb off (Hm m.dmem) X Y x σ program bl m c tp := fun {n} hn h way last ↦ by
      obtain ⟨k, h1, h2, h3, h4⟩ := first_place (A := ResultAt r Block N kp ke b tb off (Hm m.dmem) x σ program bl m c tp) (B := fun k ↦ ListedStop Et Ep b tb off (r k)) hn h
      have hcl : CleanTo r Et Ep b tb off c k := fun j hj hlt ↦ (h4 j hj hlt).2
      rcases h3 with h3 | ⟨h3, h5⟩
      · exact .reached (full h3) (fun _ ↦ hcl) fun ⟨_, h⟩ ↦ (serial_not_fails hser h).elim
      have hno := none (fun j hj hlt ↦ (h4 j hj hlt).1) h5
      rcases Nat.lt_or_eq_of_le h2 with - | rfl
      · exact stop h1 h3 hcl hno (way k h2)
      · exact last hcl hno
    have stopEnds : ∀ {n}, c ≤ n → ListedStop Et Ep b tb off (r n) → (∀ k, k ≤ n → (¬ ∃ p, p ≤ k ∧ PublishedTo69 r Block N kp ke b tb off x σ program bl m c p) → Before23 r Block N kp ke b tb off Et Ep x σ program bl m c k) → CallEndsTo69 r Block N Et Ep Ef (LayoutStop r b.rt (execStack b) ke) kp ke b tb off (Hm m.dmem) X Y x σ program bl m c tp := fun hn h way ↦ ends hn (.inr h) way fun h1 h2 ↦ stop hn h h1 h2 (way _ (Nat.le_refl _))
    have reached : ∀ {n}, ResultAt r Block N kp ke b tb off (Hm m.dmem) x σ program bl m c tp n → (∀ k, k ≤ n → (¬ ∃ p, p ≤ k ∧ PublishedTo69 r Block N kp ke b tb off x σ program bl m c p) → Before23 r Block N kp ke b tb off Et Ep x σ program bl m c k) → CallEndsTo69 r Block N Et Ep Ef (LayoutStop r b.rt (execStack b) ke) kp ke b tb off (Hm m.dmem) X Y x σ program bl m c tp := fun h way ↦ ends h.le (.inl h) way fun h1 h2 ↦ (h2 _ (Nat.le_refl _) h).elim
    obtain ⟨hml, hrl⟩ := run_sizes hv A.made hser (Array.replicate program.decoded.prog.length 0) (Array.replicate (ProverAsm.Model.Segments.toExecution y).mem.len 0)
    have hrho : (reg m .r9).toNat = x.rho := A.pre.2.2.2.2.2.2.2.2.2.1
    have G := legSteps_place (Stp := fun st ↦ ListedStop (OrOff Et r) (OrOff Ep r) b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st)
      (B := fun d u ↦ ∃ n, (StopInCall r AllocAbort (Kraken.label! layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d) (LayoutBack b.rt (execStack b) d) u n ∧ LayoutNamedStop (r u).data (r n)) ∧ Along r (fun _ ↦ True) u n) hr hkp hke K.layout.code (hrho ▸ hρ) hpass
    rcases along_seg (publish_to_entry_back_from (N := N) K B hkp hkx hNp A hst hT (once hser) G.entry G.executor G.afterExec G.afterCopy G.okRun G.copy hlib.1 (by omega) hlog hml (hrl _ rfl)) (Nat.le_refl c) hc with ⟨p, hcp, o23, h⟩ | ⟨u, h1, o, n, h2, h3⟩
    swap
    · have h3 := listed (hs _ (h1.trans h2)) h3
      exact stopEnds (h1.trans h2) h3 fun _ hk _ ↦ .inr ⟨u, n, h2, hk, o.1, h3⟩
    rcases h with h | ⟨P, ebl, kbl, σO, HO, hNP, h23, h⟩
    · have h := listed (hs _ hcp) h
      exact stopEnds hcp h fun _ hk _ ↦ .inr ⟨p, p, Nat.le_refl _, hk, o23.1, h⟩
    have A23 : RunAt23 r Block N kp b tb off x σ program bl m c p y es P ebl kbl := ⟨hcp, ⟨m1, hser⟩, hNP, ⟨σO, HO, h23⟩, o23.1⟩
    -- each place is after 23 or before it
    have way : ∀ {n : Nat}, GoesTo69 r Block kp ke b tb off x σ program bl m p y es P ebl kbl → ∀ k, k ≤ n → (¬ ∃ p, p ≤ k ∧ PublishedTo69 r Block N kp ke b tb off x σ program bl m c p) → Before23 r Block N kp ke b tb off Et Ep x σ program bl m c k := fun h k _ hno ↦
      have G : PublishedTo69 r Block N kp ke b tb off x σ program bl m c p := ⟨y, es, P, ebl, kbl, A23, h⟩
      .inl ⟨p, Nat.lt_of_not_le fun hle ↦ hno ⟨p, hle, G⟩, G⟩
    rcases along_seg h hcp rfl with ⟨q, hpq, oq, mx, σ1, H1, hq, ha, he, hat, E0, hkb, hafter⟩ | ⟨_, -, -, h⟩
    swap
    · exact h.elim
    rcases end_from_entry (hNp hNP) hl hm hke hkp L E B hv hρ hr hbase A htab hser hq h23.nodup ha he hat E0 hkb hafter hrd hrep with ⟨k, h⟩ | ⟨d, z, σL, HL, h69, hdz, h⟩
    · exact reached (h.reached A23 hpq oq.1) (way (h.goesTo69 hpq oq.1))
    · have A69 := h69.run hpq oq.1
      exact ends (hcp.trans (hpq.trans (h69.order.trans hdz))) (.inr (.inl (layoutStop_abort h))) (way fun _ ↦ ⟨d, σL, HL, A69⟩) (.layoutStop A23 A69 hdz h)
  rcases hx : x.execution with ⟨pc, ft⟩ | ex
  swap
  · obtain ⟨m1, y, es, hser, hread⟩ := serialRun_of_execute hv A.made hx
    exact halt hser (.inr ⟨hread, ex, hx⟩)
  rcases faultRun_of_fails hv A.made hx with ⟨m1, y, es, hser, hne, hU⟩ | hfault
  · exact halt hser (.inl ⟨hne, hU, pc, ft, hx⟩)
  -- a run that fails
  obtain ⟨e, hrun, hal, hex⟩ : ∃ e, RunFails x program e ∧ x.FaultsWith e.fault.code e.pc ∧ (¬ x.ReadsUnwritten → faultStatus ft = some e.fault.code ∧ e.pc = pc) := by
    rcases hfault with hlarge | ⟨m1, e, h, hal, hex⟩
    · have hF := execution_of_frame hv (hlarge.trans_eq (mainFrame_onePlan hv A.made))
      rw [hx] at hF
      cases hF
      exact ⟨⟨0, .outOfMemory⟩, .inr ⟨hlarge, rfl⟩, ⟨by decide, by decide, .inl ⟨0, .outOfMemory, hx, rfl, rfl⟩⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
    · exact ⟨e, .inl ⟨m1, h⟩, hal, hex⟩
  obtain ⟨n, hcn, h⟩ := (publish_fault hkp hkx A hst (onceF hrun) hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by omega) (by omega)).along_trace hr hbase hc
  obtain ⟨k, h1, -, h3, h4⟩ := first_place (A := ResultAt r Block N kp ke b tb off (Hm m.dmem) x σ program bl m c tp) (B := fun k ↦ ListedStop Ef Ep b tb off (r k)) hcn (h.imp (fun h ↦ .fault hcn hx hrun hal hex h trivial) (listed (hs _ hcn)))
  have hcl : CleanTo r Ef Ep b tb off c k := fun j hj hlt ↦ (h4 j hj hlt).2
  rcases h3 with h3 | ⟨h3, h5⟩
  · exact .reached (full h3) (fun ⟨_, _, _, h⟩ ↦ (serial_not_fails h hrun).elim) fun _ ↦ hcl
  · exact .faultStop h1 ⟨pc, ft, hx⟩ hrun h3 hcl (none (fun j hj hlt ↦ (h4 j hj hlt).1) h5)

/-- **It gives `CallEnds`**: where a 23 is at or before the stop, whatever follows it, the case is `publishedStop`. -/
theorem CallEndsTo69.ends [ProverAsm.Model.End.Repr.CallShape] (h : CallEndsTo69 r Block N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp) : CallEnds r Block N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp := by
  cases h with
  | reached at_ clean cleanF => exact .reached at_ clean cleanF
  | layoutStop at23 at69 order stop first before => exact .layoutStop at23 at69 order stop first before
  | publishedStop at23 order stop first before _ => exact .publishedStop at23 order stop first before
  | @stopped n _ _ order serial stop first before _ _ =>
    by_cases hp : ∃ p, p ≤ n ∧ PublishedBy r Block N kp b tb off x σ program bl m c p
    · obtain ⟨p, hpn, _, _, _, _, _, h⟩ := hp
      exact .publishedStop h hpn stop first before
    · exact .stopped order serial stop first before fun j hj h ↦ hp ⟨j, hj, h⟩
  | faultStop order fails run stop first before => exact .faultStop order fails run stop first before

/-- **`call_ends` for an entry that may have `TOPOLOGY` set** (`hT`), from the contract of `execute_once` for such calls. For `tp = true` this is a premise on the state at the entry; no caller is shown to meet it. -/
theorem call_ends_from [ProverAsm.Model.End.Repr.CallShape] {tp : Bool} (hNp : ∀ {e : Execution (EntryTypes RunTrace Block)} {P : Nat}, N e P → e.mem.pages ≤ P)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks.
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution, with the call of `cpu::prove` at the place `c`, on the way from the entry `b`.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hs : ∀ n, c ≤ n → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n)) (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m) (htab : TablesBuilt m.dmem) (hT : tp = true → ∃ T, TopologyAt T m.dmem) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩)
    -- `execute_once`'s contract in this call, for a run that halts and for one that fails.
    (once : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es →
      ExecuteOnceSharedIn (fun st ↦ ListedStop (OrOff Et r) (OrOff Ep r) b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ((publishVocab tb off σ m m.dmem).topoIf tp) (ProverAsm.Model.End.Repr.callRepr.only (· = program))
        (oneRun (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) b.rt So x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m)
    (onceF : ∀ {e : ExecError}, RunFails x program e → ExecuteOnceSharedIn (fun st ↦ ListedStop (OrOff Ef r) (OrOff Ep r) b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program))
        (faultRun e) (faultRepr Block) b.rt So x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m)
    -- What the caller does after each error return at the place `f`.
    (next17 : ∀ {f : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es → y.1.unwrittenReads ≠ #[] → x.ReadsUnwritten →
      CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 17 f)
    (next18 : ∀ {f : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {ex : LeanVM.Semantics.Execution x.prog}, SerialRun x program m1 y es → y.1.unwrittenReads = #[] → x.execution = .ok ex → StackTooLarge Block program y es →
      CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 18 f)
    (nextF : ∀ {f pc : Nat} {ft : Exec.Fault} {e : ExecError}, x.execution = .error (pc, ft) → x.FaultsWith e.fault.code e.pc → (¬ x.ReadsUnwritten → faultStatus ft = some e.fault.code ∧ e.pc = pc) →
      CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e m (r f) → X e.fault.code f)
    -- The replay of an execution, and what is known at the build's start at the place `z`.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    (start : ∀ {z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}, (r z).pc = Host.addrOf (ke + 118) → BuildKnown b tb off x σB pi hold a (r z).data →
      ReadyState σB tb (tb + addrOf workerIdDtpoffLabel) off M (r z).data.dmem → MemSafe proveImageAll σB M → Y z σB pi hold a M) :
    CallEnds r Block N Et Ep Ef (LayoutStop r b.rt (execStack b) ke) kp ke b tb off (Hm m.dmem) X Y x σ program bl m c tp :=
  (call_endsTo69_from hNp hl hm hke hkp L E B hv hρ hr hbase hs A hap htab hT hc once onceF next17 next18 nextF hrep start).ends

/-- **What one given execution comes to from a call of `cpu::prove`**, for a valid input and a rate of 1 to 4. -/
theorem call_ends [ProverAsm.Model.End.Repr.CallShape] (hNp : ∀ {e : Execution (EntryTypes RunTrace Block)} {P : Nat}, N e P → e.mem.pages ≤ P)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks.
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution, with the call of `cpu::prove` at the place `c`, on the way from the entry `b`.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hs : ∀ n, c ≤ n → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n)) (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m) (htab : TablesBuilt m.dmem) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩)
    -- `execute_once`'s contract in this call, for a run that halts and for one that fails.
    (once : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es →
      ExecuteOnceSharedIn (fun st ↦ ListedStop (OrOff Et r) (OrOff Ep r) b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program))
        (oneRun (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) b.rt So x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m)
    (onceF : ∀ {e : ExecError}, RunFails x program e → ExecuteOnceSharedIn (fun st ↦ ListedStop (OrOff Ef r) (OrOff Ep r) b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program))
        (faultRun e) (faultRepr Block) b.rt So x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m)
    -- What the caller does after each error return at the place `f`.
    (next17 : ∀ {f : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es → y.1.unwrittenReads ≠ #[] → x.ReadsUnwritten →
      CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 17 f)
    (next18 : ∀ {f : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {ex : LeanVM.Semantics.Execution x.prog}, SerialRun x program m1 y es → y.1.unwrittenReads = #[] → x.execution = .ok ex → StackTooLarge Block program y es →
      CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 18 f)
    (nextF : ∀ {f pc : Nat} {ft : Exec.Fault} {e : ExecError}, x.execution = .error (pc, ft) → x.FaultsWith e.fault.code e.pc → (¬ x.ReadsUnwritten → faultStatus ft = some e.fault.code ∧ e.pc = pc) →
      CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e m (r f) → X e.fault.code f)
    -- The replay of an execution, and what is known at the build's start at the place `z`.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    (start : ∀ {z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}, (r z).pc = Host.addrOf (ke + 118) → BuildKnown b tb off x σB pi hold a (r z).data →
      ReadyState σB tb (tb + addrOf workerIdDtpoffLabel) off M (r z).data.dmem → MemSafe proveImageAll σB M → Y z σB pi hold a M) :
    CallEnds r Block N Et Ep Ef (LayoutStop r b.rt (execStack b) ke) kp ke b tb off (Hm m.dmem) X Y x σ program bl m c :=
  call_ends_from (tp := false) hNp hl hm hke hkp L E B hv hρ hr hbase hs A hap htab nofun hc once onceF next17 next18 nextF hrep start

/-- **What one given execution comes to from a call of `cpu::prove`**, for a valid input and a rate of 1 to 4. -/
theorem call_endsTo69 [ProverAsm.Model.End.Repr.CallShape] (hNp : ∀ {e : Execution (EntryTypes RunTrace Block)} {P : Nat}, N e P → e.mem.pages ≤ P)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks.
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution, with the call of `cpu::prove` at the place `c`, on the way from the entry `b`.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hs : ∀ n, c ≤ n → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n)) (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m) (htab : TablesBuilt m.dmem) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩)
    -- `execute_once`'s contract in this call, for a run that halts and for one that fails.
    (once : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es →
      ExecuteOnceSharedIn (fun st ↦ ListedStop (OrOff Et r) (OrOff Ep r) b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program))
        (oneRun (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) (pagedReprOf Block N) b.rt So x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m)
    (onceF : ∀ {e : ExecError}, RunFails x program e → ExecuteOnceSharedIn (fun st ↦ ListedStop (OrOff Ef r) (OrOff Ep r) b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) (publishVocab tb off σ m m.dmem) (ProverAsm.Model.End.Repr.callRepr.only (· = program))
        (faultRun e) (faultRepr Block) b.rt So x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m)
    -- What the caller does after each error return at the place `f`.
    (next17 : ∀ {f : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es → y.1.unwrittenReads ≠ #[] → x.ReadsUnwritten →
      CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 17 f)
    (next18 : ∀ {f : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {ex : LeanVM.Semantics.Execution x.prog}, SerialRun x program m1 y es → y.1.unwrittenReads = #[] → x.execution = .ok ex → StackTooLarge Block program y es →
      CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 18 f)
    (nextF : ∀ {f pc : Nat} {ft : Exec.Fault} {e : ExecError}, x.execution = .error (pc, ft) → x.FaultsWith e.fault.code e.pc → (¬ x.ReadsUnwritten → faultStatus ft = some e.fault.code ∧ e.pc = pc) →
      CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e m (r f) → X e.fault.code f)
    -- The replay of an execution, and what is known at the build's start at the place `z`.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    (start : ∀ {z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}, (r z).pc = Host.addrOf (ke + 118) → BuildKnown b tb off x σB pi hold a (r z).data →
      ReadyState σB tb (tb + addrOf workerIdDtpoffLabel) off M (r z).data.dmem → MemSafe proveImageAll σB M → Y z σB pi hold a M) :
    CallEndsTo69 r Block N Et Ep Ef (LayoutStop r b.rt (execStack b) ke) kp ke b tb off (Hm m.dmem) X Y x σ program bl m c :=
  call_endsTo69_from (tp := false) hNp hl hm hke hkp L E B hv hρ hr hbase hs A hap htab nofun hc once onceF next17 next18 nextF hrep start

/-- **For an input on which the statement's executor halts, the ends give `CallPublication`**: the published run with no listed stop before it, or the first listed stop. `hpow`: the tables of `g`'s powers at the call. -/
theorem CallEnds.publication [ProverAsm.Model.End.Repr.CallShape] {ex : LeanVM.Semantics.Execution x.prog} {tp : Bool} (h : CallEnds r Block N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp) (hpow : ProgramPowersAt σ m.dmem) (hx : x.execution = .ok ex) :
    CallPublication r Block N Et Ep Ly kp ke b tb off x σ program bl m c := by
  have stop : ∀ {n}, c ≤ n → ListedStop Et Ep b tb off (r n) → CallPublication r Block N Et Ep Ly kp ke b tb off x σ program bl m c := fun {n} hcn h ↦ by
    obtain ⟨k, h1, h2, h3, h4⟩ := first_place (A := fun k ↦ ∃ p d, PublishedAt r Block N Ly kp ke b tb off x σ program bl m c p d k) (B := fun k ↦ ListedStop Et Ep b tb off (r k)) hcn (.inr h)
    rcases h3 with ⟨p, d, h3⟩ | ⟨h3, h5⟩
    · exact .published h3 fun j hj hlt ↦ (h4 j hj hlt).2
    · refine .stopped h1 h3 (fun j hj hlt ↦ (h4 j hj hlt).2) fun p d z hz ↦ Nat.lt_of_not_le fun hle ↦ ?_
      have hcz : c ≤ z := by
        cases hz with
        | mk order => exact order.1.trans (order.2.1.trans order.2.2)
      exact (Nat.lt_or_eq_of_le hle).elim (fun hlt ↦ (h4 z hcz hlt).1 ⟨p, d, hz⟩) fun e ↦ h5 (e ▸ ⟨p, d, hz⟩)
  have run : ∀ {p d z P y es ebl kbl σL HL}, RunAt23 r Block N kp b tb off x σ program bl m c p y es P ebl kbl → RunAt69 r Block kp ke b tb off x σ program bl m p d y es P ebl kbl σL HL → d ≤ z → CleanTo r Et Ep b tb off c z →
      (((((r z).pc = Host.addrOf (ke + 118) ∧ ∃ σB a, EntryImage.AtBuildStart b.rt tb off (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ m σL (r d).data σB HL a (r z).data) ∨
          (r z).pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc (r d).data (r z).data) ∧ Own r (OnTo118 ke) (Kraken.label! layoutOfLabel) (Host.addrOf (ke + 104)) d z) ∨ Ly (r d).data d z) →
      CallPublication r Block N Et Ep Ly kp ke b tb off x σ program bl m c := fun h1 h2 hdz hcl h ↦ by
    obtain ⟨σO, HO, h23⟩ := h1.at_
    exact .published (.mk ⟨h1.order, h2.order, hdz⟩ hpow h1.serial h1.pages h23 h1.own h2.pc h2.at_ h2.own h) hcl
  have halts : ∀ {y es p P ebl kbl}, RunAt23 r Block N kp b tb off x σ program bl m c p y es P ebl kbl → ∃ m1 y es, SerialRun x program m1 y es := fun h ↦ by
    obtain ⟨m1, h⟩ := h.serial
    exact ⟨m1, _, _, h⟩
  cases h with
  | reached h clean _ =>
    cases h with
    | built at23 at69 _ order pc args own _ _ => exact run at23 at69 order (clean (halts at23)) (.inl ⟨.inl ⟨pc, _, _, args.args⟩, own⟩)
    | large at23 at69 _ order _ pc range own _ _ _ => exact run at23 at69 order.2.2.1 (fun j h1 h2 ↦ clean (halts at23) j h1 (Nat.lt_of_lt_of_le h2 (order.2.2.2.1.trans order.2.2.2.2))) (.inl ⟨.inr ⟨pc, range⟩, own⟩)
    | unwritten _ _ fails _ _ _ _ _ _ =>
      obtain ⟨_, _, h⟩ := fails
      cases hx.symm.trans h
    | fault _ fails _ _ _ _ _ => cases hx.symm.trans fails
  | layoutStop at23 at69 order h first _ => exact run at23 at69 order first (.inr h)
  | publishedStop at23 order h _ _ => exact stop (at23.order.trans order) h
  | stopped order _ h _ _ _ => exact stop order h
  | faultStop _ fails _ _ _ _ =>
    obtain ⟨_, _, h⟩ := fails
    cases hx.symm.trans h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.not_published
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_run
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_fault
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_endsTo69_from
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallEndsTo69.ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_ends_from
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallEnds.publication
