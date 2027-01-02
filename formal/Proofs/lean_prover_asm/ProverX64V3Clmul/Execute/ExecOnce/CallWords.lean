module

public import ProverX64V3Clmul.Execute.ExecOnce.ProgramEnds
public import ProverX64V3Clmul.Shim.P08.PublicationWords
import ProverAsm.Heavy

/-!
# One call of `cpu::prove` on every path, with the words of P.08 where the run is published (x86-64)

`r` is one execution with a call of `cpu::prove` at its place `c`, on a valid input, at a rate of 1 to 4. **`CallWords`** says what comes, in one of eight cases. A run that the serial interpreter completes and a run that fails are cases of the same text:

| the run of the program | the case | what `r` has after `c`, in this order |
|---|---|---|
| completes, each read written | `built` | the words at 23, 69 and 118; the stack fits |
| completes, each read written | `large` | the words at 23 and 69, the range error at 112, the return of `cpu::prove` with 18 |
| completes, with a read of a cell that is never written | `unwritten` | the words at 23, the return of `cpu::prove` with 17 |
| fails, or its main frame alone is too large | `fault` | the return of `cpu::prove` with the fault |
| completes | `layoutStop` | the words at 23 and 69, a failed allocation in the call of `layout_of` |
| completes | `publishedStop` | the words at 23, and a listed stop; also the words at 69 if each read was written |
| completes | `stopped` | a listed stop on the way to 23 |
| fails | `faultStop` | a listed stop |

In the first four cases no listed stop is before the end. In the other four the stop is the first one, and no result of the call is at or before it.

- **`callWords_of_ends`**: `CallEndsTo69` gives it. No walk is made: `completed_of` gives `Completed` from the serial run of each case, and `publishedWords_of`, `layoutWords_of`, `buildWords_of` give the words;
- **`program_call_words`**: for a Rust caller's call, with the premises of `program_ends`.

`PublishedCall` (`ProgramWords.lean`) is a corollary, for a run that is given.

`N`: the page counts that are allowed for a run. `program_call_words` has `PagesOf`, the serial run's count or one more. With the serial run's count alone the words are those of the text of P.08.

**Not here**: a rate that is not taken (16) and an input that `start` refuses (4), which come before this call (`PublicationEnds`). That 23, 69, 118 or 112 are first arrivals. What follows 118. For a run that fails, whether `r` is at 23.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput faultStatus)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Orch (Execution)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (NoneYet OnTo69 OrOff Own SetupsEnd Trace)
open ProverX64V3Clmul.Wave0 (Completed publishedRun PublishedWords LayoutWords BuildWords BuildWordsOn)

@[expose] public section

/-- **23 at the place `p` with the words of the text**, for the serial run `y`, `es` in `P` pages. -/
structure Words23 [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (N : Execution (EntryTypes RunTrace Unit) → Nat → Prop) (kp : Nat) (rt : Runtime) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c p : Nat)
    (y : WalkState GPow) (es : List Emit) (P : Nat) (ebl kbl : List HeapBlock) : Prop where
  order : c ≤ p
  completed : Completed x program y es
  pages : N (publishedRun program y es) P
  words : PublishedWords kp rt σ x bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl (r p)

/-- **69 at the place `d` with the words of the text**, after 23 at `p`, with the same run in the same blocks. Each read of it was written, and the statement's executor halts. `own`: the only call on the way from 23 is `memcpy`, and it returns. -/
structure Words69 [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (m : MachineData) (p d : Nat)
    (y : WalkState GPow) (es : List Emit) (P : Nat) (ebl kbl : List HeapBlock) (σL : RtState) : Prop where
  order : p ≤ d
  read : (publishedRun program y es).unconstrainedReads = []
  halts : ∃ ex, x.execution = .ok ex
  words : LayoutWords ke (execStack b) b.rt σ x program m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL (r d)
  own : Own r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p d

/-- **What the execution `r` comes to from its call of `cpu::prove` at the place `c`, on every path** (see the table above). `Et`, `Ep`: the allowed ends of the setups of `TOPOLOGY` and `POOL`, `Ef`: of `TOPOLOGY`'s for a run that fails. `Ly`, `X`, `Y`, `tp`: as in `CallEndsTo69`. -/
inductive CallWords [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (N : Execution (EntryTypes RunTrace Unit) → Nat → Prop) (Et Ep Ef : MachineState → Prop) (Ly : MachineData → Nat → Nat → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat)
    (H0 : BitVec 64 → Prop) (X : Nat → Nat → Prop) (Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) (tp : Bool) : Prop
  /-- **The build's start.** `known`, `ready`: the build's precondition there, and what the caller adds. -/
  | built {p d z P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} {σL σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}
      (at23 : Words23 r N kp b.rt x σ program bl m c p y es P ebl kbl) (at69 : Words69 r kp ke b x σ program m p d y es P ebl kbl σL) (order : d ≤ z)
      (at118 : BuildWordsOn ke (execStack b) b.rt σ tb off x program bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL (r d) (r z))
      (fits : ¬ StackTooLarge Unit program y es) (known : BuildKnown b tb off x σB pi hold a (r z).data) (ready : Y z σB pi hold a M) (clean : CleanTo r Et Ep b tb off c z) : CallWords r N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp
  /-- **Status 18, the proof's stack is too large**: 112 at `w`, `cpu::prove`'s return at `f`. -/
  | large {p d w f P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} {σL : RtState}
      (at23 : Words23 r N kp b.rt x σ program bl m c p y es P ebl kbl) (at69 : Words69 r kp ke b x σ program m p d y es P ebl kbl σL) (order : d ≤ w ∧ w ≤ f)
      (at112 : (r w).pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc (r d).data (r w).data) (large : StackTooLarge Unit program y es)
      (ret : CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ H0 x program (serialExec (Block := Unit) program y es) ⟨y.2.2.toList⟩ m (r f)) (after : X 18 f) (clean : CleanTo r Et Ep b tb off c f) : CallWords r N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp
  /-- **Status 17, a read of a cell that is never written**: `cpu::prove`'s return at `f`. The statement's executor fails. -/
  | unwritten {p f P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} (at23 : Words23 r N kp b.rt x σ program bl m c p y es P ebl kbl) (order : p ≤ f)
      (reads : (publishedRun program y es).unconstrainedReads ≠ [] ∧ x.ReadsUnwritten) (fails : ∃ pc ft, x.execution = .error (pc, ft))
      (ret : CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tp) b.rt b.S σ H0 x program (serialExec (Block := Unit) program y es) ⟨y.2.2.toList⟩ m (r f)) (after : X 17 f) (clean : CleanTo r Et Ep b tb off c f) : CallWords r N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp
  /-- **A fault `e` that the statement allows**, a main frame that is too large among them; if the input reads no unwritten cell, it is the statement's `ft` at `pc`. `cpu::prove`'s return at `f`. -/
  | fault {f pc : Nat} {ft : Exec.Fault} {e : ExecError} (order : c ≤ f) (fails : x.execution = .error (pc, ft)) (run : RunFails x program e) (allowed : x.FaultsWith e.fault.code e.pc) (exact_ : ¬ x.ReadsUnwritten → faultStatus ft = some e.fault.code ∧ e.pc = pc)
      (ret : CpuFaultReturn Unit (publishVocab tb off σ m m.dmem) b.rt b.S σ H0 x program e m (r f)) (after : X e.fault.code f) (clean : CleanTo r Ef Ep b tb off c f) : CallWords r N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp
  /-- A failed allocation in the call of `layout_of`, at `z`. -/
  | layoutStop {p d z P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} {σL : RtState} (at23 : Words23 r N kp b.rt x σ program bl m c p y es P ebl kbl) (at69 : Words69 r kp ke b x σ program m p d y es P ebl kbl σL) (order : d ≤ z)
      (stop : Ly (r d).data d z) (first : CleanTo r Et Ep b tb off c z) (before : NoneYet (ResultAt r Unit N kp ke b tb off H0 x σ program bl m c tp) z) : CallWords r N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp
  /-- The first listed stop, at `n`, after 23 at `p`. If each read was written, `r` comes to 69 with the words, before the stop or after it. A stop before 69 is in the call of `memcpy` (`Words69.own`, `listed_in_memcpy`), if no other label of the loaded program is at a stop entry (`LabelsAlone stopLabels`). -/
  | publishedStop {p n P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} (at23 : Words23 r N kp b.rt x σ program bl m c p y es P ebl kbl) (order : p ≤ n) (stop : ListedStop Et Ep b tb off (r n)) (first : CleanTo r Et Ep b tb off c n)
      (before : NoneYet (ResultAt r Unit N kp ke b tb off H0 x σ program bl m c tp) n) (to69 : (publishedRun program y es).unconstrainedReads = [] →
        ∃ d σL, Words69 r kp ke b x σ program m p d y es P ebl kbl σL) : CallWords r N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp
  /-- The first listed stop, at `n`, on the way to 23, for a run that completes. No place at or before it has a published run from which `r` goes on to 69. -/
  | stopped {n : Nat} {y : WalkState GPow} {es : List Emit} (completed : Completed x program y es) (order : c ≤ n) (stop : ListedStop Et Ep b tb off (r n)) (first : CleanTo r Et Ep b tb off c n)
      (before : NoneYet (ResultAt r Unit N kp ke b tb off H0 x σ program bl m c tp) n) (unpublished : NoneYet (PublishedTo69 r Unit N kp ke b tb off x σ program bl m c) n) (way : Before23 r Unit N kp ke b tb off Et Ep x σ program bl m c n) : CallWords r N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp
  /-- The first listed stop, at `n`, for a run that fails. -/
  | faultStop {n : Nat} {e : ExecError} (fails : ∃ pc ft, x.execution = .error (pc, ft)) (run : RunFails x program e) (order : c ≤ n) (stop : ListedStop Ef Ep b tb off (r n)) (first : CleanTo r Ef Ep b tb off c n)
      (before : NoneYet (ResultAt r Unit N kp ke b tb off H0 x σ program bl m c tp) n) : CallWords r N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp

end

public section

variable [Host] {r : Nat → MachineState} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke T : Nat} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {Et Ep Ef : MachineState → Prop} {rt : Runtime} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {H : BitVec 64 → Prop} {m : MachineData}

/-- **`CallWords` from the ends of the call.** `hNp`: an allowed page count is at least the run's. -/
theorem callWords_of_ends [ProverAsm.Model.End.Repr.CallShape] {N : Execution (EntryTypes RunTrace Unit) → Nat → Prop} (hNp : ∀ {e : Execution (EntryTypes RunTrace Unit)} {P : Nat}, N e P → e.mem.pages ≤ P) {b : ProverX64V3Clmul.Shim.Ctx} {Ly : MachineData → Nat → Nat → Prop} {H0 : BitVec 64 → Prop} {X : Nat → Nat → Prop}
    {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop} {c Sp : Nat} {tp : Bool} (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program)
    (hpre : ProverX64V3Clmul.Shim.CpuProvePreGot ProverAsm.Model.End.Repr.callRepr b.rt Sp σ x program bl x.rho m) (h : CallEndsTo69 r Unit N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp) : CallWords r N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp := by
  have run : ∀ {p P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock}, RunAt23 r Unit N kp b tb off x σ program bl m c p y es P ebl kbl → ∃ m1 y es, SerialRun x program m1 y es := fun h ↦
    let ⟨m1, h'⟩ := h.serial; ⟨m1, _, _, h'⟩
  have w23 : ∀ {p P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock}, RunAt23 r Unit N kp b tb off x σ program bl m c p y es P ebl kbl → Words23 r N kp b.rt x σ program bl m c p y es P ebl kbl := fun h ↦
    let ⟨_, hs⟩ := h.serial
    let ⟨_, _, h'⟩ := h.at_
    ⟨h.order, Wave0.completed_of hv hsp hs, h.pages, Wave0.publishedWords_of_on hv hsp hpre h'⟩
  have w69 : ∀ {p d P : Nat} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} {σL : RtState} {HL : BitVec 64 → Prop}, RunAt69 r Unit kp ke b tb off x σ program bl m p d y es P ebl kbl σL HL → Words69 r kp ke b x σ program m p d y es P ebl kbl σL := fun h ↦
    ⟨h.order, Array.toList_eq_nil_iff.2 h.read, h.halts, Wave0.layoutWords_of_on hv hsp hpre h.pc h.at_, h.own⟩
  cases h with
  | reached hz clean cleanF =>
    cases hz with
    | built h23 h69 fits order pc args _ known ready =>
      have w := w23 h23
      exact .built w (w69 h69) order (Wave0.buildWords_of_on hv hsp hpre w.completed (hNp h23.pages) (w69 h69).read pc h69.at_ args.args) fits known ready (clean (run h23))
    | large h23 h69 large order _ pc range _ _ ret after => exact .large (w23 h23) (w69 h69) ⟨order.2.2.1, order.2.2.2.1.trans order.2.2.2.2⟩ ⟨pc, range⟩ large ret after (clean (run h23))
    | unwritten h23 reads fails order _ _ _ ret after => exact .unwritten (w23 h23) (order.1.trans (order.2.1.trans order.2.2)) ⟨fun h ↦ reads.1 (Array.toList_eq_nil_iff.1 h), reads.2⟩ fails ret after (clean (run h23))
    | fault order fails run allowed exact_ ret after => exact .fault order fails run allowed exact_ ret after (cleanF ⟨_, run⟩)
  | layoutStop h23 h69 order stop first before => exact .layoutStop (w23 h23) (w69 h69) order stop first before
  | publishedStop h23 order stop first before to69 =>
    exact .publishedStop (w23 h23) order stop first before fun hu ↦ let ⟨d, σL, _, h⟩ := to69 (Array.toList_eq_nil_iff.1 hu); ⟨d, σL, w69 h⟩
  | stopped order serial stop first before unpublished way =>
    obtain ⟨_, hs⟩ := serial
    exact .stopped (Wave0.completed_of hv hsp hs) order stop first before unpublished way
  | faultStop order fails run stop first before => exact .faultStop fails run order stop first before

/-- **A Rust caller's call of `cpu::prove` on every path**, for one given execution. `T`: the stack below the call.  For the program in the layout `shape`. -/
theorem program_call_words_on [shape : ProverAsm.Model.End.Repr.CallShape]
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off) :
    CallWords r PagesOf Et Ep Et (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolStartAt r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 false :=
  callWords_of_ends (b := progCtx kp rt T σ m) (fun h ↦ h.1) hv hM I.pre (program_ends_on (Block := Unit) hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0 hN)

/-- **A Rust caller's call of `cpu::prove` on every path**, for one given execution. `T`: the stack below the call.  The C entry's layout (`shimShape`): `program_call_words_on`. -/
theorem program_call_words
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off) :
    CallWords r PagesOf Et Ep Et (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolStartAt r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 false :=
  program_call_words_on hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0 hN


end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.callWords_of_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_call_words_on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_call_words
