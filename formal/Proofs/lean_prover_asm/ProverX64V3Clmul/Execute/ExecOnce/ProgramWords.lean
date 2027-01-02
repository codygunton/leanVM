module

public import ProverX64V3Clmul.Execute.ExecOnce.CallWords
public import ProverX64V3Clmul.Execute.ExecOnce.StopToLayout
import ProverAsm.Model.Segments.SegEmitsMore
import ProverAsm.Model.Segments.CountsHit
import ProverAsm.Heavy

/-!
# P.08 on one given execution, with the words of its text (x86-64)

For the serial run `y`, `es` that is given (`Completed`), one execution `r` from `cpu::prove`'s entry:

- `AfterPublished`: after 23, where each read was written: 69 with the words (`LayoutWords`), then 118 with the words (`BuildWordsOn`, the frozen `BuildWords` for the program in the layout of `[CallShape]`), 112 with the range error, or a failed allocation in the call of `layout_of`; or a listed stop;
- **`PublishedCall`**: 23 with the words (`PublishedWords`) and `AfterPublished`; or a listed stop on the way to 23 (`Before23`). Each listed stop is the first one from the call on;
- **`CallWords.published`**: `CallWords`, the record of the call on every path, gives it for the run that is given; **`publishedCall_of_ends`**: so `CallEndsTo69` gives it; **`program_words_on`**: for a Rust caller's call, with the program in the layout `shape`; **`program_words`**: its case `shimShape`.

**The layout parameter** (P.08, `DECIDE.md` question 3). `shape : CallShape` is the memory layout of the caller's `Program` at `cpu::prove`'s entry: how its 216 bytes and its heap blocks hold the
instructions, hints, function ranges and source lines, with the laws the proofs read by. The conclusion names it at 118 (`BuildWordsOn`), so each layout is its own case; for the C entry's layout
`shimShape` the words are the frozen `BuildWords` word for word (`buildWordsOn_shim`, `rfl`), and `program_words`, `program_words_at`, `program_words_exact` follow from their `_on` forms. The parameter adds
no trust: no contract and no trusted file changes, and each layout needs its own premise `ProgramCall shape`. It does not say that the released binary's `Program` has any layout, or that the release runs
the pinned code.

The run, its lanes, their blocks and the page count `P` are the same at 23, 69 and 118.

`H0`, `tp`: the shared memory at the call, and if `TOPOLOGY` is set there; they are only in `ResultAt`.

**Weaker than `P08ExecutionPublication`:**
- `program_words` has the serial run's page count or one more (`PagesOf`); the text has the serial run's count. `N` is the choice: `program_words_exact` (`ProgramPages.lean`) has the exact count (`PagesExact`), under a condition on the serial run;
- the text has no stop between 23 and 69. Here `r` comes from 23 to 69 in each case (`AfterPublished` has the words at 69 always); a listed stop before 69 is at a state inside the call of `memcpy`, which returns.
  This place is said only under `LabelsAlone stopLabels`, `LabelsAlone poolEndLabels` and `TopoEndsOff`, facts on the loaded file;
- the text says that 23, 69, 118 and 112 are the first arrivals at their exits (`Before`). Here only their order on `r`, and no listed stop before them. The text speaks of a run by `Eventually`, this file of each execution `r`; that step is not in this file;
- with the ends `TopoOwn`, `PoolOwn` a listed stop can be the entry of a setup that does not return. That state is no `ColdStop`; for ends that are stop entries it is one;
- the stack for `layout_of` is `T - 3968` for the call's stack `T`. `program_words_at` (`ProgramWordsAt.lean`) has each smaller `Sl`, if the library's bounds hold at `Sl + 3968`;
- `LibDf` is a premise (in `ProveLibraryDf`): `bcmp` and the two setups return with the direction flag clear. Nothing here shows it for a real C library.

**Not here, but in `program_ends`:** the returns with 17, 18 or a fault; and at 118 the build's precondition (`known`, `ready`), which a caller that goes on needs.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (InCall NoneYet OrOff SetupsEnd Trace stopLabels)
open ProverX64V3Clmul.Wave0 (Completed publishedRun PublishedWords LayoutWords BuildWords BuildWordsOn)

@[expose] public section

/-- **After 23 at the place `p`**, for a run where each read was written, with `P` pages (a count that `N` allows), in the blocks `ebl`, `kbl`. `Ly d₀ d z`: a stop at `z` in the call of `layout_of` that `r` makes from the state `d₀` at its place `d`. -/
inductive AfterPublished [ProverAsm.Model.End.Repr.CallShape] [Host] (N : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Unit) → Nat → Prop) (r : Nat → MachineState) (Et Ep : MachineState → Prop) (Ly : MachineData → Nat → Nat → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (m : MachineData) (c : Nat) (H0 : BitVec 64 → Prop) (tp : Bool) (y : WalkState GPow) (es : List Emit) (p P : Nat) (ebl kbl : List HeapBlock) : Prop
  /-- 69 at `d`, then at `z` the build's start (118), the range error (112), or a stop in the call of `layout_of`. -/
  | layout {d z : Nat} {σL : RtState} (order : p ≤ d ∧ d ≤ z) (clean : CleanTo r Et Ep b tb off c z)
      (words : LayoutWords ke (execStack b) b.rt σ x program m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL (r d))
      (next : BuildWordsOn ke (execStack b) b.rt σ tb off x program bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL (r d) (r z) ∨
        ((r z).pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc (r d).data (r z).data) ∨ Ly (r d).data d z) : AfterPublished N r Et Ep Ly kp ke b tb off x σ program bl m c H0 tp y es p P ebl kbl
  /-- **69 at `d`, and the first listed stop at `n`.** No result of the call (118, or a return with an error: `ResultAt`) is at or before the stop. If the stop is before 69, it is at a state inside the call of `memcpy`, which returns (`inCopy`). `LabelsAlone stopLabels`: no other label of the loaded program is at a stop entry; `poolEndLabels`: nor at one of three functions of std at which `POOL`'s setup can end; `TopoEndsOff`: the code before 69 is at no function at which `TOPOLOGY`'s can end. -/
  | stopped {n d : Nat} {σL : RtState} (order : p ≤ n ∧ p ≤ d) (words : LayoutWords ke (execStack b) b.rt σ x program m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL (r d))
      (inCopy : LabelsAlone stopLabels → LabelsAlone poolEndLabels → TopoEndsOff kp ke → n < d → InCall r (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p d n) (stop : ListedStop Et Ep b tb off (r n)) (first : CleanTo r Et Ep b tb off c n)
      (before : NoneYet (ResultAt r Unit N kp ke b tb off H0 x σ program bl m c tp) n) : AfterPublished N r Et Ep Ly kp ke b tb off x σ program bl m c H0 tp y es p P ebl kbl

/-- **The publication of the serial run `y`, `es` in the call of `cpu::prove` at the place `c` of `r`** (see the module's docstring). -/
inductive PublishedCall [ProverAsm.Model.End.Repr.CallShape] [Host] (N : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Unit) → Nat → Prop) (r : Nat → MachineState) (Et Ep : MachineState → Prop) (Ly : MachineData → Nat → Nat → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (m : MachineData) (c : Nat) (H0 : BitVec 64 → Prop) (tp : Bool) (y : WalkState GPow) (es : List Emit) : Prop
  /-- 23 at `p`. -/
  | published {p P : Nat} {ebl kbl : List HeapBlock} (order : c ≤ p) (clean : CleanTo r Et Ep b tb off c p) (pages : N (publishedRun program y es) P)
      (words : PublishedWords kp b.rt σ x bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl (r p))
      (next : (publishedRun program y es).unconstrainedReads = [] → AfterPublished N r Et Ep Ly kp ke b tb off x σ program bl m c H0 tp y es p P ebl kbl) : PublishedCall N r Et Ep Ly kp ke b tb off x σ program bl m c H0 tp y es
  /-- The first listed stop, at `n`, on the way to 23. No place at or before it has a published run from which `r` goes on to 69. -/
  | stopped {n : Nat} (order : c ≤ n) (stop : ListedStop Et Ep b tb off (r n)) (first : CleanTo r Et Ep b tb off c n)
      (before : NoneYet (PublishedTo69 r Unit N kp ke b tb off x σ program bl m c) n) (way : Before23 r Unit N kp ke b tb off Et Ep x σ program bl m c n) : PublishedCall N r Et Ep Ly kp ke b tb off x σ program bl m c H0 tp y es

end

public section

variable [Host] {r : Nat → MachineState} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke T : Nat} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {Et Ep Ef : MachineState → Prop} {rt : Runtime} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {H : BitVec 64 → Prop} {m : MachineData}

omit [Host] in
/-- The serial run of a program on an input is unique. -/
theorem serial_unique {y y' : WalkState GPow} {es es' : List Emit} {m1 m2 : ProverAsm.Model.Execute.Mem GPow} (h : SerialRun x program m1 y es) (h' : SerialRun x program m2 y' es') : y' = y ∧ es' = es := by
  obtain rfl : m1 = m2 := Except.ok.inj (h.start.symm.trans h'.start)
  exact ⟨(Prod.mk.inj (Except.ok.inj (ProverAsm.Model.Segments.Walk.det h'.walk h.walk))).2, ProverAsm.Model.Segments.WalkRows.det h'.rows h.rows⟩

/-- No listed stop up to an earlier place. -/
theorem CleanTo.upto {b : ProverX64V3Clmul.Shim.Ctx} {c n n' : Nat} (h : CleanTo r Et Ep b tb off c n) (hn : n' ≤ n) : CleanTo r Et Ep b tb off c n' := fun j h1 h2 ↦ h j h1 (Nat.lt_of_lt_of_le h2 hn)

/-- **The publication of the given run from `CallWords`.** The run of the call is the given one, as a serial run is unique. A listed stop before 69 is in the call of `memcpy` (`listed_in_memcpy`). -/
theorem CallWords.published [ProverAsm.Model.End.Repr.CallShape] {N : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Unit) → Nat → Prop} (hl : ListPlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke)
    (ht : SetupKind (Kraken.label! topologyInitLabel) Et) (hp : PoolKind Ep) {b : ProverX64V3Clmul.Shim.Ctx} {Ly : MachineData → Nat → Nat → Prop} {H0 : BitVec 64 → Prop} {X : Nat → Nat → Prop} {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop} {c : Nat} {tp : Bool}
    {y : WalkState GPow} {es : List Emit} (hcomp : Completed x program y es) (h : CallWords r N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp) : PublishedCall N r Et Ep Ly kp ke b tb off x σ program bl m c H0 tp y es := by
  obtain ⟨m1, hser⟩ := hcomp.serial
  -- A run that the call completes is the given one.
  have same : ∀ {y' : WalkState GPow} {es' : List Emit}, Completed x program y' es' → y' = y ∧ es' = es := fun h ↦
    let ⟨_, h'⟩ := h.serial; serial_unique hser h'
  have at23 : ∀ {p P : Nat} {ebl kbl : List HeapBlock}, Words23 r N kp b.rt x σ program bl m c p y es P ebl kbl → CleanTo r Et Ep b tb off c p →
      ((publishedRun program y es).unconstrainedReads = [] → AfterPublished N r Et Ep Ly kp ke b tb off x σ program bl m c H0 tp y es p P ebl kbl) → PublishedCall N r Et Ep Ly kp ke b tb off x σ program bl m c H0 tp y es := fun w hc hn ↦
    .published w.order hc w.pages w.words hn
  cases h with
  | built w23 w69 order w118 _ _ _ clean =>
    obtain ⟨rfl, rfl⟩ := same w23.completed
    exact at23 w23 (clean.upto (w69.order.trans order)) fun _ ↦ .layout ⟨w69.order, order⟩ clean w69.words (.inl w118)
  | large w23 w69 order w112 _ _ _ clean =>
    obtain ⟨rfl, rfl⟩ := same w23.completed
    exact at23 w23 (clean.upto (w69.order.trans (order.1.trans order.2))) fun _ ↦ .layout ⟨w69.order, order.1⟩ (clean.upto order.2) w69.words (.inr (.inl w112))
  | unwritten w23 order reads _ _ _ clean =>
    obtain ⟨rfl, rfl⟩ := same w23.completed
    exact at23 w23 (clean.upto order) fun hu ↦ (reads.1 hu).elim
  | fault _ _ run => exact (serial_not_fails hser run).elim
  | layoutStop w23 w69 order stop first =>
    obtain ⟨rfl, rfl⟩ := same w23.completed
    exact at23 w23 (first.upto (w69.order.trans order)) fun _ ↦ .layout ⟨w69.order, order⟩ first w69.words (.inr (.inr stop))
  | publishedStop w23 order stop first before to69 =>
    obtain ⟨rfl, rfl⟩ := same w23.completed
    refine at23 w23 (first.upto order) fun hu ↦ ?_
    obtain ⟨d, σL, w69⟩ := to69 hu
    exact .stopped ⟨order, w69.order⟩ w69.words (fun hs hs' hs'' hd ↦ listed_in_memcpy hl hkp hke hs hs' hs'' ht hp w69.own order hd stop) stop first before
  | stopped _ order stop first _ unpublished way => exact .stopped order stop first unpublished way
  | faultStop _ run => exact (serial_not_fails hser run).elim

/-- **The words of P.08 from the ends of the call**, for the serial run that is given. -/
theorem publishedCall_of_ends [ProverAsm.Model.End.Repr.CallShape] {N : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Unit) → Nat → Prop} (hNp : ∀ {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Unit)} {P : Nat}, N e P → e.mem.pages ≤ P) (hl : ListPlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke)
    (ht : SetupKind (Kraken.label! topologyInitLabel) Et) (hp : PoolKind Ep) {b : ProverX64V3Clmul.Shim.Ctx} {Ly : MachineData → Nat → Nat → Prop} {H0 : BitVec 64 → Prop} {X : Nat → Nat → Prop} {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop} {c Sp : Nat} {tp : Bool}
    {y : WalkState GPow} {es : List Emit} (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hpre : ProverX64V3Clmul.Shim.CpuProvePreGot ProverAsm.Model.End.Repr.callRepr b.rt Sp σ x program bl x.rho m) (hcomp : Completed x program y es)
    (h : CallEndsTo69 r Unit N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp) : PublishedCall N r Et Ep Ly kp ke b tb off x σ program bl m c H0 tp y es :=
  (callWords_of_ends hNp hv hsp hpre h).published hl hkp hke ht hp hcomp

/-- **P.08 for one given execution of a Rust caller's call of `cpu::prove`**, for a program that halts (`hcomp`). `T`: the stack below the call. The premises are those of `program_ends`, `hcomp`, and the kind of the setups' ends (`ht`, `hp`).  For the program in the layout `shape`. -/
theorem program_words_on [shape : ProverAsm.Model.End.Repr.CallShape] {y : WalkState GPow} {es : List Emit}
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
    -- The serial run halts in `y`, with the instructions `es`.
    (hcomp : Completed x program y es)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off)
    -- They are stop entries, the setup's own entry, or the places of its named ends: `topoOwn_kind`, `poolOwn_kind`.
    (ht : SetupKind (Kraken.label! topologyInitLabel) Et) (hp : PoolKind Ep) :
    PublishedCall PagesOf r Et Ep (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off x σ program bl m 0 H false y es :=
  publishedCall_of_ends (b := progCtx kp rt T σ m) (fun h ↦ h.1) hl hkp hke ht hp hv hM I.pre hcomp (program_ends_on hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0 hN)

/-- **P.08 for one given execution of a Rust caller's call of `cpu::prove`**, for a program that halts (`hcomp`). `T`: the stack below the call. The premises are those of `program_ends`, `hcomp`, and the kind of the setups' ends (`ht`, `hp`).  The C entry's layout (`shimShape`): `program_words_on`. -/
theorem program_words {y : WalkState GPow} {es : List Emit}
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
    -- The serial run halts in `y`, with the instructions `es`.
    (hcomp : Completed x program y es)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off)
    -- They are stop entries, the setup's own entry, or the places of its named ends: `topoOwn_kind`, `poolOwn_kind`.
    (ht : SetupKind (Kraken.label! topologyInitLabel) Et) (hp : PoolKind Ep) :
    PublishedCall PagesOf r Et Ep (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off x σ program bl m 0 H false y es :=
  program_words_on hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hcomp hr hbase h0 hN ht hp


end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallWords.published
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_words_on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_words
