module

public import ProverX64V3Clmul.Execute.ExecOnce.CallRuns
public import ProverX64V3Clmul.Execute.ExecOnce.After23
import ProverX64V3Clmul.Execute.ExecOnce.CallsCut
import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# One call of `cpu::prove` in one given execution, on one path (x86-64)

`r` is one execution. **`CallPath`** says of its call of `cpu::prove` at the place `c` what comes, in the order in which it comes. It begins with the executor's chain:

| `r` | the case | the chain | after it |
| --- | --- | --- | --- |
| the run halts, with or without an unwritten read | `published` | whole, with no listed stop up to its end, which is 23 at the place `c + n` | from this 23: the first end or the first listed stop (`After23`) |
| the same, with a listed stop first | `stopped` | not whole before the first stop; it holds with stops up to that place or a later one | nothing: the first stop is the end |
| the run fails in the interpreter | `failed` | whole, up to 23 at `c + n` | from this 23: a return of `cpu::prove` with the fault, with no listed stop before it |
| the same, with a listed stop between 23 and that return | `failedLate` | whole, up to 23 at `c + n` | the first stop |
| the same, with a listed stop before 23 | `failedStop` | as in `stopped` | nothing |
| the main frame alone is too large | `frame`, `frameStop` | none: `segments::run` is never called | a return of `cpu::prove` with the fault, or the first listed stop, with no such return at or before it |

So one case holds one end. In `published`, `failed` and `failedLate` the executor's states are before that end, on the same path. In `stopped` and `failedStop` the chain may name states after the first stop: what is said is that no whole chain ended before it.

**`TOPOLOGY`** (`cell`, in `failed` and in `After23.ends`) is set at the return that the path names. If it is not, a return with it, or a listed stop, comes at a later place. No proof here excludes this second case. Nothing is asked of `TOPOLOGY` at the call. "No return with the fault" is meant
without it: no such return at all. For a main frame that is too large nothing is said of it: `execute_once` returns that error before it counts the threads.

**`call_path`** gives a case for each valid input and a rate of 1 to 4. The premises speak of the state at the call, which no caller is shown to meet, and of the ends of the two setups on `r`; none is a contract of `start` or speaks of random bytes (`AtProve` has a program that `start` returns in the model, `StartProgram`).

**The program is the C entry's** (`shimShape`): nothing is said here of one with function ranges and source lines.

**The facts at each state**: `SeedCallIn` at the call of `segments::run`; `WalkBack` at each walk's return; `LaunchFull` at 2006, 2028 and 2131; `SecondCallAt` at the call of `walk::<Mem>` without segments. Where the model's segments succeed, the join has `JoinedEvents` (`EventsJoined.events`).

**Not said**: how `r` goes from the call of `cpu::prove` to 23, step by step (`Own`; the chain names states in their order, and `CallEnds` has the steps); that a stop is inside the call of the executor in another way than by its place: no listed stop is before it, and no whole chain ended before it. The exact number of pages (`PagesOf`: one more is possible).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput faultStatus)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverX64V3Clmul.DispKit (namedLeg firstLeg Met met_le OrOff Runs SetupsEnd Trace)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsFullOf)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverAsm.Model.End.Repr (CallShape)
open scoped List

@[expose] public section

section
variable [ProverAsm.Model.End.Repr.CallShape] [Host] (F : ProverX64V3Clmul.DispKit.LegRead) (Stop A : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks kw : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (σ : RtState)
  (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData)

/-- **The executor's chain from the call of `cpu::prove` at `m`** for a run that halts, up to a state with `A`. -/
abbrev HaltChain (y : WalkState GPow) (es : List Emit) (L : List MachineState) : Prop := RunCallsIn F Stop A Block b tb off S k ks kw (Hm m.dmem) x program y es bl σ m L [⟨m, Kraken.label! cpuProveLabel⟩]

/-- **The same for a run that fails with `e`.** -/
abbrev FaultChain (e : ExecError) (L : List MachineState) : Prop := FaultCallsIn (fun End L c D ↦ HeadsFullOf namedLeg Stop off (End L) L c D) Stop A Block b tb off S k ks kw Hm x program e bl σ m L [⟨m, Kraken.label! cpuProveLabel⟩]

end

/-- **One call of `cpu::prove` in the execution `r`, at the place `c`**, with the state `m`, on `program` in the blocks `bl` with the runtime at `σ` and the shared memory `Hm m.dmem`. The cases are in the table in the head of the file.
`Et`, `Ep`: the ends of the setups of `TOPOLOGY` and `POOL`, `Ef`: of `TOPOLOGY`'s for a run that fails. `X s f`: what the caller adds after the return at `f` with status `s`. `Y z σB pi hold a M`: what is known at the build's start at `z` (`EndFrom`). `kp`, `ke`, `k`, `ks`, `kw`: the places of
`cpu::prove`, `prove_execution`, `execute_once`, `segments::run` and `walk::<Mem>`. -/
inductive CallPath [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (Et Ef Ep : MachineState → Prop) (kp ke k ks kw : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S : Nat) (Hm : DataMem → BitVec 64 → Prop) (X : Nat → Nat → Prop) (Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop)
    (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) : Prop
  /-- **The whole chain, and what follows its 23.** -/
  | published {n P : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} (serial : SerialRun x program m1 y es)
      (chain : Met (fun i ↦ r (c + i)) (HaltChain namedLeg (fun _ ↦ False) (fun q ↦ q = r (c + n)) Block b tb off S k ks kw Hm x σ program bl m y es) n) (clean : ∀ i ≤ n, ¬ ListedStop Et Ep b tb off (r (c + i))) (pages : PagesOf (serialExec (Block := Block) program y es) P)
      (at23 : ∃ σO HO, AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σO HO (r (c + n)))
      (ends : After23 r Block Et Ep kp ke b tb off (Hm m.dmem) X Y x σ program bl m y es P ebl kbl (c + n))
  /-- **The first listed stop, before the end of a whole chain.** The chain holds with this and later stops, up to a place `c + j`. -/
  | stopped {n j : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (serial : SerialRun x program m1 y es) (stop : ListedStop Et Ep b tb off (r (c + n))) (first : ∀ i < n, ¬ ListedStop Et Ep b tb off (r (c + i)))
      (before : ∀ i < n, ¬ Met (fun i ↦ r (c + i)) (HaltChain namedLeg (fun _ ↦ False) (MidOfAt false PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks kw Hm x σ program bl m y es) i)
      (order : n ≤ j)
      (chain : Met (fun i ↦ r (c + i)) (HaltChain firstLeg (ListedStop Et Ep b tb off) (MidOfAt false PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks kw Hm x σ program bl m y es) j)
  /-- **The whole chain of a run that fails with `e`, 23, and `cpu::prove`'s return with the fault at `f`.** `ft` at `pc` is the statement's fault. -/
  | failed {n f pc : Nat} {ft : Exec.Fault} {m1 : ProverAsm.Model.Execute.Mem GPow} {e : ExecError} (fails : x.execution = .error (pc, ft)) (run : FaultRun x program m1 e) (allowed : x.FaultsWith e.fault.code e.pc)
      (exact_ : ¬ x.ReadsUnwritten → faultStatus ft = some e.fault.code ∧ e.pc = pc) (chain : Met (fun i ↦ r (c + i)) (FaultChain (fun _ ↦ False) (fun q ↦ q = r (c + n)) Block b tb off S k ks kw Hm x σ program bl m e) n)
      (clean : ∀ i ≤ n, ¬ ListedStop Ef Ep b tb off (r (c + i))) (at23 : (r (c + n)).pc = Host.addrOf (kp + 23)) (order : c + n ≤ f) (ret : CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e m (r f)) (first : ∀ i, c + n ≤ i → i < f → ¬ ListedStop Ef Ep b tb off (r i))
      (cell : CpuFaultReturn Block (publishVocab tb off σ m m.dmem).topoed b.rt b.S σ (Hm m.dmem) x program e m (r f) ∨ ∃ g, f ≤ g ∧ (CpuFaultReturn Block (publishVocab tb off σ m m.dmem).topoed b.rt b.S σ (Hm m.dmem) x program e m (r g) ∨ ListedStop Ef Ep b tb off (r g))) (after : X e.fault.code f)
  /-- The same chain and 23, and then the first listed stop, at `l`, with no return of `cpu::prove` with the fault at or before it. -/
  | failedLate {n l : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {e : ExecError} (fails : ∃ pc ft, x.execution = .error (pc, ft)) (run : FaultRun x program m1 e) (chain : Met (fun i ↦ r (c + i)) (FaultChain (fun _ ↦ False) (fun q ↦ q = r (c + n)) Block b tb off S k ks kw Hm x σ program bl m e) n)
      (clean : ∀ i ≤ n, ¬ ListedStop Ef Ep b tb off (r (c + i))) (at23 : (r (c + n)).pc = Host.addrOf (kp + 23)) (order : c + n ≤ l) (stop : ListedStop Ef Ep b tb off (r l)) (first : ∀ i, c + n ≤ i → i < l → ¬ ListedStop Ef Ep b tb off (r i))
      (before : ∀ i, c + n ≤ i → i ≤ l → ¬ CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e m (r i))
  /-- The first listed stop of a run that fails, before the end of a whole chain. -/
  | failedStop {n j : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {e : ExecError} (fails : ∃ pc ft, x.execution = .error (pc, ft)) (run : FaultRun x program m1 e) (stop : ListedStop Ef Ep b tb off (r (c + n))) (first : ∀ i < n, ¬ ListedStop Ef Ep b tb off (r (c + i)))
      (before : ∀ i < n, ¬ Met (fun i ↦ r (c + i)) (FaultChain (fun _ ↦ False) (FaultAt23 Block kp (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e m) Block b tb off S k ks kw Hm x σ program bl m e) i) (order : n ≤ j)
      (chain : Met (fun i ↦ r (c + i)) (FaultChain (ListedStop Ef Ep b tb off) (FaultAt23 Block kp (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e m) Block b tb off S k ks kw Hm x σ program bl m e) j)
  /-- **The main frame alone is too large**: `cpu::prove`'s return with a full memory at 0. No listed stop is before it. -/
  | frame {f : Nat} (large : ProverAsm.Model.Execute.maxCells ≤ (onePlan program).mainFrame) (fails : x.execution = .error (0, .outOfMemory)) (order : c ≤ f) (clean : ∀ i, c ≤ i → i < f → ¬ ListedStop Ef Ep b tb off (r i))
      (ret : CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program ⟨0, .outOfMemory⟩ m (r f)) (after : X ProverAsm.Model.Execute.Fault.outOfMemory.code f)
  /-- The same with a listed stop: the first one. -/
  | frameStop {n : Nat} (large : ProverAsm.Model.Execute.maxCells ≤ (onePlan program).mainFrame) (fails : x.execution = .error (0, .outOfMemory)) (order : c ≤ n) (stop : ListedStop Ef Ep b tb off (r n)) (first : ∀ i, c ≤ i → i < n → ¬ ListedStop Ef Ep b tb off (r i))
      (before : ∀ i, c ≤ i → i ≤ n → ¬ CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program ⟨0, .outOfMemory⟩ m (r i))

end

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke k ks kw c : Nat} {Block : Type} {Et Ef Ep : MachineState → Prop} {Hm : DataMem → BitVec 64 → Prop} {X : Nat → Nat → Prop}
  {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

omit [Host] in
/-- A place from `c` on with a property has a first one. -/
private theorem first_from {T : Nat → Prop} {n : Nat} (hc : c ≤ n) (h : T n) : ∃ j, c ≤ j ∧ j ≤ n ∧ T j ∧ ∀ i, c ≤ i → i < j → ¬ T i := by
  classical
  have hx : ∃ j, c ≤ j ∧ T j := ⟨n, hc, h⟩
  exact ⟨Nat.find hx, (Nat.find_spec hx).1, Nat.find_min' hx ⟨hc, h⟩, (Nat.find_spec hx).2, fun i h1 h2 h3 ↦ Nat.find_min hx h2 ⟨h1, h3⟩⟩

omit [Host] in
/-- **From a place `c` with a result ahead: the first result with no stop before it, or the first stop with no result at or before it.** -/
private theorem first_of {T Q : Nat → Prop} {n : Nat} (hc : c ≤ n) (h : Q n) : (∃ f, c ≤ f ∧ f ≤ n ∧ Q f ∧ ∀ i, c ≤ i → i < f → ¬ T i) ∨ ∃ l, c ≤ l ∧ T l ∧ (∀ i, c ≤ i → i < l → ¬ T i) ∧ ∀ i, c ≤ i → i ≤ l → ¬ Q i := by
  obtain ⟨f, f1, f0, f2, f3⟩ := first_from hc h
  by_cases hs : ∃ i, c ≤ i ∧ i < f ∧ T i
  · obtain ⟨i, g1, g2, g3⟩ := hs
    obtain ⟨l, l1, l2, l3, l4⟩ := first_from g1 g3
    exact .inr ⟨l, l1, l3, l4, fun j j1 j2 ↦ f3 j j1 (by omega)⟩
  · exact .inl ⟨f, f1, f0, f2, fun i g1 g2 g3 ↦ hs ⟨i, g1, g2, g3⟩⟩

/-- **One given execution from its call of `cpu::prove` at the place `c`**, for a valid input and a rate of 1 to 4, for the program in the layout of `[CallShape]`. `A`: the state at the call. -/
theorem call_path_on [CallShape] (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The ends of the two setups on `r`, for a run that halts and for one that fails, where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) (hNf : PoolUninit m.dmem → SetupsEnd (OrOff Ef r) (OrOff Ep r) b.rt tb off)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hkw : Placed ExecuteMem.code kw) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution, with the call at the place `c`, on the way from the entry `b`; and the state at the call.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩) (hs : ∀ n, c ≤ n → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n))
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hst : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) (hb : TablesBuilt m.dmem)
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
    CallPath r Block Et Ef Ep kp ke k ks kw b tb off S Hm X Y x σ program bl m c := by
  have R : CallRuns r Block Et Ef Ep b tb off S kp k ks kw Hm x σ program bl m c := call_runs (tp := false) hfit (.of_setups hN) (.of_setups hNf) nofun hl hm hke hkp hk hks hkw B hge h1 h2 h3 hr hbase hc (hs c (Nat.le_refl c)) A hst hld hb hv
  -- a run that halts
  have halt : ∀ {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}, SerialRun x program m1 y es →
      (y.1.unwrittenReads ≠ #[] ∧ x.ReadsUnwritten ∧ ∃ pc ft, x.execution = .error (pc, ft)) ∨ (y.1.unwrittenReads = #[] ∧ ∃ ex, x.execution = .ok ex) → CallPath r Block Et Ef Ep kp ke k ks kw b tb off S Hm X Y x σ program bl m c := fun {m1 y es} hser hrd ↦ by
    -- the whole chain, with what is known of `TOPOLOGY` at the return from its 23, or with a listed stop after it
    have whole : ∀ (tpr : Bool) {N : Nat}, Met (fun i ↦ r (c + i)) (HaltChain namedLeg (fun _ ↦ False) (MidOfAt tpr PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks kw Hm x σ program bl m y es) N →
        (∀ i ≤ N, ¬ ListedStop Et Ep b tb off (r (c + i))) → (tpr = false → ∃ s, c + N ≤ s ∧ ListedStop Et Ep b tb off (r s)) → CallPath r Block Et Ef Ep kp ke k ks kw b tb off S Hm X Y x σ program bl m c := fun tpr {N} chain clean hcell ↦ by
      -- the chain's 23 is one place
      obtain ⟨n, hn, h⟩ := chain.cut (P' := fun q L ↦ MidOfAt tpr PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ q ∧
        HaltChain namedLeg (fun _ ↦ False) (fun p ↦ p = q) Block b tb off S k ks kw Hm x σ program bl m y es L) fun L h ↦
          let ⟨D, q, a1, _, a3, a4⟩ := h.cut
          ⟨D, q, a1, fun L' g ↦ ⟨a3, a4 L' g⟩⟩
      obtain ⟨P, ebl, kbl, σO, HO, hP, h23, hgo⟩ := h.2.choose_spec.2.1
      exact .published hser (met_le h fun _ _ h ↦ h.2) (fun i hi ↦ clean i (hi.trans hn)) hP ⟨σO, HO, h23⟩
        (after_23 hP.1 hl hm hke hkp L E B hv hρ hr hbase A hb hser ⟨σO, HO, h23⟩ hgo (fun h ↦ (hcell h).imp fun _ h ↦ ⟨(Nat.add_le_add_left hn c).trans h.1, h.2⟩) hrd hrep (next17 hser) (next18 hser) start)
    cases R.halts hser true with
    | whole chain clean => exact whole true chain clean nofun
    | stopped late =>
      cases R.halts hser false with
      | stopped stop first before order chain => exact .stopped hser stop first before order chain
      | whole chain clean => exact whole false chain clean fun _ ↦ ⟨_, Nat.add_le_add_left (Nat.le_of_not_lt fun h ↦ clean _ (Nat.le_of_lt h) late) c, late⟩
  rcases hx : x.execution with ⟨pc, ft⟩ | ex
  swap
  · obtain ⟨m1, y, es, hser, hread⟩ := serialRun_of_execute hv A.made hx
    exact halt hser (.inr ⟨hread, ex, hx⟩)
  rcases faultRun_of_fails hv A.made hx with ⟨m1, y, es, hser, hne, hU⟩ | hlarge | ⟨m1, e, hrun, hal, hex⟩
  · exact halt hser (.inl ⟨hne, hU, pc, ft, hx⟩)
  · -- the main frame alone is too large
    have hF := execution_of_frame hv (hlarge.trans_eq (mainFrame_onePlan hv A.made))
    have b1 := B.build
    have b2 := B.once
    have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
    obtain ⟨_, hkx⟩ := (runCode hl hm hke).executeWith
    obtain ⟨f, hcf, h⟩ := (publish_fault hkp hkx A hst (once_fault (Sc := Sc) (Block := Block) hfit hl hm B hge h1 h2 h3 hv A.made hst hld hNf (.inr ⟨hlarge, rfl⟩)) hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by omega) (by omega)).along_trace hr hbase hc
    have listed : ∀ {i}, c ≤ i → ListedStop (OrOff Ef r) (OrOff Ep r) b tb off (r i) ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r i) → ListedStop Ef Ep b tb off (r i) := fun {i} hi h ↦ (h.resolve_right fun h ↦ h (hs i hi)).imp_right (setupStop_on_run ⟨i, rfl⟩)
    -- the first of the returns and of the listed stops
    obtain ⟨g, hcg, -, hg, hmin⟩ := first_from (T := fun i ↦ CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program ⟨0, .outOfMemory⟩ m (r i) ∨ ListedStop Ef Ep b tb off (r i)) hcf (h.imp_right (listed hcf))
    by_cases hret : CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program ⟨0, .outOfMemory⟩ m (r g)
    · exact .frame hlarge hF hcg (fun i g1 g2 g3 ↦ hmin i g1 g2 (.inr g3)) hret (nextF (e := ⟨0, .outOfMemory⟩) hF ⟨by decide, by decide, .inl ⟨0, .outOfMemory, hF, rfl, rfl⟩⟩ (fun _ ↦ ⟨rfl, rfl⟩) hret)
    · refine .frameStop hlarge hF hcg (hg.resolve_left hret) (fun i g1 g2 g3 ↦ hmin i g1 g2 (.inr g3)) fun i g1 g2 g3 ↦ ?_
      rcases Nat.lt_or_eq_of_le g2 with g2 | rfl
      · exact hmin i g1 g2 (.inl g3)
      · exact hret g3
  · -- a run that fails
    -- the whole chain, as for a run that halts
    have whole : ∀ (tpr : Bool) {N : Nat}, Met (fun i ↦ r (c + i)) (FaultChain (fun _ ↦ False) (FaultAt23 Block kp ((publishVocab tb off σ m m.dmem).topoIf tpr) b.rt b.S σ (Hm m.dmem) x program e m) Block b tb off S k ks kw Hm x σ program bl m e) N →
        (∀ i ≤ N, ¬ ListedStop Ef Ep b tb off (r (c + i))) → (tpr = false → ∃ s, c + N ≤ s ∧ ListedStop Ef Ep b tb off (r s)) → CallPath r Block Et Ef Ep kp ke k ks kw b tb off S Hm X Y x σ program bl m c := fun tpr {N} chain clean hcell ↦ by
      obtain ⟨n, hn, h⟩ := chain.cut (P' := fun q L ↦ FaultAt23 Block kp ((publishVocab tb off σ m m.dmem).topoIf tpr) b.rt b.S σ (Hm m.dmem) x program e m q ∧ FaultChain (fun _ ↦ False) (fun p ↦ p = q) Block b tb off S k ks kw Hm x σ program bl m e L) fun L h ↦
        let ⟨D, q, a1, _, a3, a4⟩ := h.cut
        ⟨D, q, a1, fun L' g ↦ ⟨a3, a4 L' g⟩⟩
      obtain ⟨hpc, hgo⟩ := h.2.choose_spec.2.1
      obtain ⟨g, hng, back⟩ := hgo.along_trace hr hbase rfl
      rcases first_of (T := fun i ↦ ListedStop Ef Ep b tb off (r i)) (Q := fun i ↦ CpuFaultReturn Block (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e m (r i)) hng ⟨back.1, back.2.1, back.2.2.weaken fun h ↦ ExecVocab.topoIf_base h⟩ with ⟨f, hnf, hfg, ret, first⟩ | ⟨l, l1, l2, l3, l4⟩
      · refine .failed hx hrun hal hex (met_le h fun _ _ h ↦ h.2) (fun i hi ↦ clean i (hi.trans hn)) hpc hnf ret first ?_ (nextF hx hal hex ret)
        cases tpr with
        | true =>
          rcases Nat.lt_or_eq_of_le hfg with hlt | rfl
          · exact .inr ⟨g, Nat.le_of_lt hlt, .inl back⟩
          · exact .inl back
        | false =>
          obtain ⟨s, hs, stop⟩ := hcell rfl
          exact .inr ⟨s, Nat.le_of_not_lt fun h ↦ first s ((Nat.add_le_add_left hn c).trans hs) h stop, .inr stop⟩
      · exact .failedLate ⟨pc, ft, hx⟩ hrun (met_le h fun _ _ h ↦ h.2) (fun i hi ↦ clean i (hi.trans hn)) hpc l1 l2 l3 l4
    cases R.fails hrun true with
    | whole chain clean => exact whole true chain clean nofun
    | stopped late =>
      cases R.fails hrun false with
      | stopped stop first before order chain => exact .failedStop ⟨pc, ft, hx⟩ hrun stop first before order chain
      | whole chain clean => exact whole false chain clean fun _ ↦ ⟨_, Nat.add_le_add_left (Nat.le_of_not_lt fun h ↦ clean _ (Nat.le_of_lt h) late) c, late⟩


/-- **One given execution from its call of `cpu::prove` at the place `c`**, for a valid input and a rate of 1 to 4: `call_path_on` for the C entry's program. `A`: the state at the call. -/
theorem call_path (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The ends of the two setups on `r`, for a run that halts and for one that fails, where the pool is not set up at the call.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) (hNf : PoolUninit m.dmem → SetupsEnd (OrOff Ef r) (OrOff Ep r) b.rt tb off)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hkw : Placed ExecuteMem.code kw) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution, with the call at the place `c`, on the way from the entry `b`; and the state at the call.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩) (hs : ∀ n, c ≤ n → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n))
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hst : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) (hb : TablesBuilt m.dmem)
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
    CallPath r Block Et Ef Ep kp ke k ks kw b tb off S Hm X Y x σ program bl m c :=
  call_path_on hfit hN hNf hl hm hke hkp hk hks hkw L E B hge h1 h2 h3 hv hρ hr hbase hc hs A hst hld hb next17 next18 nextF hrep start

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_path_on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_path
