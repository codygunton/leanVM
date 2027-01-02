module

public import ProverX64V3Clmul.Execute.ExecOnce.CallPath
public import ProverX64V3Clmul.Execute.ExecOnce.PoolRow
import ProverX64V3Clmul.Execute.ExecOnce.StartHistory
import ProverX64V3Clmul.Execute.ExecOnce.CallsCut
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# One call of the prover in one given execution: the executor's path and the build's pool from one 23 (x86-64)

`r` is one execution, with a call of `cpu::prove` at the place `c`. **`CallRow`** has, for a program whose run halts in the statement, both records of this call at one directive 23, at the place `c + n`:

- P.06's: the whole chain of the executor's states up to this 23 (the call of `segments::run`, each pass, each launch at 2006, at 2028 after a setup, and at the join, each return), with no listed stop up to it, and what `r` comes to after it (`After23`): the first end or the first listed stop;
- P.05's: the pool at this 23 is in `W`, and from here `prove_execution`'s entry, the build's start at 118, the build to 2656 or its first stop, and each pool at 2656 (`PoolAfter23`).

If a listed stop comes before such a 23 (`stopped`), it is the first listed stop of the call. So each stop before 118 has its place and is the first one: before 23 by `stopped`, after 23 by `After23`. For a run that fails the row has P.06's path only (`other`).

**`call_row`**: for a state at the call that meets `AtProve`; no caller is shown to meet it. `program_call_row` (`ProgramRow.lean`) is for a Rust caller's call.

**One thread.** The states of `r` are those of the calling thread, in the view of its memory that the trusted contracts give (LibraryView, `TCB-runtime.md`). What the pool's workers do is in it only where a call of the pool's setup or of `drain` ends (`PoolInitSpec`; `DrainSpec`, with `Late`). Nothing is said of a worker's program counter, or of what a worker writes between two such calls.

**Not said**:
- that the pool at the 118 of `After23` is in `W`. This 118 has all else of the build: its ends, and that each pool at 2656 was there at this 118 or was made by the setup in the build (`PoolStartRow`, in the callers' theorems). `W` is named at the 118 of `PoolAfter23`. Both come after the same 23 of the same execution; that they are one place is not proved;
- in `stopped`, that no whole chain ended before the stop without the pool in `W`: `CallPath` has the chain with nothing said of the pool;
- the limits of `PoolRow`: the order of a setup of `PoolSet` and the place where the pool is seen; which earlier call made a pool that is there at the call.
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
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverX64V3Clmul.DispKit (namedLeg firstLeg CanIn ChainEnd chain_end Met met_le OrOff Runs SetupsEnd Trace PoolSet)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open scoped List

@[expose] public section

/-- **One call of `cpu::prove` in the execution `r`, at the place `c`**, with the executor's path and the pools. `W`: the set of the pools' addresses. The other names are those of `CallPath`. **Limit**, with `PoolSet` for `W`: a setup of the set is one that `r` calls; the text does not say that it is before the place where the pool is seen. -/
inductive CallRow [Host] (r : Nat → MachineState) (Block : Type) (Et Ep : MachineState → Prop) (W : BitVec 64 → Prop) (kp ke k ks kw : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S : Nat) (Hm : DataMem → BitVec 64 → Prop) (X : Nat → Nat → Prop)
    (Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) : Prop
  /-- **The whole chain, its 23, and what follows it.** The run read no cell that is never written. -/
  | published {ex : LeanVM.Semantics.Execution x.prog} {Rp : ReplayFacts x.prog x.input ex} {n P : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {ebl kbl : List HeapBlock} (halts : x.execution = .ok ex) (serial : SerialRun x program m1 y es)
      (chain : Met (fun i ↦ r (c + i)) (HaltChain namedLeg (fun _ ↦ False) (fun q ↦ q = r (c + n)) Block b tb off S k ks kw Hm x σ program bl m y es) n) (clean : ∀ i ≤ n, ¬ ListedStop Et Ep b tb off (r (c + i))) (pages : PagesOf (serialExec (Block := Block) program y es) P)
      (at23 : ∃ σO HO, AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σO HO (r (c + n)))
      (ends : After23 r Block Et Ep kp ke b tb off (Hm m.dmem) X Y x σ program bl m y es P ebl kbl (c + n)) (pool : PoolOf W (r (c + n)).data.dmem) (after : PoolAfter23 r Block Ep W ke b tb off x Rp program (c + n))
  /-- **The first listed stop, before the end of a whole chain.** The chain holds with this and later stops, up to a place `c + j`. -/
  | stopped {n j : Nat} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (halts : ∃ ex, x.execution = .ok ex) (serial : SerialRun x program m1 y es) (stop : ListedStop Et Ep b tb off (r (c + n))) (first : ∀ i < n, ¬ ListedStop Et Ep b tb off (r (c + i)))
      (before : ∀ i < n, ¬ Met (fun i ↦ r (c + i)) (HaltChain namedLeg (fun _ ↦ False) (MidPoolOfAt false W PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks kw Hm x σ program bl m y es) i) (order : n ≤ j)
      (chain : Met (fun i ↦ r (c + i)) (HaltChain firstLeg (ListedStop Et Ep b tb off) (MidPoolOfAt false W PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks kw Hm x σ program bl m y es) j)
  /-- **A run that fails in the statement**: P.06's path. No build follows. -/
  | other (fails : ∃ e, x.execution = .error e) (path : CallPath r Block Et Et Ep kp ke k ks kw b tb off S Hm X Y x σ program bl m c)

end

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke k ks kw c : Nat} {Block : Type} {Et Ep : MachineState → Prop} {Hm : DataMem → BitVec 64 → Prop} {X : Nat → Nat → Prop}
  {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **One given execution from its call of `cpu::prove` at the place `c`**, with the executor's path and the pools from one 23, for a valid input and a rate of 1 to 4. `A`: the state at the call. The premises are those of `call_path`. A setup of `PoolSet` is one that `r` calls; it is not said that it is before the place where the pool is seen.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem call_row (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The ends of the two setups on `r`.
    (hN : PoolUninit b.m0.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hkw : Placed ExecuteMem.code kw) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution, with the call at the place `c`, on the way from the entry `b`; and the state at the call.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩) (hs : ∀ n, c ≤ n → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n))
    (_hrule : CallRule m)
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
    (start : ∀ {z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}, (PoolUninit (r z).data.dmem → PoolUninit m.dmem) → (r z).pc = Host.addrOf (ke + 118) → BuildKnown b tb off x σB pi hold a (r z).data →
      ReadyState σB tb (tb + addrOf workerIdDtpoffLabel) off M (r z).data.dmem → MemSafe proveImageAll σB M → Y z σB pi hold a M) :
    CallRow r Block Et Ep (PoolSet r b.rt tb off m.dmem) kp ke k ks kw b tb off S Hm X Y x σ program bl m c := by
  -- what is known at the build's start, with the pool's history since the call
  have start0 : ∀ {z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}, (r z).pc = Host.addrOf (ke + 118) → BuildKnown b tb off x σB pi hold a (r z).data →
      ReadyState σB tb (tb + addrOf workerIdDtpoffLabel) off M (r z).data.dmem → MemSafe proveImageAll σB M → (PoolUninit (r z).data.dmem → PoolUninit m.dmem) → Y z σB pi hold a M :=
    fun h1 h2 h3 h4 hb ↦ start hb h1 h2 h3 h4
  rcases hx : x.execution with e | ex
  · exact .other ⟨e, hx⟩ (CallPath.at_start (Y := fun z σB pi hold a M ↦ (PoolUninit (r z).data.dmem → PoolUninit m.dmem) → Y z σB pi hold a M) (fun hb h ↦ h hb) (call_path (Y := fun z σB pi hold a M ↦ (PoolUninit (r z).data.dmem → PoolUninit m.dmem) → Y z σB pi hold a M) hfit (fun hu ↦ hN (A.uninit hu)) (fun hu ↦ hN (A.uninit hu)) hl hm hke hkp hk hks hkw L E B hge h1 h2 h3 hv hρ hr hbase hc hs A hst hld hb next17 next18 nextF hrep start0))
  obtain ⟨m1, y, es, hser, hread⟩ := serialRun_of_execute hv A.made hx
  obtain ⟨Rp, hparts⟩ := hrep ex hx
  -- the executor's states, with the pool at 23
  have runs : ∀ tpr : Bool, ChainEnd (fun i ↦ r (c + i)) (WayStopOf .alloc Et Ep b tb off) (HaltChain namedLeg (fun _ ↦ False) (MidPoolOfAt tpr (PoolSet r b.rt tb off m.dmem) PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks kw Hm x σ program bl m y es)
      (HaltChain firstLeg (WayStopOf .alloc Et Ep b tb off) (MidPoolOfAt tpr (PoolSet r b.rt tb off m.dmem) PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks kw Hm x σ program bl m y es) := fun tpr ↦ by
    have hr0 : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r c) := hs c (Nat.le_refl c)
    have h : CanIn .each (r c) [] ⟨m, Kraken.label! cpuProveLabel⟩ _ := runCalls_pool (Block := Block) (W := PoolSet r b.rt tb off m.dmem) (tp := false) (μ := .each) (md := .alloc) (C := []) hr0 hfit (.of_setups fun hu ↦ hN (A.uninit hu)) nofun
      (fun hu ↦ (hN (A.uninit hu)).poolEnds.on_tied (Et := OrOff Et r) fun _ h ↦ .inr h) DispKit.poolOf_start hl hm hke hkp hk hks hkw B hge h1 h2 h3 A hst hld hb hv hser
    rw [← hc] at h
    obtain ⟨n, h⟩ := h.each.met_from hr rfl ((hr.base c).trans hbase)
    have h1 := met_le (P' := HaltChain namedLeg (WayStopOf .alloc Et Ep b tb off) (MidPoolOfAt tpr (PoolSet r b.rt tb off m.dmem) PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks kw Hm x σ program bl m y es) h fun L hL h ↦ by
      rw [List.nil_append, hc] at h
      exact (h.stops fun q hq ↦ .imp_right (setupStop_on_run (let ⟨i, h⟩ := hL q hq; ⟨c + i, h.2⟩))).ends fun _ h ↦ h.le tpr
    exact (chain_end ⟨n, h1⟩ fun L hL h ↦ h.stops hL).mono fun _ h ↦ h.first
  have whole : ∀ (tpr : Bool) {N : Nat}, Met (fun i ↦ r (c + i)) (HaltChain namedLeg (fun _ ↦ False) (MidPoolOfAt tpr (PoolSet r b.rt tb off m.dmem) PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks kw Hm x σ program bl m y es) N →
      (∀ i ≤ N, ¬ ListedStop Et Ep b tb off (r (c + i))) → (tpr = false → ∃ s, c + N ≤ s ∧ ListedStop Et Ep b tb off (r s)) → CallRow r Block Et Ep (PoolSet r b.rt tb off m.dmem) kp ke k ks kw b tb off S Hm X Y x σ program bl m c := fun tpr {N} chain clean hcell ↦ by
    -- the chain's 23 is one place
    obtain ⟨n, hn, h⟩ := chain.cut (P' := fun q L ↦ MidPoolOfAt tpr (PoolSet r b.rt tb off m.dmem) PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ q ∧ HaltChain namedLeg (fun _ ↦ False) (fun p ↦ p = q) Block b tb off S k ks kw Hm x σ program bl m y es L) fun L h ↦
      let ⟨D, q, a1, _, a3, a4⟩ := h.cut
      ⟨D, q, a1, fun L' g ↦ ⟨a3, a4 L' g⟩⟩
    obtain ⟨hpool, P, ebl, kbl, σO, HO, hP, h23, hgo⟩ := h.2.choose_spec.2.1
    exact .published hx hser (met_le h fun _ _ h ↦ h.2) (fun i hi ↦ clean i (hi.trans hn)) hP ⟨σO, HO, h23⟩
      (After23.at_start (Y := fun z σB pi hold a M ↦ (PoolUninit (r z).data.dmem → PoolUninit m.dmem) → Y z σB pi hold a M) (fun hb h ↦ h hb) (after_23 (Y := fun z σB pi hold a M ↦ (PoolUninit (r z).data.dmem → PoolUninit m.dmem) → Y z σB pi hold a M) hP.1 hl hm hke hkp L E B hv hρ hr hbase A hb hser ⟨σO, HO, h23⟩ (hgo.mono fun _ ⟨a1, a2, _⟩ ↦ ⟨a1, a2⟩) (fun h ↦ (hcell h).imp fun _ h ↦ ⟨(Nat.add_le_add_left hn c).trans h.1, h.2⟩) (.inr ⟨hread, ex, hx⟩) hrep (next17 hser) (next18 hser) start0))
      hpool (pool_after_23 (Block := Block) hl hm hke L E B hv hx Rp hparts A hser hP.1 (hgo.mono fun _ ⟨⟨a1, σ1, H1, a2, a3, a4, _⟩, a5, a6⟩ ↦ ⟨⟨a1, σ1, H1, _, _, ebl, kbl, rfl, a2, a3, a4⟩, a5, a6⟩) hr hbase hN)
  cases runs true with
  | whole chain clean => exact whole true chain clean nofun
  | stopped late =>
    cases runs false with
    | stopped stop first before order chain => exact .stopped ⟨ex, hx⟩ hser stop first before order chain
    | whole chain clean => exact whole false chain clean fun _ ↦ ⟨_, Nat.add_le_add_left (Nat.le_of_not_lt fun h ↦ clean _ (Nat.le_of_lt h) late) c, late⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_row
