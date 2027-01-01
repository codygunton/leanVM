module

public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
public import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePasses
public import ProverAsm.Contract.Prove.FaultRun
public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
public import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultNamed
public import ProverX64V3Clmul.Execute.ExecOnce.PublishFaultMid
public import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultSecond
public import ProverAsm.Contract.Prove.SetupsSet
public import ProverX64V3Clmul.Runtime.SetupsFrom
import ProverX64V3Clmul.Execute.ExecOnce.TopoBase
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.ExecOnce.CallerRepr
import ProverAsm.Heavy

/-!
# `cpu::prove`'s calls of `execute_once` on an input that fails, for a path or for each trace (x86-64)

**`faultCalls_in`** starts at `cpu::prove`'s call and is for each kind of chain (`CanIn μ`): some path, or each trace.

- `FaultCallsIn`: the first call; its call of `segments::run` with all that it has (`SeedCallAt`); all passes (`Heads`); and `FaultReturnedOf` after the last one, with directive 23 of `cpu::prove` after the return that gives the error (`A`; in `faultCalls_in` it is `FaultAt23`, with `TOPOLOGY` set at `cpu::prove`'s return after it: the call with the error left it so, and nothing is asked of it at the entry);
- `FaultCallsIn.stops`: from some stops to others, for the states on the list.

The way through `segments::run` is any `Way` with its passes `Heads`: `hway` is the contract of the call on this way, `hbind` says that the way takes a longer end, and `hthr` that it gives the chain. The return with an error needs the steps' `Vec` whole (`LanesOnErr`).

The stops are `WayStopOf .alloc`: a failed allocation, or an end of a setup in the given sets. Outside the setups no capacity overflow is among them, also not in a walk that fails.

The state at the call is a premise: `AtProve`, `PublishStart`, `ExecLoaded`, `TablesBuilt`. No caller is shown to meet it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState ExecError planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement (faultStatus)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.DispKit (namedLeg Runs CanIn ChainKind SetupsFrom SetupStopOf)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsOnOf)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkMemPre)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.ExecuteWith (OnceLeft)
open scoped List

open ProverAsm.Contract.Layout (TablesBuilt)
open ProverX64V3Clmul.Execute.WalkMem (LanesOnErr)

@[expose] public section

section
variable [ProverAsm.Model.End.Repr.CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S : Nat)
  (program : ProverAsm.Model.Shim.Program) (e : ExecError) (σ0 : RtState) (m0 : MachineData)

/-- **A return `r` of the call of `execute_once` at `m`** for the run that fails with `e`: the error, or no result if the call has segments (`seg`). -/
def OnceFaultBack (σ : RtState) (H : BitVec 64 → Prop) (seg : Bool) (m : MachineData) (r : MachineState) : Prop :=
  r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧
    ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (faultRun e) (faultRepr Block) b.rt (S + segRunFrame + frameSize) σ H program seg m r.data

end

section
variable [ProverAsm.Model.End.Repr.CallShape] [Host] (Stop A : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
  (program : ProverAsm.Model.Shim.Program) (e : ExecError) (bl0 : List HeapBlock) (σ0 : RtState) (m0 : MachineData)

/-- **The second call of `execute_once`, without segments**, on the path `L` after the states `D`, whose last one is the return `r` of the first call at `m`: the call at `m2`, with its precondition where the first call left
the process; its call `w` of `walk::<Mem>` at the program's seed with no stop; its return `r2` with the error; and 23 at `p`. -/
def FaultSecondOf (m : MachineData) (r : MachineState) (L D : List MachineState) : Prop :=
  ∃ (m2 : MachineData) (σ1 : RtState) (H1 : BitVec 64 → Prop), D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] <+ L ∧
    OnceLeft (publishVocab tb off σ0 m0 m0.dmem) (faultRun e) (faultRepr Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r.data σ1 H1 ∧
    (ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 ProverAsm.Model.End.Repr.callRepr b.rt (S + segRunFrame + frameSize) σ1 H1 x program bl0 false m2 ∧ ∀ Lw, CallerOwn b.rt b.S σ0 (Hm m0.dmem) x program bl0 x.rho m0 Lw → OwnElems σ1 H1 m2 program) ∧
    ∃ w, D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w] <+ L ∧ (Stop w ∨ (w.pc = Host.addrOf ke ∧ retOf w.data = Host.addrOf (k + 1250) ∧ SecondCallAt b.rt S x program σ1 H1 m2 w) ∧
      ∃ r2, D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w] ++ [r2] <+ L ∧ (Stop r2 ∨ OnceFaultBack Block b tb off S program e σ0 m0 σ1 H1 false m2 r2 ∧ ∃ p, D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w] ++ [r2] ++ [p] <+ L ∧ A p))

/-- **From the epilogue of `segments::run`, or from the call itself, the last of `D`**: the return `r` of the first call at `m`, and 23 at `p`; or, where it has no result, the second call. -/
def FaultReturnedOf (m : MachineData) (L D : List MachineState) : Prop :=
  ∃ r, D ++ [r] <+ L ∧ (Stop r ∨ OnceFaultBack Block b tb off S program e σ0 m0 σ0 (Hm m0.dmem) true m r ∧
    ((fieldOf r.data.dmem (reg m .rdi) 0 ≠ 2 ^ 64 - 1 ∧ ∃ p, D ++ [r] ++ [p] <+ L ∧ A p) ∨ fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1 ∧ FaultSecondOf Stop A Block b tb off S k ke Hm x program e bl0 σ0 m0 m r L (D ++ [r])))

end

/-- **All calls of `execute_once` from `cpu::prove`'s call at `m0`, the last of `D`**, for a run that fails with `e`: the first call at `m` with its precondition, where the witness's elements own their blocks if the caller of `cpu::prove` owns them (`CallerOwn`); its call `c` of `segments::run` with all that it has there; the passes from it
(`Heads`); and `FaultReturnedOf` after the epilogue of the last one. -/
def FaultCallsIn [ProverAsm.Model.End.Repr.CallShape] [Host] (Heads : (List MachineState → List MachineState → Prop) → List MachineState → SegRun.Top.Ctx → List MachineState → Prop) (Stop A : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx)
    (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (e : ExecError) (bl0 : List HeapBlock) (σ0 : RtState) (m0 : MachineData)
    (L D : List MachineState) : Prop :=
  ∃ m : MachineData, D ++ [⟨m, Kraken.label! executeOnceLabel⟩] <+ L ∧
    (ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 ProverAsm.Model.End.Repr.callRepr b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) x program bl0 true m ∧ ∀ Lw, CallerOwn b.rt b.S σ0 (Hm m0.dmem) x program bl0 x.rho m0 Lw → OwnElems σ0 (Hm m0.dmem) m program) ∧
    ∃ q, D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] <+ L ∧ (Stop q ∨ ∃ c, SeedCallIn b.rt tb off S k ks x program σ0 (Hm m0.dmem) m c ∧ q = ⟨c.m0, Host.addrOf c.k⟩ ∧
      Heads (FaultReturnedOf Stop A Block b tb off S k ke Hm x program e bl0 σ0 m0 m) L c (D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q]))

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc k ks ke : Nat} {Block : Type} {Et Ep : MachineState → Prop}

/-- **The calls with other stops**, where each stop among the states `L` goes over. `hH`: the same for the passes. -/
theorem FaultCallsIn.stops [ProverAsm.Model.End.Repr.CallShape] {Heads Heads' : (List MachineState → List MachineState → Prop) → List MachineState → SegRun.Top.Ctx → List MachineState → Prop} {Stop Stop' A : MachineState → Prop} {Hm : DataMem → BitVec 64 → Prop}
    {program : ProverAsm.Model.Shim.Program} {e : ExecError} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {L D : List MachineState} (hs : ∀ q ∈ L, Stop q → Stop' q)
    (hH : ∀ {End End' : List MachineState → List MachineState → Prop} {c D}, (∀ D, End L D → End' L D) → Heads End L c D → Heads' End' L c D)
    (h : FaultCallsIn Heads Stop A Block b tb off S k ks ke Hm x program e bl0 σ0 m0 L D) : FaultCallsIn Heads' Stop' A Block b tb off S k ks ke Hm x program e bl0 σ0 m0 L D := by
  have at_ : ∀ {D : List MachineState} {q : MachineState}, D ++ [q] <+ L → Stop q → Stop' q := fun h ↦ hs _ (h.subset (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨m, h1, h2, q, h3, h4⟩ := h
  refine ⟨m, h1, h2, q, h3, h4.imp (at_ h3) fun ⟨c, h5, h6, h7⟩ ↦ ⟨c, h5, h6, hH (End := FaultReturnedOf Stop A Block b tb off S k ke Hm x program e bl0 σ0 m0 m) (fun D ⟨r, r1, r2⟩ ↦ ⟨r, r1, r2.imp (at_ r1) (.imp_right (.imp_right (.imp_right ?_)))⟩) h7⟩⟩
  rintro ⟨m2, σ1, H1, s1, s2, s3, w, s4, s5⟩
  exact ⟨m2, σ1, H1, s1, s2, s3, w, s4, s5.imp (at_ s4) fun ⟨s6, r2, s7, s8⟩ ↦ ⟨s6, r2, s7, s8.imp_left (at_ s7)⟩⟩

/-- **The calls for a weaker fact at their end.** `hH`: the passes for another end. -/
theorem FaultCallsIn.ends [ProverAsm.Model.End.Repr.CallShape] {Heads : (List MachineState → List MachineState → Prop) → List MachineState → SegRun.Top.Ctx → List MachineState → Prop} {Stop A A' : MachineState → Prop} {Hm : DataMem → BitVec 64 → Prop}
    {program : ProverAsm.Model.Shim.Program} {e : ExecError} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData} {L D : List MachineState} (hA : ∀ q, A q → A' q)
    (hH : ∀ {End End' : List MachineState → List MachineState → Prop} {c D}, (∀ D, End L D → End' L D) → Heads End L c D → Heads End' L c D)
    (h : FaultCallsIn Heads Stop A Block b tb off S k ks ke Hm x program e bl0 σ0 m0 L D) : FaultCallsIn Heads Stop A' Block b tb off S k ks ke Hm x program e bl0 σ0 m0 L D := by
  obtain ⟨m, h1, h2, q, h3, h4⟩ := h
  refine ⟨m, h1, h2, q, h3, h4.imp_right fun ⟨c, h5, h6, h7⟩ ↦ ⟨c, h5, h6, hH (End := FaultReturnedOf Stop A Block b tb off S k ke Hm x program e bl0 σ0 m0 m) (fun D ⟨r, r1, r2⟩ ↦
    ⟨r, r1, r2.imp_right fun ⟨a, g⟩ ↦ ⟨a, g.imp (fun ⟨b1, p, b2, b3⟩ ↦ ⟨b1, p, b2, hA p b3⟩) (.imp_right ?_)⟩⟩) h7⟩⟩
  rintro ⟨m2, σ1, H1, s1, s2, s3, w, s4, s5⟩
  exact ⟨m2, σ1, H1, s1, s2, s3, w, s4, s5.imp_right fun ⟨s6, r2, s7, s8⟩ ↦ ⟨s6, r2, s7, s8.imp_right fun ⟨hb, p, hp, ha⟩ ↦ ⟨hb, p, hp, hA p ha⟩⟩⟩

/-- 23 of a run that fails, with nothing said of `TOPOLOGY` at the return. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.FaultAt23.le [ProverAsm.Model.End.Repr.CallShape] {kp : Nat} {V : ExecVocab} {rt : Runtime} {S' : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {e : ExecError} {m0 : MachineData} {p : MachineState}
    (h : FaultAt23 Block kp V.topoed rt S' σ0 H0 x program e m0 p) (tpr : Bool) : FaultAt23 Block kp (V.topoIf tpr) rt S' σ0 H0 x program e m0 p :=
  ⟨h.1, h.2.mono fun _ ⟨a, b, c⟩ ↦ ⟨a, b, c.topoed_le tpr⟩⟩

/-- **From `cpu::prove`'s call at `m0`, all calls of `execute_once` for a run whose walk fails with `e`**, for some path or for each trace (`μ`). -/
theorem faultCalls_in [ProverAsm.Model.End.Repr.CallShape] {tp : Bool} {μ : ChainKind} {Way : SegRun.Top.Ctx → (MachineState → Prop) → MachineState → Prop} {Heads : (List MachineState → List MachineState → Prop) → List MachineState → SegRun.Top.Ctx → List MachineState → Prop}
    {km kp kw : Nat} {program : ProverAsm.Model.Shim.Program} {e : ExecError} {m1 : ProverAsm.Model.Execute.Mem GPow} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData}
    {Hm : DataMem → BitVec 64 → Prop} {C : List MachineState} {a0 : MachineState}
    -- The chain's first state, in a run from the call `b` of Prove; the stops are those of the runs from `b`.
    (hr0 : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ a0)
    -- The way through `segments::run`: it takes a longer end, and it gives the chain with its passes.
    (hbind : ∀ {c : SegRun.Top.Ctx} {Q Q' : MachineState → Prop} {st : MachineState}, Way c Q st → (∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ (WayStopOf .alloc Et Ep b tb off r ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ r)) r) → Way c Q' st)
    (hthr : ∀ {c : SegRun.Top.Ctx} {Q : MachineState → Prop} {st : MachineState}, Way c Q st → ∀ (End : List MachineState → List MachineState → Prop) (C : List MachineState),
      (∀ C q, Eventually (step1 Host.exe) (fun r ↦ Q r ∨ (WayStopOf .alloc Et Ep b tb off r ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ r)) q → CanIn μ a0 C q (fun L ↦ End L (C ++ [q]))) → CanIn μ a0 C st (fun L ↦ Heads End L c (C ++ [st])))
    -- The placed code.
    (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw)
    (hpl : Placed ExecuteExecuteOnce.code k) (hkm : Placed ExecuteMemMem.code km) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (c1 : OnceCode) (c2 : SegRun.Top.SegRunPlaced) (c3 : ExtraPlaced)
    -- The state at `cpu::prove`'s call, and the run.
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ0 program bl0 m0) (hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0)
    (hl : ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off) (hb : TablesBuilt m0.dmem) (hv : ProverAsm.Statement.ValidInput x) (hf : FaultRun x program m1 e)
    -- The library and the stacks.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (henv : EnvLookupSite (b.rt.withBudget b.rt.budget) (S + segRunFrame) off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (h4 : S + segRunFrame + frameSize + 672 ≤ b.S - 1024) (h5 : b.S - 1024 + 1024 ≤ b.S)
    -- The setups' ends, as far as this run can call them; `SetupsEnd.wide` is the case of the trusted contracts. For `tp = true`, `TOPOLOGY` is set at `cpu::prove`'s call, and `Et` can be empty.
    (hN : SetupsFrom tp m0.dmem Et Ep b.rt tb off) (hT : tp = true → TopologySet m0.dmem)
    -- The contract of `segments::run` on the way.
    (hway : ∀ {Sd S1 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (e : SegRun.Top.Ctx), e.k = ks → e.rt = b.rt.withBudget b.rt.budget → e.S = S → e.σ0.tls 0 = tb →
      SegRun.Top.Serial.CallLib e (e.σ0.tls 0) (e.σ0.tls 0 + addrOf workerIdDtpoffLabel) off Sd → SegRun.Top.Serial.LaunchLib e off S1 →
      SegRun.Top.OnceEntry (fun s ↦ SegRun.Top.Serial.LoopBy s ∧ SegRun.Top.Serial.ShortBy s) (e.σ0.tls 0 + addrOf workerIdDtpoffLabel) off σs ms H e →
      (∀ q, Hints.TableMem e.tb0 q → HeldMem e.σ0 H q) → TablesKept w e.σ0 e.m0.dmem H →
      (PoolUninit ms.dmem → PoolUninit m0.dmem) →
      SegRun.Top.FewKit e.K ∧ e.plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ e.x0 = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 →
      Way e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧ SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) (e.σ0.tls 0 + addrOf workerIdDtpoffLabel) off σs ms).tabled w).whole e.rt e.S
        e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data ∧ LanesOnErr r.data.dmem (reg e.m0 .rdi) (reg e.m0 .r8)) ⟨e.m0, Host.addrOf e.k⟩) :
    CanIn μ a0 C ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ FaultCallsIn Heads (WayStopOf .alloc Et Ep b tb off) (FaultAt23 Block kp (publishVocab tb off σ0 m0 m0.dmem).topoed b.rt b.S σ0 (Hm m0.dmem) x program e m0) Block b tb off S k ks ke Hm x program e bl0 σ0 m0 L (C ++ [⟨m0, Kraken.label! cpuProveLabel⟩])) := by
  -- the first call
  have e1 : WalkMem.walkFrame = 2688 := rfl
  have e2 : SegRun.workerFrame = 2096 := rfl
  have hlib := contracts_up hRC.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  obtain ⟨PR, L0, -, hpp, hpi, hLs, conv⟩ := caller_repr hs.pre hs.inputs
  refine .next (publish_fault_mid (Block := Block) (e := e) (Q := TopologySet) (Vr := (publishVocab tb off σ0 m0 m0.dmem).topoed) (ExecVocab.keeps_topology _) (fun h q ↦ ⟨h, q⟩) hcp hcw hs A.shared hT hpp hpi hlib.1 hlib.2.2.2.2.2.2.2.2.1 h4 h5) fun s ⟨⟨_, hw, hc⟩, p1, hgo⟩ _ _ ↦ ?_
  obtain ⟨m, pc⟩ := s
  obtain rfl : pc = Kraken.label! executeOnceLabel := hc.pc
  have hemp : onceBuf m = [] := hc.empty (V := publishVocab tb off σ0 m0 m0.dmem) (Sc := b.S - 1024) hw hs.rate hpp ⟨tabled_start hs.shared.1, hs.shared.2⟩ hpi A.shared.hole (fun q hq ↦ A.shared.live q (.inl hq)) (by omega) (by omega)
  obtain ⟨p1, hown⟩ := conv p1
  replace hown := hown fun b hb ↦ (hLs b hb).1
  clear hc hw
  refine CanIn.mono ?_ fun _ _ (h : ∃ q, C ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] <+ _ ∧ _) ↦ ⟨m, (List.sublist_append_left _ _).trans h.choose_spec.1, ⟨p1.base, hown⟩, h⟩
  -- the stops, in the run from Prove's entry
  let G (st : MachineState) : Prop := WayStopOf .alloc Et Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st
  have gone : ∀ {st : MachineState}, G st → Runs Host.exe a0 st → WayStopOf .alloc Et Ep b tb off st := fun h hr ↦ h.resolve_right fun hn ↦ hn (hr0.trans hr)
  have hab : ∀ st, AllocAbort st → G st := fun _ h ↦ .inl (.inl h)
  have hset : SetupsFrom tp m0.dmem G G (b.rt.withBudget b.rt.budget) tb off := hN.tied (s0 := ⟨b.m0, Host.addrOf b.k⟩) (G := WayStopOf .alloc Et Ep b tb off) fun _ _ h ↦ .inr h
  -- from a state after which each run comes to the first call's return
  have back : ∀ {D : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun r ↦ (r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧
      OnceFactPost ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) TopologySet (faultRun e) (faultRepr Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r.data) ∨ G r) a →
      CanIn μ a0 D a (fun L ↦ FaultReturnedOf (WayStopOf .alloc Et Ep b tb off) (FaultAt23 Block kp (publishVocab tb off σ0 m0 m0.dmem).topoed b.rt b.S σ0 (Hm m0.dmem) x program e m0) Block b tb off S k ke Hm x program e bl0 σ0 m0 m L (D ++ [a])) := fun {D a} h ↦ by
    refine .next h fun r he k0 k1 ↦ ?_
    rcases he with he | he
    swap
    · exact .pure fun _ hL ↦ ⟨r, hL, .inl (gone he (k0.trans k1))⟩
    by_cases hnone : fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1
    swap
    · refine CanIn.mono ?_ fun _ _ (h : ∃ p, D ++ [a] ++ [r] ++ [p] <+ _ ∧ _) ↦ ⟨r, (List.sublist_append_left _ _).trans h.choose_spec.1, .inr ⟨⟨he.1, he.2.1, he.2.2.post.base⟩, .inl ⟨hnone, h⟩⟩⟩
      obtain ⟨σ1, H1, hleft, hq⟩ := he.2.2.left
      exact .next (hgo r he.1 he.2.1 σ1 H1 hleft hq) fun p hp _ _ ↦ .pure fun _ hL ↦ ⟨p, hL, (hp.resolve_right fun h ↦ hnone h.1).2⟩
    -- no result: the second call
    obtain ⟨σ1, H1, hleft, hq⟩ := he.2.2.left
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨r, hL, .inr ⟨⟨he.1, he.2.1, he.2.2.post.base⟩, .inr ⟨hnone, h⟩⟩⟩
    refine .next (hgo r he.1 he.2.1 σ1 H1 hleft hq) fun s hs2 _ _ ↦ ?_
    obtain ⟨-, g1, g2, g3⟩ := hs2.resolve_left fun h ↦ h.1 hnone
    obtain ⟨m2, pc⟩ := s
    obtain rfl : pc = Kraken.label! executeOnceLabel := g1
    obtain ⟨g2', hown2⟩ := conv g2
    replace hown2 := hown2 (live_after hleft.1 p1 hemp hLs)
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨m2, σ1, H1, hL, ProverX64V3Clmul.Shim.ExecuteWith.OnceLeft.base (b := tp) hleft, ⟨g2'.base, hown2⟩, h⟩
    refine .next (second_fault_few (tp := tp) (Block := Block) (Stp := G) (Cs := AllocAbort) (rt := b.rt) (Sl := b.rt.budget) hpl hkm c1 c2 hb hs hl A.made hv hf hRC hdk henv h1 h2 h3 hab (fun _ h ↦ h)
      allocAbort_ok hset g2') fun w hw k0 k1 ↦ ?_
    rcases hw with hw | ⟨w1, w2, w3, w4⟩
    · exact .pure fun _ hL ↦ ⟨w, hL, .inl (gone hw (k0.trans k1))⟩
    have at_ : w.pc = Host.addrOf ke := w1.trans (hke.label (j := 0) ExecuteMem.entry_at)
    refine .next w4 fun r2 hr2 j0 j1 ↦ ?_
    rcases hr2 with hr2 | hr2
    swap
    · exact .pure fun _ hL ↦ ⟨w, (List.sublist_append_left _ _).trans hL, .inr ⟨⟨at_, w2, w3⟩, r2, hL, .inl (gone hr2 (j0.trans j1))⟩⟩
    refine .next (g3 r2 hr2.1 hr2.2.1 hr2.2.2.post (hr2.2.2.fact faultRun_some)) fun p hp _ _ ↦ .pure fun _ hL ↦ ?_
    have hL2 := (List.sublist_append_left _ _).trans hL
    exact ⟨w, (List.sublist_append_left _ _).trans hL2, .inr ⟨⟨at_, w2, w3⟩, r2, hL2, .inr ⟨⟨hr2.1, hr2.2.1, hr2.2.2.post.base⟩, p, hL, hp⟩⟩⟩
  refine .next (once_fault_named (tp := tp) (Block := Block) (Stp := G) (Cs := AllocAbort) (rt := b.rt) (Sl := b.rt.budget) (Way := Way) (@hbind) hpl hkm c1 c2 c3 hks hb hs hl A.made hv hf hRC hdk henv h1 h2 h3 hab (fun _ h ↦ h) allocAbort_ok hset (@hway) p1) fun q hq k0 k1 ↦ ?_
  rcases hq with hq | ⟨c, hcall, hqe, hway'⟩
  · exact .pure fun _ hL ↦ ⟨q, hL, .inl (gone hq (k0.trans k1))⟩
  refine CanIn.mono ?_ fun _ hL h ↦ ⟨q, hL, .inr ⟨c, hcall, hqe, h⟩⟩
  exact hthr hway' (fun L D ↦ FaultReturnedOf (WayStopOf .alloc Et Ep b tb off) (FaultAt23 Block kp (publishVocab tb off σ0 m0 m0.dmem).topoed b.rt b.S σ0 (Hm m0.dmem) x program e m0) Block b tb off S k ke Hm x program e bl0 σ0 m0 m L D) _ fun _ _ h ↦ back h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.faultCalls_in
