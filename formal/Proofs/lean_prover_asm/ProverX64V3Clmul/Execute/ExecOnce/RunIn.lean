module

public import ProverX64V3Clmul.Execute.ExecOnce.SeedCallAt
public import ProverX64V3Clmul.Execute.ExecOnce.SecondNamed
import ProverX64V3Clmul.Execute.ExecOnce.OnceWay
public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughMid
public import ProverX64V3Clmul.Execute.ExecOnce.ProveInOrder
public import ProverX64V3Clmul.Execute.SegRun.Top.PassesFull
public import ProverX64V3Clmul.Execute.SegRun.Top.LimitStops
import ProverX64V3Clmul.Execute.ExecOnce.SecondThrough
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Contract.Prove.RunLibs
public import ProverAsm.Contract.Prove.SetupsSet
public import ProverX64V3Clmul.Runtime.SetupsFrom
import ProverX64V3Clmul.Execute.ExecOnce.TopoBase
import ProverX64V3Clmul.Execute.ExecOnce.CallerRepr
import ProverAsm.Heavy

/-!
# `cpu::prove`'s calls of `execute_once` for a program whose serial run halts, for a path or for each trace (x86-64)

**`runCalls_in`** starts at `cpu::prove`'s call and is for each kind of chain (`CanIn μ`): some path, or each trace. `RunCallsIn` names, in this order:

1. the first call of `execute_once`, with its precondition;
2. its call of `segments::run` at the program's seed, with all that it has there (`SeedCallAt`: the arguments, the return address, `TABLES`, the plan's buffers, the pool, the kit);
3. all passes of its loop (`HeadsFullOf`): the call and the return of each walk, the launch (2006), the end of the pool's setup (2028) where there is none, the join (2131) and what follows it;
4. the return of the first call;
5. where it has no result: the second call, without segments, its call of `walk::<Mem>` at the seed, the walk's return and the second call's return (`RunSecondIn`);
6. after the return that gives the run: directive 23 of `cpu::prove`, where `A` holds. In `runCalls_in` this is `MidOf`: the published run, and `prove_execution`'s entry after it. No stop is between the two.

In the place of a state from 2 to 5 there may be a stop of `Stop`. `F`: how the next state after the named ones is read (`LegRead`): `namedLeg` in `runCalls_in`; `RunCallsIn.first`: `firstLeg`, so a stop is the first one after the state that is named before it.

**The program is the C entry's** (`shimShape`): nothing is said here of one with function ranges and source lines.

The run may have read a cell that no one wrote. The state at the call is a premise (`AtProve`); no caller is shown to meet it. What comes after 23 is in `CallEnds`. **Not said**: that a named state is the first at its address; that this 23 and the one of `CallEnds` are one place.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.DispKit (LegRead namedLeg firstLeg leg_first Runs CanIn ChainKind SetupStopOf SetupsFrom)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsFullOf SegWayFullIn SegWayFullIn.bind segRun_full_in)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop allocAbort_ok)
open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.ExecuteWith (OnceLeft)
open scoped List

@[expose] public section

section
variable [ProverAsm.Model.End.Repr.CallShape] [Host] (F : LegRead) (Stop A : MachineState → Prop) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (H0 : BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
  (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (bl0 : List HeapBlock) (σ0 : RtState) (m0 : MachineData)

/-- **The return `r` of the call of `execute_once` at `m`**, for the serial run `y`, `es`: this run in memory, or no result if the call has segments (`seg`). `σ`, `H`: the runtime and the shared memory at the call. -/
def OnceRunBack (σ : RtState) (H : BitVec 64 → Prop) (seg : Bool) (m : MachineData) (r : MachineState) : Prop :=
  r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧
    ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) b.rt (S + segRunFrame + frameSize) σ H program seg m r.data

/-- **The second call of `execute_once`, without segments**, on the path `L` after the states `D`, whose last one is the return `r` of the first call at `m`: the call at `m2`, with its precondition where the first call left
the process; its call `w` of `walk::<Mem>` at the program's seed with no stop, which returns to 1250; the walk's return `e` with its postcondition; the second call's return `r2` with the run; and 23 at `p`. -/
def RunSecondIn (m : MachineData) (r : MachineState) (L D : List MachineState) : Prop :=
  ∃ (m2 : MachineData) (σ1 : RtState) (H1 : BitVec 64 → Prop), D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] <+ L ∧
    OnceLeft (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) b.rt (S + segRunFrame + frameSize) σ0 H0 program true m r.data σ1 H1 ∧
    (ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 ProverAsm.Model.End.Repr.callRepr b.rt (S + segRunFrame + frameSize) σ1 H1 x program bl0 false m2 ∧ ∀ Lw, CallerOwn b.rt b.S σ0 H0 x program bl0 x.rho m0 Lw → OwnElems σ1 H1 m2 program) ∧
    ∃ w, F L Stop (D ++ [⟨m2, Kraken.label! executeOnceLabel⟩]) w ∧ (Stop w ∨ (w.pc = Host.addrOf ke ∧ retOf w.data = Host.addrOf (k + 1250) ∧ SecondCallAt b.rt S x program σ1 H1 m2 w) ∧
      ∃ (K : WalkMem.MemWalkKit) (σ : RtState) (bl : List Region) (t : Option Hints.GPowHdr), K.Held = rowsHeld.Held ∧
        WalkCall K b.rt (S + 2448) σ (onePlan program) x.prog (firstState x program) [] .never bl t w ∧
        ∃ e, F L Stop (D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w]) e ∧ (Stop e ∨ (e.pc = retOf w.data ∧ rspOf e.data = rspOf w.data + 8#64 ∧
            WalkMem.WalkMemPost K b.rt (S + 2448) σ (onePlan program) x.prog (firstState x program) [] .never bl w.data e.data) ∧
          ∃ r2, D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w] ++ [e] ++ [r2] <+ L ∧ OnceRunBack Block b tb off S program y es σ0 m0 σ1 H1 false m2 r2 ∧
            ∃ p, D ++ [⟨m2, Kraken.label! executeOnceLabel⟩] ++ [w] ++ [e] ++ [r2] ++ [p] <+ L ∧ A p))

/-- **From the epilogue of `segments::run`, the last of `D`**: the return `r` of the first call at `m`, and 23 at `p`; or, where it has no result, the second call. -/
def RunReturnedIn (m : MachineData) (L D : List MachineState) : Prop :=
  ∃ r, F L Stop D r ∧ (Stop r ∨ OnceRunBack Block b tb off S program y es σ0 m0 σ0 H0 true m r ∧
    ((fieldOf r.data.dmem (reg m .rdi) 0 ≠ 2 ^ 64 - 1 ∧ ∃ p, D ++ [r] ++ [p] <+ L ∧ A p) ∨ fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1 ∧ RunSecondIn F Stop A Block b tb off S k ke H0 x program y es bl0 σ0 m0 m r L (D ++ [r])))

/-- **All calls of `execute_once` from `cpu::prove`'s call at `m0`, the last of `D`**, for a program whose serial run `y`, `es` halts: the first call at `m` with its precondition, where the witness's elements own their blocks if the caller of `cpu::prove` owns them (`CallerOwn`); its call `c` of `segments::run` with all that
it has there; all passes from it; and `RunReturnedIn` after the epilogue of the last one. -/
def RunCallsIn (L D : List MachineState) : Prop :=
  ∃ m : MachineData, D ++ [⟨m, Kraken.label! executeOnceLabel⟩] <+ L ∧
    (ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 ProverAsm.Model.End.Repr.callRepr b.rt (S + segRunFrame + frameSize) σ0 H0 x program bl0 true m ∧ ∀ Lw, CallerOwn b.rt b.S σ0 H0 x program bl0 x.rho m0 Lw → OwnElems σ0 H0 m program) ∧
    ∃ q, F L Stop (D ++ [⟨m, Kraken.label! executeOnceLabel⟩]) q ∧ (Stop q ∨ ∃ c, SeedCallIn b.rt tb off S k ks x program σ0 H0 m c ∧ q = ⟨c.m0, Host.addrOf c.k⟩ ∧
      HeadsFullOf F Stop off (RunReturnedIn F Stop A Block b tb off S k ke H0 x program y es bl0 σ0 m0 m L) L c (D ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q]))

end

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc cd kp k ks ke : Nat} {Block : Type} {Et Ep : MachineState → Prop}

/-- **The chain for other stops**: each stop of `Stop` in it is a state of the path. -/
theorem RunCallsIn.stops [ProverAsm.Model.End.Repr.CallShape] {Stop Stop' A : MachineState → Prop} {H0 : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData}
    {L D : List MachineState} (hs : ∀ q ∈ L, Stop q → Stop' q) (h : RunCallsIn namedLeg Stop A Block b tb off S k ks ke H0 x program y es bl0 σ0 m0 L D) : RunCallsIn namedLeg Stop' A Block b tb off S k ks ke H0 x program y es bl0 σ0 m0 L D := by
  have mem : ∀ {D : List MachineState} {q : MachineState}, D ++ [q] <+ L → q ∈ L := fun h ↦ h.subset (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨m, h1, h2, q, h3, h⟩ := h
  refine ⟨m, h1, h2, q, h3, h.imp (hs q (mem h3)) fun ⟨c, h4, h5, h⟩ ↦ ⟨c, h4, h5, h.map hs fun D ⟨r, g1, g⟩ ↦ ⟨r, g1, g.imp (hs r (mem g1)) (.imp_right (.imp_right (.imp_right ?_)))⟩⟩⟩
  exact fun ⟨m2, σ1, H1, g2, g3, g4, w, g5, g⟩ ↦ ⟨m2, σ1, H1, g2, g3, g4, w, g5, g.imp (hs w (mem g5)) (.imp_right fun ⟨K, σ, bl, t, g6, g7, e, g8, g⟩ ↦ ⟨K, σ, bl, t, g6, g7, e, g8, g.imp_left (hs e (mem g8))⟩)⟩

/-- **The chain for a weaker fact at its end.** -/
theorem RunCallsIn.ends [ProverAsm.Model.End.Repr.CallShape] {Stop A A' : MachineState → Prop} {H0 : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData}
    {L D : List MachineState} (hA : ∀ q, A q → A' q) (h : RunCallsIn namedLeg Stop A Block b tb off S k ks ke H0 x program y es bl0 σ0 m0 L D) : RunCallsIn namedLeg Stop A' Block b tb off S k ks ke H0 x program y es bl0 σ0 m0 L D := by
  obtain ⟨m, h1, h2, q, h3, h⟩ := h
  refine ⟨m, h1, h2, q, h3, h.imp_right fun ⟨c, h4, h5, h⟩ ↦ ⟨c, h4, h5, h.map (fun _ _ ↦ id) fun D ⟨r, g1, g⟩ ↦ ⟨r, g1, g.imp_right fun ⟨a, g⟩ ↦ ⟨a, g.imp (fun ⟨b1, p, b2, b3⟩ ↦ ⟨b1, p, b2, hA p b3⟩) (.imp_right ?_)⟩⟩⟩⟩
  exact fun ⟨m2, σ1, H1, g2, g3, g4, w, g5, g⟩ ↦ ⟨m2, σ1, H1, g2, g3, g4, w, g5, g.imp_right fun ⟨w1, K, σ, bl, t, g6, g7, e, g8, g⟩ ↦ ⟨w1, K, σ, bl, t, g6, g7, e, g8, g.imp_right fun ⟨e1, r2, g9, hb, p, hp, ha⟩ ↦ ⟨e1, r2, g9, hb, p, hp, hA p ha⟩⟩⟩

/-- **The chain where each stop is the first one after the state that is named before it.** -/
theorem RunCallsIn.first [ProverAsm.Model.End.Repr.CallShape] {Stop A : MachineState → Prop} {H0 : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData}
    {L D : List MachineState} (h : RunCallsIn namedLeg Stop A Block b tb off S k ks ke H0 x program y es bl0 σ0 m0 L D) : RunCallsIn firstLeg Stop A Block b tb off S k ks ke H0 x program y es bl0 σ0 m0 L D := by
  obtain ⟨m, h1, h2, h⟩ := h
  refine ⟨m, h1, h2, leg_first h fun q ⟨c, h4, h5, h⟩ ↦ ⟨c, h4, h5, h.first fun D h ↦ leg_first h fun r g ↦ ⟨g.1, g.2.imp_right (.imp_right ?_)⟩⟩⟩
  exact fun ⟨m2, σ1, H1, g2, g3, g4, g⟩ ↦ ⟨m2, σ1, H1, g2, g3, g4, leg_first g fun w ⟨g5, K, σ, bl, t, g6, g7, g⟩ ↦ ⟨g5, K, σ, bl, t, g6, g7, leg_first g fun _ ↦ id⟩⟩

/-- **From `cpu::prove`'s call at `m0`, all calls of `execute_once` for a program whose serial run halts**, for some path or for each trace (`μ`). `a0`: where the chain starts, on a run from `b`'s entry; the stops are those of
the runs from this entry. -/
theorem runCalls_in [ProverAsm.Model.End.Repr.CallShape] {tp : Bool} {μ : ChainKind} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData}
    {Hm : DataMem → BitVec 64 → Prop} {C : List MachineState} {a0 : MachineState} (hr0 : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ a0)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups, as far as this run can call them. For `tp = true`, `TOPOLOGY` is set at `cpu::prove`'s call, and `Et` can be empty.
    (hN : SetupsFrom tp m0.dmem Et Ep b.rt tb off) (hT : tp = true → TopologySet m0.dmem)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at `cpu::prove`'s call, and the run.
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ0 program bl0 m0) (hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0)
    (hld : ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off) (hb : TablesBuilt m0.dmem) (hv : ProverAsm.Statement.ValidInput x) (hser : SerialRun x program m1 y es) :
    CanIn μ a0 C ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ RunCallsIn namedLeg (WayStopOf md Et Ep b tb off) (MidOf PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ0 b.m0 m0 (Hm m0.dmem) x program bl0 x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks ke (Hm m0.dmem) x program y es bl0 σ0 m0 L (C ++ [⟨m0, Kraken.label! cpuProveLabel⟩])) := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have henv := envLookup_once hvar hget hge hs B.contracts h1 h3
  -- the stops, in the run from `b`'s entry
  let G (st : MachineState) : Prop := WayStopOf md Et Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st
  have gone : ∀ {st : MachineState}, G st → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st → WayStopOf md Et Ep b tb off st := fun h hr ↦ h.resolve_right fun hn ↦ hn hr
  have hab : ∀ st, AllocAbort st → G st := fun _ h ↦ .inl (.inl (md.ofAbort (fun _ h ↦ .inl h.1) h))
  have hset : SetupsFrom tp m0.dmem G G (b.rt.withBudget b.rt.budget) tb off := hN.tied (s0 := ⟨b.m0, Host.addrOf b.k⟩) (G := WayStopOf md Et Ep b tb off) fun _ _ h ↦ .inr h
  -- the first call
  obtain ⟨PR, L0, hPR, hpp, hpi, hLs, conv⟩ := caller_repr hs.pre hs.inputs
  refine .next (publish_through_mid (N := PagesOf) (fun h ↦ h.1) hcp hcw hs A.shared hb hT hPR hpp hpi (e := serialExec (Block := Block) program y es) (ks := ⟨y.2.2.toList⟩) (So := S + segRunFrame + frameSize) hlib.1 (by omega) (by omega))
    fun s ⟨_, hw, hc, p1, hgo⟩ r0 r1 ↦ ?_
  obtain ⟨m, pc⟩ := s
  obtain rfl : pc = Kraken.label! executeOnceLabel := hc.pc
  have hemp : onceBuf m = [] := hc.empty (V := publishVocab tb off σ0 m0 m0.dmem) (Sc := b.S - 1024) hw hs.rate hpp ⟨tabled_start hs.shared.1, hs.shared.2⟩ hpi A.shared.hole (fun q hq ↦ A.shared.live q (.inl hq)) (by omega) (by omega)
  obtain ⟨p1, hown⟩ := conv p1
  replace hown := hown fun b hb ↦ (hLs b hb).1
  clear hc hw
  refine CanIn.mono ?_ fun _ _ (h : ∃ q, C ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] <+ _ ∧ _) ↦ ⟨m, (List.sublist_append_left _ _).trans h.choose_spec.1, ⟨p1.base, hown⟩, h⟩
  -- from a state after which each run comes to the first call's return
  have back : ∀ {D : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun r ↦ (r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r.data) ∨ G r) a →
      CanIn μ a0 D a (fun L ↦ RunReturnedIn namedLeg (WayStopOf md Et Ep b tb off) (MidOf PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ0 b.m0 m0 (Hm m0.dmem) x program bl0 x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ke (Hm m0.dmem) x program y es bl0 σ0 m0 m L (D ++ [a])) := fun {D a} h ↦ by
    refine .next h fun r he k0 k1 ↦ ?_
    rcases he with he | he
    swap
    · exact .pure fun _ hL ↦ ⟨r, hL, .inl (gone he ((hr0.trans k0).trans k1))⟩
    by_cases hnone : fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1
    swap
    · refine CanIn.mono ?_ fun _ _ (h : ∃ p, D ++ [a] ++ [r] ++ [p] <+ _ ∧ _) ↦ ⟨r, (List.sublist_append_left _ _).trans h.choose_spec.1, .inr ⟨⟨he.1, he.2.1, he.2.2.base⟩, .inl ⟨hnone, h⟩⟩⟩
      obtain ⟨σ1, H1, hleft⟩ := id he.2.2
      exact .next (hgo r he.1 he.2.1 σ1 H1 hleft) fun p hp _ _ ↦ .pure fun _ hL ↦ ⟨p, hL, (hp.resolve_right fun h ↦ hnone h.1).2⟩
    -- no result: the second call
    obtain ⟨σ1, H1, hleft⟩ := id he.2.2
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨r, hL, .inr ⟨⟨he.1, he.2.1, he.2.2.base⟩, .inr ⟨hnone, h⟩⟩⟩
    refine .next (hgo r he.1 he.2.1 σ1 H1 hleft) fun s hs2 _ _ ↦ ?_
    obtain ⟨-, g1, g2, g3⟩ := hs2.resolve_left fun h ↦ h.1 hnone
    obtain ⟨m2, pc⟩ := s
    obtain rfl : pc = Kraken.label! executeOnceLabel := g1
    obtain ⟨g2, hown2⟩ := conv g2
    replace hown2 := hown2 (live_after hleft.1 p1 hemp hLs)
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨m2, σ1, H1, hL, ProverX64V3Clmul.Shim.ExecuteWith.OnceLeft.base (b := tp) hleft, ⟨g2.base, hown2⟩, h⟩
    refine .next (second_named (tp := tp) (Block := Block) (Stp := G) (Cs := AllocAbort) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) hpl c1 c2 hs hld A.made hv hser B.contracts B.df henv h1 h2 h3 hab (fun _ h ↦ h)
      allocAbort_ok hset g2) fun w hw k0 k1 ↦ ?_
    rcases hw with hw | ⟨-, w1, w2, wn, KW, σw, bl', tw, w3, w4, w5⟩
    · exact .pure fun _ hL ↦ ⟨w, hL, .inl (gone hw ((hr0.trans k0).trans k1))⟩
    replace w1 : w.pc = Host.addrOf ke := w1.trans (hke.label (j := 0) ExecuteMem.entry_at)
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨w, hL, .inr ⟨⟨w1, w2, wn hb⟩, KW, σw, bl', tw, w3, w4, h⟩⟩
    refine .next w4.returns fun e he _ _ ↦ ?_
    rcases he with he | he
    · exact .pure fun _ hL ↦ ⟨e, hL, .inl (.inl (md.ofAbort (fun _ h ↦ .inl h.1) he))⟩
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨e, hL, .inr ⟨he, h⟩⟩
    exact .next (w5 e he.1 he.2.1 he.2.2) fun r2 hr2 _ _ ↦ .next (g3 r2 hr2.1 hr2.2.1 hr2.2.2) fun p hp _ _ ↦ .pure fun _ hL ↦ ⟨r2, (List.sublist_append_left _ _).trans hL, ⟨hr2.1, hr2.2.1, hr2.2.2.base⟩, p, hL, hp⟩
  -- the call of `segments::run`, and all passes
  refine .next (once_named (tp := tp) (Block := Block) (Stp := G) (Cs := AllocAbort) (Way := SegWayFullIn μ a0 G (WayStopOf md Et Ep b tb off) off) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) (fun h ↦ SegWayFullIn.bind h)
    hpl hkm c1 c2 c3 hks hs hld A.made hv hser B.contracts B.df henv h1 h2 h3 hab (fun _ h ↦ h) allocAbort_ok hset
    (fun e a1 a2 a3 a4 hpu L F hE hT' hk _ ⟨f1, f2, f3⟩ ↦ segRun_full_in (J := md.Stops JoinStop) (fun _ h hr ↦ gone h (hr0.trans hr)) md.stopsOk
      (fun _ k0 k1 k2 k3 F' ↦ SegRun.Top.SegMode.passStops (md := md) hmd hv A.made hser (k1 ▸ f1) (k2.trans f2) (k3.trans f3) c2.merge (by rw [k0, a2]; exact .of_contracts B.contracts.withBudget) F' fun _ h ↦ .inl (.inl h)) (fun _ h ↦ .inl (.inl h))
      (by rw [a2, a4]; exact fun hu ↦ hset.pool (hpu hu)) L F (a1 ▸ hks) (by rw [a2, a4]; exact B.contracts.withBudget.1)
      (show b.rt.budget ≤ e.S by rw [a3]; have e1 : WalkMem.walkFrame = 2688 := rfl; have e2 : SegRun.workerFrame = 2096 := rfl; omega) hE hT' hk) p1) fun q hq k0 k1 ↦ ?_
  rcases hq with hq | ⟨c, ⟨-, hcall⟩, hqe, hthr⟩
  · exact .pure fun _ hL ↦ ⟨q, hL, .inl (gone hq ((hr0.trans k0).trans k1))⟩
  refine CanIn.mono ?_ fun _ hL h ↦ ⟨q, hL, .inr ⟨c, hcall hb, hqe, h⟩⟩
  exact hthr (fun L D ↦ RunReturnedIn namedLeg (WayStopOf md Et Ep b tb off) (MidOf PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ0 b.m0 m0 (Hm m0.dmem) x program bl0 x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ke (Hm m0.dmem) x program y es bl0 σ0 m0 m L D) _ fun _ _ h ↦ back h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunCallsIn.stops
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunCallsIn.ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunCallsIn.first
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.runCalls_in
