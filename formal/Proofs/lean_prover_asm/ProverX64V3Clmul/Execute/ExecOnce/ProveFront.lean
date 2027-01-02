module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveBuildEach
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.LateProve
import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverX64V3Clmul.Execute.ExecOnce.RestartOwned
import ProverX64V3Clmul.Runtime.MetPlaces
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Contract.Prove.Handoff.ExecutionInCuts
import ProverAsm.Heavy

/-!
# A call of Prove up to the build's start (x86-64)

**`front_of_started`**: each run from `start`'s return comes to the build's start (118, `BuildStart`), or Prove returned (`EarlyBack`, `LateBack`), or the run is at a stop on the way (`FrontStop`). It is the first part of `passes_of_started_in` (`ProvePasses.lean`). Here the code is asked only as far as the run goes: the
list of placed functions may lack `drain` and `prove_execution` (`ListPlacedBut`), and one of `prove_execution`'s cuts of the build may be data (`FrontPlaced`). So it holds also at a host that stands still at such a place (`standHost`).

The chain names `prove_execution`'s entry `q` and then the build's start `s`, in this order, among the run's own states.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverAsm.Contract.Prove.PlacedCode (ListPlacedBut MorePlaced FrontCode frontCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts fieldOf)
open ProverAsm.Model.End.Repr (CallShape callRepr shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Layout.X64.Frag (FrontPlaced)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.SegRun.Top (SegMode)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open scoped List

@[expose] public section

/-- **A stop of a call of Prove before the build's start**: a failed allocation, an end in a setup that `execute_once` calls (in `Et`, `Ep`), a stop that a dispatch of `segments::run` can have (`JoinStop`), or a stop in `layout_of`. These are `RunStop`'s cases but the setup of `POOL` in the build. -/
inductive FrontStop [Host] (md : SegMode) (Et Ep : MachineState → Prop) (Lc : LayoutEnds) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (st : MachineState) : Prop
  | alloc (h : AllocAbort st)
  | setup (h : SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st)
  | segment (h : md.Stops JoinStop st)
  | layout {d : MachineData} (at_ : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨d, Host.addrOf (cd + 69)⟩) (h : LayoutStopOf Lc b.rt (execStack b) cd d st)

/-- **The list `L` has `prove_execution`'s entry and later the build's start with its facts** (`BuildStart`), **or a return of Prove or a stop before the build's start.** -/
def FrontOn [Host] (md : SegMode) (Et Ep : MachineState → Prop) (Lc : LayoutEnds) (Block : Type) (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (M : BitVec 64 → Prop) (t : Option Hints.GPowHdr)
    (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (L : List MachineState) : Prop :=
  (∃ q s σ M' hold a, [q, s] <+ L ∧ BuildStart b (sharedMem tb M t) tb off cd x ex.memory Rp.steps q s σ M' hold a) ∨
    ∃ q ∈ L, EarlyBack C₀ b tb off M x q ∨ (∃ program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb off M t x program y es q) ∨ FrontStop md Et Ep Lc b tb off cd q

end

public section

private theorem mem_of_last {D L : List MachineState} {q : MachineState} (h : D ++ [q] <+ L) : q ∈ L := h.subset (List.mem_append_right _ (List.mem_singleton_self q))

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **Each run from `start`'s return `r` comes to the build's start, or to a return of Prove or a stop before** (`FrontOn`). The premises are those of `run_passes_of_started_in`, with the code weaker. -/
theorem front_of_started {μ : DispKit.ChainKind} {md : SegMode} {W Et Ep : MachineState → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlacedBut) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : FrontPlaced cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- the state at `start`'s return
    {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ [⟨b.m0, Host.addrOf b.k⟩] r (FrontOn md Et Ep Lc Block C₀ b tb off cd M t x Rp) := by
  have K := frontCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have b3 := B.layout
  have hS : 3968 ≤ b.S := by omega
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain rfl := I.cellEq
  refine .next (started_to_ends (C := C₀) (G := fun PR l ↦ ∃ Lw : List HeapBlock, PR = owned Lw ∧ ∀ c ∈ Lw, c ∈ l) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl
    I.inputHole I.apart hp I.keys I.inputMapped (fun _ _ _ _ h ha ↦ by
      obtain ⟨Lw, h1, h2⟩ := startPost_owned h ha
      exact ⟨owned Lw, fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) _ hkd hkh hf (by omega), ⟨Lw, rfl, h1⟩, h2⟩) I.live hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1 hr) fun q hq r0 r1 ↦ ?_
  rcases hq with ⟨hpc, _, σ0, program, bl0, ⟨Lw, rfl, hLw⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ | ⟨h1, σ, t', hk⟩
  swap
  · have hK := hk.state I hxo hMx
    exact .pure fun _ hL ↦ .inr ⟨q, mem_of_last hL, .inl ⟨h1, σ, t', ⟨hk.inv, hk.live, hk.got⟩, hk.fresh, hK, hk.blocks, hK.laterCalls I hxo hk.live hk.got⟩⟩
  obtain ⟨m0, pc⟩ := q
  obtain rfl : pc = Kraken.label! cpuProveLabel := hpc
  have a2' := cpuPre_owned a2
  have a3' : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t m0.dmem) b.S σ0 program bl0 m0 := { a3 with inputs := inputsOff_owned a3.inputs }
  have hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (callMem tb M t m0.dmem) m0 := publish_start a2' a3' a7 hρ L.path
  have hld := ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk c3
  have hA : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ0 program bl0 m0 := ⟨a1, a2', a3', callerPlaces_of I.hyp.toEntryBase a6 a5⟩
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv a1 hex
  have hr0 := r0.trans r1
  -- the setups can be called only if the pool was not set up at Prove's entry
  have hN0 : PoolUninit m0.dmem → SetupsEnd Et Ep b.rt tb off := fun hu ↦ hN (Classical.byContradiction fun hn ↦ by
    obtain ⟨_, _, h, -⟩ := vocab_iff.1 a3'.shared.1
    exact (h.thr.2 hn).2 hu)
  have once := once_mode (md := md) hW hEt hEp (Block := Block) hpl hks hkm c1 c2 c3 hs hld a1 hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ hmd hN0
  -- a stop of `execute_once`, in the run from Prove's entry
  have gone : ∀ {st : MachineState}, ((AllocAbort st ∨ SetupStopOf Et Ep (b.rt.withBudget b.rt.budget) tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨
      md.Stops (SegStopOf W (publishVocab tb off σ0 m0 m0.dmem) (b.rt.withBudget b.rt.budget) S ⟨b.m0, Host.addrOf b.k⟩) st) ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) →
      Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st → FrontStop md Et Ep Lc b tb off cd st := fun h hr ↦ by
    rcases h.resolve_right fun hn ↦ hn hr with h | h | h
    · exact .alloc h
    · exact .setup h
    · exact .segment (h.map fun _ h ↦ h.1)
  have hu : (serialExec (Block := Block) program y es).unconstrainedReads = [] := Array.toList_eq_nil_iff.2 (hser.noted_nil hv a1 hex)
  by_cases hEr : LateResult (Block := Block) (lateCallees (serialExec program y es) ⟨y.2.2.toList⟩) x program (serialExec program y es) ⟨y.2.2.toList⟩
  · -- the run's stack is too large: Prove returns with status 18
    obtain ⟨σ', m1', m', L', d, Z, hM, hup, hnew, -, hfr⟩ := a10.of_owned
    have hcpu := publish_late_error_causes hLc K L E B hcp hcw hA hs once hlib.1 (by omega) fun P hP C hC ↦ runsProg_of_serial hv a1 hser hex Rp hparts hP (hC _ _ _)
    have hret := late_from_call I hxo L.path hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
      (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hf (by omega)) hlib'.1 hρ Z hM hup hnew hfr hA hs hld a9 (hcpu.mono fun _ h ↦ or_left_comm.1 h)
    refine .next hret fun f hf k0 k1 ↦ .pure fun _ hL ↦ ?_
    rcases hf with ⟨k1, k2, ⟨k4, k5⟩, σe, M', t', k3⟩ | h | ⟨_, h1, h⟩ | h
    · exact .inr ⟨f, mem_of_last hL, .inr (.inl ⟨program, m1, y, es, a1, hser, (lateResult_iff hu).1 k1, k2, (k4.resolve_left fun h ↦ h.1 hu).2.2, k5, σe, M', t', k3, k3.kept.laterCalls I hxo k3.rt.2.1 k3.rt.2.2⟩)⟩
    · exact absurd hEr h.2
    · exact .inr ⟨f, mem_of_last hL, .inr (.inr (.layout (hr0.trans h1) h))⟩
    · exact .inr ⟨f, mem_of_last hL, .inr (.inr (gone h (hr0.trans k1)))⟩
  obtain ⟨n, unit, R0, buf, cap, hI⟩ : ∃ n unit R buf cap, CallImage proveImageAll σ0 tb off n unit R buf cap m0 := ⟨_, _, _, _, _, hA.shared.image⟩
  -- from `prove_execution`'s entry
  have enter : ∀ {C : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun st ↦ ∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), (serialExec (Block := Block) program y es).mem.pages ≤ P ∧
        (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧ AtExecutionWith (OwnBlocks σ0 (callMem tb M t m0.dmem)) C (runRepr Block) b.rt tb
          (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (callMem tb M t m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho st ∧ TablesBuilt st.data.dmem) a →
      CanIn μ ⟨b.m0, Host.addrOf b.k⟩ C a (FrontOn md Et Ep Lc Block C₀ b tb off cd M t x Rp) := fun h ↦ by
    refine .next h fun e ⟨C, P, hP, hC, e1, e2⟩ u1 u2 ↦ ?_
    obtain ⟨mx, pc⟩ := e
    obtain rfl : pc = Host.addrOf cd := e1.1.trans K.entry
    obtain ⟨σ1, e', _, ebl, kbl, cold, T, pool, wp, sc, hran, hrun⟩ := execution_to118 hLc K L E B hv (runsProg_of_serial hv a1 hser hex Rp hparts hP (hC _ _ _)) hA e1 e2
    obtain ⟨_, _, _, _, _, _, _, hran', he, -⟩ := id e1
    obtain ⟨he', rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran')
    obtain rfl := Except.ok.inj he'
    obtain ⟨he', rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
    obtain rfl := Except.ok.inj he'
    have late : ∀ s, ¬ FrontErr (warmHold σ1 tb T pool wp sc mx.dmem) C b.rt (execStack b) cd σ1 x program (withPages (serialExec program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho mx s :=
      fun s hs ↦ hEr (frontErr_result hs (by have hp := he.1; rwa [execStack_eq hS] at hp))
    refine .next hrun fun s hs' u3 u4 ↦ ?_
    obtain ⟨d, rfl, -, h⟩ := hs'.resolve_left (late s)
    refine .next h fun s' hs' _ _ ↦ .pure fun _ hL ↦ ?_
    rcases hs'.resolve_left (late s') with h | ⟨m2, σ2, a, rfl, -, hEn, hrest, hpow, -, M', t', hr, hb, hc⟩
    · exact .inr ⟨s', mem_of_last hL, .inr (.inr (.layout (u3.trans u4) h))⟩
    · refine .inl ⟨⟨mx, Host.addrOf cd⟩, ⟨m2, Host.addrOf (cd + 118)⟩, σ2, M', bl0 ++ gPowBlocks m2.dmem, a, (List.Sublist.trans ?_ hL), ?_⟩
      · simp only [List.append_assoc]
        exact .trans (.cons_cons _ (.cons _ (.refl _))) ((List.sublist_append_right [_] _).trans (List.sublist_append_right _ _))
      · exact ⟨rfl, rfl, hEn, hrest, hpow, _, R0, _, σ0, m0, n, unit, cap, buf, t', hld, hI, a9, hr, hb, hc⟩
  -- the return of the first call, and after it `prove_execution`'s entry
  refine .next (publish_through_second (N := fun e P ↦ e.mem.pages ≤ P) hcp hcw hs a3' a4.2 (e := serialExec (Block := Block) program y es) (ks := ⟨y.2.2.toList⟩) (So := S + segRunFrame + frameSize) hlib.1 (by omega) (by omega)) fun st' ⟨w, hw, hc, p0, hgo⟩ k0 k1 ↦ ?_
  obtain ⟨m, pc⟩ := st'
  obtain rfl : pc = Kraken.label! executeOnceLabel := hc.pc
  refine .next (once σ0 (callMem tb M t m0.dmem) program bl0 true m p0) fun r he k2 k3 ↦ ?_
  rcases he with he | he
  swap
  · exact .pure fun _ hL ↦ .inr ⟨r, mem_of_last hL, .inr (.inr (gone he (k2.trans k3)))⟩
  obtain ⟨σ1, H1, hleft⟩ := id he.2.2
  by_cases hnone : fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1
  swap
  · exact enter ((hgo r he.1 he.2.1 σ1 H1 hleft).mono fun st h ↦ h.elim (fun h ↦ h.2) fun h ↦ absurd h.1 hnone)
  -- the second call
  refine .next (hgo r he.1 he.2.1 σ1 H1 hleft) fun c2 hc2 _ _ ↦ ?_
  obtain ⟨-, g1, g2, g3⟩ := hc2.resolve_left fun h ↦ h.1 hnone
  obtain ⟨m2, pc⟩ := c2
  obtain rfl : pc = Kraken.label! executeOnceLabel := g1
  refine .next (once σ1 H1 program bl0 false m2 g2) fun r2 he k2 k3 ↦ ?_
  rcases he with he | he
  · exact enter (g3 r2 he.1 he.2.1 he.2.2)
  · exact .pure fun _ hL ↦ .inr ⟨r2, mem_of_last hL, .inr (.inr (gone he (k2.trans k3)))⟩

/-- **One execution `r` of Prove, where each request for random bytes returns, comes to the build's start, or to a return of Prove, a stop before the build's start, or an end of `start`'s random bytes.** -/
theorem front_on_trace {md : SegMode} (hmd : md.Ok x.adv)
    -- The placed code.
    (hl : ListPlacedBut) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : FrontPlaced cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from the entry, which goes on as long as the machine can step.
    {r : Nat → MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The ends of the two setups.
    {Et Ep : MachineState → Prop} (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The five functions for random bytes: each call on `r` returns.
    {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64} (hL : ProverAsm.Runtime.Hrk.HrkCallsWith b.rt (ProverX64V3Clmul.Shim.StartK.CallBack r) (fun _ _ _ _ ↦ True) b.rt.budget e V) (hmask : ProverAsm.Runtime.Hrk.PathMaskAt b.m0.dmem) :
    (∃ i0 i1 σ M' hold a, i0 ≤ i1 ∧ BuildStart b (sharedMem tb M t) tb off cd x ex.memory Rp.steps (r i0) (r i1) σ M' hold a) ∨
      (∃ i, EarlyBack C₀ b tb off M x (r i)) ∨
      (∃ i program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb off M t x program y es (r i)) ∨
      (∃ i, FrontStop md Et Ep AllocCause b tb off cd (r i)) ∨ ∃ i, ProverX64V3Clmul.Shim.StartK.StartRefusedAt b V e r i ∨ ProverX64V3Clmul.Shim.StartK.StartEndlessAt b e r i := by
  obtain rfl := I.cellEq
  refine (?_ : ∃ i : Nat, _).elim fun _ h ↦ h
  -- from each place of `r` at `start`'s return
  let X : Prop := (∃ i0 i1 σ M' hold a, i0 ≤ i1 ∧ BuildStart b (sharedMem tb M t) tb off cd x ex.memory Rp.steps (r i0) (r i1) σ M' hold a) ∨
      (∃ i, EarlyBack C₀ b tb off M x (r i)) ∨
      (∃ i program m1 y es, ProverX64V3Clmul.Shim.StartProgram x program ∧ SerialRun x program m1 y es ∧ LateBack Block b tb off M t x program y es (r i)) ∨
      (∃ i, FrontStop md Et Ep AllocCause b tb off cd (r i)) ∨ ∃ i, ProverX64V3Clmul.Shim.StartK.StartRefusedAt b V e r i ∨ ProverX64V3Clmul.Shim.StartK.StartEndlessAt b e r i
  have key : ∀ i, StartReturned shimRepr b tb x (r i) → X := fun i hst ↦ by
    have hc := front_of_started (μ := .each) (C₀ := C₀) (Block := Block) (W := fun st ↦ AtStop st ∨ Et st ∨ Ep st) (Et := Et) (Ep := Ep) (S := S) (k := k) (ks := ks) hasAlloc_alloc hmd (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) hN hl hm hp hcd hpl hks L E hlk hxo B hge
      h1 h2 h3 I hMx hv hρ hex Rp hparts hst
    rw [← h0] at hc
    obtain ⟨n, h⟩ := ProverX64V3Clmul.DispKit.CanEach.met hc hr hbase
    obtain ⟨T, h, hpl⟩ := h.places
    rcases h with ⟨q, s, σ, M', hold, a, hqs, h⟩ | ⟨q, hq, h⟩
    · obtain ⟨i0, -, rfl, i1, hle, rfl, -⟩ := hpl _ hqs
      exact .inl ⟨i0, i1, σ, M', hold, a, hle, h⟩
    · obtain ⟨i, -, rfl, -⟩ := hpl [_] (List.singleton_sublist.2 hq)
      exact .inr (h.imp (⟨i, ·⟩) (·.imp (⟨i, ·⟩) fun h ↦ .inl ⟨i, h⟩))
  have hstart : StartOnTrace r (fun k ↦ ProverX64V3Clmul.Shim.StartK.StartRefusedAt b V e r k ∨ ProverX64V3Clmul.Shim.StartK.StartEndlessAt b e r k) shimRepr b tb x R :=
    fun _ hR hA m hat hpre K ↦ .done _ (ProverX64V3Clmul.Shim.StartK.start_of_leaf hl B hT0 I.image hmask hr hbase (fun k _ h ↦ hA k h) hat (fun a _ hs ↦ ProverX64V3Clmul.Shim.StartK.leafLater_back (ProverX64V3Clmul.Shim.StartK.randomPlaced_of_list hl) hL hr hbase
      (fun i k mh h1 h2 h3 ↦ hR k (.inl ⟨a, i, m, mh, h1, h2, hs, hat, h3⟩)) fun i mh h1 h2 ↦ hR i (.inr ⟨a, m, mh, h1, hs, hat, h2⟩)) hpre K)
  exact entry_on_start (G := fun _ ↦ X) hp L I hr hbase h0 hstart (fun k h ↦ .inr (.inr (.inr (.inr ⟨k, h⟩)))) (fun k h ↦ .inr (.inr (.inr (.inl ⟨k, .alloc h⟩))))
    fun s hst _ ↦ .done _ fun i _ hi ↦ ⟨i, Nat.le_refl _, key i (hi ▸ hst)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.front_of_started
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.front_on_trace
