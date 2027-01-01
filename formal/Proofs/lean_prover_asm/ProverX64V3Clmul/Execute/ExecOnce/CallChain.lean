module

public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwn
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePasses
public import ProverX64V3Clmul.Execute.ExecOnce.ProveOnPath
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.OncePasses
import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
import ProverX64V3Clmul.Execute.ExecOnce.RestartOwned
import ProverX64V3Clmul.Execute.ExecOnce.SecondThrough
import ProverX64V3Clmul.Execute.ExecOnce.SeedStops
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# From `cpu::prove`'s call on, for any caller (x86-64)

`passes_of_started_in` follows the C entry `leanvm_prover_prove`: its start is `start`'s return. A Rust caller calls `cpu::prove` itself. This file has the same chain from the state at that call:

- `seed_onPath_call_in`: from the first call of `execute_once` the call of `segments::run` at the seed, or a stop;
- **`calls_of_call_in`**: from `cpu::prove`'s call the chain `CallsOnOf`: the first call of `execute_once`, the call of `segments::run`, all passes of its loop, the second call if the first has no result, `prove_execution`'s entry and the steps to 2658.

**The witness's own blocks.** `owned Lw` names the heap blocks that the witness's vectors own, and `hLw` says that they are live. `start` gives that for the C entry; another caller has to give it.

**Not said**: anything after 2658.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts fieldOf)
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Statement.TranscriptTier (Region)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (LegRead namedLeg firstLeg leg_first Runs OnPath Steps Can CanIn ChainKind SetupStops SetupStopIn SetupsEnd SetupStopOf setupStops_ends)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet AtLaunch JoinOn dispatch_onPath_in HeadsOnOf)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)
open scoped List

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc cd k ks ke : Nat} {Hm : DataMem → BitVec 64 → Prop} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`seed_onPath_ends_in` for any caller of `cpu::prove`**: no premise speaks of the C entry (`LegalCall`), and the shared memory `Hm` is any. -/
theorem seed_onPath_call_in [CallShape] {μ : ChainKind} {Et Ep : MachineState → Prop} (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off) (hl : ListPlaced) (hm : MorePlaced) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ProverAsm.Statement.ValidInput x) {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 : RtState}
    {m0 m : MachineData} {seg : Bool} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es)
    (A : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl seg m) {C : List MachineState} :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ C ⟨m, Kraken.label! executeOnceLabel⟩ (fun L ↦ SeedOnOf Et Ep b tb off S k ks ke x program σ0 seg m L (C ++ [⟨m, Kraken.label! executeOnceLabel⟩])) := by
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, -, ⟨_, hvar⟩, ⟨_, hget⟩⟩ := execFns_of_listPlaced hl hm
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  have hlock : (envLockLabel, 12) ∈ proveImageAll.statics := by decide +kernel
  have hnw : NoWrap (addrOf envLockLabel) 12 := (A.shared.image.imageLink L.path).link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hlock, rfl⟩))
  have henv : EnvLookupSite b.rt (S + segRunFrame) off := .of_getenv hvar hget hge hlib0.1 (by omega) hnw
  have hk : Kraken.label! executeOnceLabel = Host.addrOf k := hpl.label (j := 0) rfl
  have hs : PublishStart (b.rt.withBudget b.rt.budget) tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0 := A.start
  let G (st : MachineState) : Prop := AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st
  obtain ⟨Gw, hGw, wb, hw, seed⟩ := seed_heap (rt := b.rt) (Sl := b.rt.budget) (S := S) (Cs := AllocAbort)
    (Stp := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hpl hks hke c1 hs A.loaded A.built A.made hv
    hser.frame B.contracts B.df henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok
    ⟨fun _ h ↦ .inl (.inl h), fun hu ↦ setupStops_ends (hN (Classical.byContradiction fun hn ↦ A.warm hn hu)) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨Classical.byContradiction fun hn ↦ A.warm hn hu, h⟩⟩ A.pre
  rw [← hk] at seed
  refine .next seed fun q hq r0 r1 ↦ ?_
  rcases hq with hq | ⟨T, r, t', hq⟩
  · exact .pure fun _ hL ↦ ⟨q, hL, .inl (hq.resolve_right fun hn ↦ hn (r0.trans r1))⟩
  cases seg with
  | false => exact (walk_onPath_in hl hke hks B h1 h3 hser A hq).mono fun _ hL h ↦ ⟨q, hL, .inr (.inl ⟨rfl, ⟨wb, T, r, t', hw, hq⟩, h⟩)⟩
  | true =>
    have walk := walk_onPath_in (μ := μ) (b0 := ⟨b.m0, Host.addrOf b.k⟩) (C := C ++ [⟨m, Kraken.label! executeOnceLabel⟩]) hl hke hks B h1 h3 hser A hq
    obtain ⟨c, hc, rfl, hcold, hcut⟩ := call_cuts (rt := b.rt) (Sl := b.rt.budget)
      (Stop := fun st ↦ (JoinStop st ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hks c2 c3 A.loaded A.made hv hser
      B.contracts B.df h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun hu ↦ setupStops_ends (hN (Classical.byContradiction fun hn ↦ A.warm hn hu)) (fun _ h _ ↦ .inl (.inl h.1)) fun _ h ↦ .inr h) hGw r1 hq
    replace hc : RunCall b.rt tb off S ks x program m c := hc
    refine (CanIn.and (P := fun L ↦ PassOnOf Ep b tb off c L (C ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [⟨c.m0, Host.addrOf c.k⟩])) ?_ walk).mono fun _ hL h ↦
      ⟨_, hL, .inr (.inr ⟨rfl, c, hc, rfl, h⟩)⟩
    refine .next hcut fun u hu _ _ ↦ ?_
    rcases hu with hu | hu | ⟨s, t1, yp, p, n, hb, hu, -⟩
    · exact .pure fun _ hL ↦ ⟨u, hL, .inl hu⟩
    · exact .pure fun _ hL ↦ ⟨u, hL, .inr (.inl hu)⟩
    obtain ⟨Sc', L1, F⟩ := hc.libs
    exact (dispatch_onPath_in (Setup := fun st ↦ PoolStopOf Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) L1 F hb (fun hw Si hS h ↦ by
        rw [hc.rt] at hS
        rw [hc.rt, hc.tls] at h ⊢
        exact poolInit_tied (hN (Classical.byContradiction fun hn ↦ A.warm hn (hcold hw))) B.df hS h) (fun _ ↦ claimStop_of) (fun _ hr h ↦ h.resolve_right fun hn ↦ hn hr) hu).mono fun _ hL h ↦
      ⟨u, hL, .inr (.inr ⟨s, t1, yp, p, n, Sc', hb, hc.rt ▸ F.claimRoom, hu, h⟩)⟩

/-- **The chain from `cpu::prove`'s call**, on each path or execution that has the states `D` and then the call at `m0`. -/
theorem calls_of_call_in [CallShape] {μ : ChainKind} {ws : Bool} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc)
    (hPg : ∀ e P, PagesOf e P → N e P)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups.
    (hW : ∀ st, AtStop st → W st) (hEt : ∀ st, Et st → W st) (hEp : ∀ st, Ep st → W st) (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The input, and the statement's executor halts, with the facts on its replay.
    (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The state at the call.
    {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {m0 : MachineData} (hA : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ0 program bl0 m0)
    (hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0) (hld : ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off) (hb : TablesBuilt m0.dmem)
    -- The witness's own blocks `Lw` are live.
    {Lw : List HeapBlock} (hpre : ProverX64V3Clmul.Shim.CpuProvePreGot (owned Lw) b.rt b.S σ0 x program bl0 x.rho m0) (hin : InputsOff (owned Lw) (Hm m0.dmem) (fun _ ↦ False) b.S σ0 program bl0 m0) (hLw : ∀ c ∈ Lw, c ∈ σ0.live)
    -- The program's serial run.
    {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} (hser : SerialRun x program m1 y es) {D : List MachineState} :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ D ⟨m0, Kraken.label! cpuProveLabel⟩
      (fun L ↦ CallsOnOf namedLeg ws md W Et Ep Lc Block N b tb off cd S k ks ke Hm x Rp program y es bl0 σ0 m0 L (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩])) := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2', c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  -- the setups can be called only if the pool was not set up at the entry of the context
  have hN0 : PoolUninit m0.dmem → SetupsEnd Et Ep b.rt tb off := fun hu ↦ hN (Classical.byContradiction fun hn ↦ by
    obtain ⟨_, _, h, -⟩ := vocab_iff.1 hA.shared.shared.1
    exact (h.thr.2 hn).2 hu)
  have once := once_mode (md := md) hW hEt hEp (Block := Block) hpl hks hkm c1 c2' c3 hs hld hA.made hv hser B.contracts B.df (envLookup_once hvar hget hge hs B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ hmd hN0
  -- the stops of `execute_once`'s way, in the run from Prove's entry
  let G (st : MachineState) : Prop := WayStopOf md Et Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st
  have gone : ∀ {st : MachineState}, G st → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st → WayStopOf md Et Ep b tb off st := fun h hr ↦ h.resolve_right fun hn ↦ hn hr
  -- the return of the first call, and after it `prove_execution`'s entry
  have hso := publish_through_second (N := PagesOf) hcp hcw hs hA.shared hb (e := serialExec (Block := Block) program y es) (ks := ⟨y.2.2.toList⟩) (So := S + segRunFrame + frameSize) hlib.1 (by omega) (by omega)
  refine .next hso fun st' ⟨w, hw, hc, _, hgo⟩ hr0 r2 ↦ ?_
  obtain ⟨m, pc⟩ := st'
  obtain rfl : pc = Kraken.label! executeOnceLabel := hc.pc
  obtain ⟨p1, p2⟩ := (hc.own hw hρ hpre ⟨tabled_start hs.shared.1, hs.shared.2⟩ hin hA.shared.hole (fun q hq ↦ hA.shared.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr)
    (V := publishVocab tb off σ0 m0 m0.dmem) (Z := callMine b.S m0) (Sc := b.S - 1024) (So := S + segRunFrame + frameSize) (by omega) (by omega)).own hLw
  have A : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl0 true m := ⟨hA.made, hA.shared, hr0, hs, hld, hb, p1, p2, r2⟩
  refine ((seed_onPath_call_in hN hl hm hpl hks hke L B hge h1 h2 h3 hv hser A).and ((CanIn.next (once σ0 (Hm m0.dmem) program bl0 true m
    { p1 with prog := ProverAsm.Model.End.programAt_only.2 ⟨p1.prog, rfl⟩, inputs := p1.inputs })
    (P := fun L ↦ ReturnOnOf md W Et Ep Block b tb off S Hm program y es σ0 m0 true m L
      (D ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩])) fun e he k0 k1 ↦ .pure fun _ hL ↦ ⟨e, hL, ?_⟩).and ?_)).mono
      fun _ hL ⟨j1, j2, j3⟩ ↦ ⟨m, bl0, hL, A, j1, j2, j3⟩
  · rcases he with he | he
    · exact .inr he
    · exact .inl (he.resolve_right fun hn ↦ hn (k0.trans k1))
  -- from `prove_execution`'s entry
  have enter : ∀ {C : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun st ↦ ∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), PagesOf (serialExec (Block := Block) program y es) P ∧
        (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧ AtExecutionWith (OwnBlocks σ0 (Hm m0.dmem)) C (runRepr Block) b.rt tb
          (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) σ0 m0 b.S (b.S - 1024) x program bl0 x.rho st ∧ TablesBuilt st.data.dmem) a →
      CanIn μ ⟨b.m0, Host.addrOf b.k⟩ C a (fun L ↦ EntryOnOf namedLeg Ep Lc Block N b tb off cd Hm x Rp program y es bl0 σ0 m0 L (C ++ [a])) := fun h ↦ by
    refine .next h fun e ⟨C, P, hP, hC, e1, e2⟩ _ _ ↦ ?_
    obtain ⟨mx, pc⟩ := e
    obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
    obtain ⟨σ1, _, _, ebl, kbl, cold, T, pool, wp, sc, hran, hrun⟩ := execution_inCuts_causes_in hLc (fun hu ↦ (hN hu).hole B.df (Nat.le_add_right _ 8) (pool_at_build B)) (b0 := ⟨b.m0, Host.addrOf b.k⟩)
      K L E B hv (runsProg_of_serial hv hA.made hser hex Rp hparts hP.1 (hC _ _ _)) hA e1 e2
    obtain ⟨he, rfl⟩ := Prod.mk.inj ((hC _ _ _).symm.trans hran)
    obtain rfl := Except.ok.inj he
    exact hrun.mono fun _ hL h ↦ ⟨_, hL, mx, P, C, rfl, hPg _ _ hP, hC, e1, e2, σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩
  -- the stops of a call of `execute_once`
  have hset : PoolUninit m0.dmem → SetupStops G (b.rt.withBudget b.rt.budget) tb off := fun hu ↦ setupStops_ends (hN0 hu) (fun _ h _ ↦ .inl (md.ofAbort (fun _ h ↦ .inl h.1) h)) fun _ h ↦ .inr h
  have key := envLookup_once hvar hget hge hs B.contracts h1 h3
  -- from a state after which each run comes to the return
  have back : ∀ {C : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true
          m st'.data) ∨ G st') a →
      CanIn μ ⟨b.m0, Host.addrOf b.k⟩ C a (fun L ↦ ReturnedOnOf namedLeg md Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L (C ++ [a])) := fun h ↦ by
    refine .next h fun r he k0 k1 ↦ ?_
    rcases he with he | he
    swap
    · exact .pure fun _ hL ↦ ⟨r, hL, .inl (gone he (k0.trans k1))⟩
    obtain ⟨σ1, H1, hleft⟩ := id he.2.2
    by_cases hnone : fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1
    swap
    · refine (enter ((hgo r he.1 he.2.1 σ1 H1 hleft).mono fun st h ↦ ?_)).mono fun _ hL h ↦ ⟨r, hL, .inr ⟨⟨he.1, he.2.1, he.2.2.pagesTo hPg⟩, .inl ⟨hnone, h⟩⟩⟩
      exact h.elim (fun h ↦ h.2) fun h ↦ absurd h.1 hnone
    -- the second call
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨r, hL, .inr ⟨⟨he.1, he.2.1, he.2.2.pagesTo hPg⟩, .inr ⟨hnone, h⟩⟩⟩
    refine .next (hgo r he.1 he.2.1 σ1 H1 hleft) fun c2 hc2 _ _ ↦ ?_
    obtain ⟨-, g1, g2, g3⟩ := hc2.resolve_left fun h ↦ h.1 hnone
    obtain ⟨m2, pc⟩ := c2
    obtain rfl : pc = Kraken.label! executeOnceLabel := g1
    replace g2 : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 callRepr b.rt (S + segRunFrame + frameSize) σ1 H1 x program bl0
      false m2 := { g2 with prog := (ProverAsm.Model.End.programAt_only.1 g2.prog).1, inputs := g2.inputs }
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨m2, σ1, H1, hL, ProverX64V3Clmul.Shim.ExecuteWith.OnceLeft.pagesTo hleft hPg, g2, h⟩
    refine .next (second_through (Block := Block) (Stp := G) (Cs := AllocAbort) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) hpl c1 c2' hs hld hA.made hv hser B.contracts B.df
      key h1 h2 h3 (fun _ h ↦ .inl (.inl (md.ofAbort (fun _ h ↦ .inl h.1) h))) (fun _ h ↦ h) allocAbort_ok hset g2) fun w hw k0 k1 ↦ ?_
    rcases hw with hw | ⟨-, w1, w2, KW, σw, bl', tw, w3, w4, w5⟩
    · exact .pure fun _ hL ↦ ⟨w, hL, .inl (gone hw (k0.trans k1))⟩
    replace w1 : w.pc = Host.addrOf ke := w1.trans (hke.label (j := 0) ExecuteMem.entry_at)
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨w, hL, .inr ⟨⟨w1, w2⟩, KW, σw, bl', tw, w3, w4, h⟩⟩
    refine .next w4.returns fun e he _ _ ↦ ?_
    rcases he with he | he
    · exact .pure fun _ hL ↦ ⟨e, hL, .inl he⟩
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨e, hL, .inr ⟨he, h⟩⟩
    refine .next (w5 e he.1 he.2.1 he.2.2) fun r2 hr2 _ _ ↦ ?_
    exact (enter (g3 r2 hr2.1 hr2.2.1 hr2.2.2)).mono fun _ hL h ↦ ⟨r2, hL, ⟨hr2.1, hr2.2.1, hr2.2.2.pagesTo hPg⟩, h⟩
  have way := once_passes_in (μ := μ) (ws := ws) (md := md) (Block := Block) (Stp := G) (Sp := WayStopOf md Et Ep b tb off) (b0 := ⟨b.m0, Host.addrOf b.k⟩) (Cs := AllocAbort) (ks := ks) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) hpl hkm c1 c2' c3 hks hs hld hA.made hv hser B.contracts B.df
    key h1 h2 h3 (fun _ h ↦ .inl (.inl (md.ofAbort (fun _ h ↦ .inl h.1) h))) (fun _ h ↦ h) allocAbort_ok hset (fun _ h hr ↦ gone h hr) hmd (fun _ h ↦ .inl (.inl h)) p1
  refine .next way fun q hq k0 k1 ↦ ?_
  rcases hq with hq | ⟨c, hcall, hqe, hthr⟩
  · exact .pure fun _ hL ↦ ⟨q, hL, .inl (gone hq (k0.trans k1))⟩
  replace hcall : RunCall b.rt tb off S ks x program m c := hcall
  refine CanIn.mono ?_ fun _ hL h ↦ ⟨q, hL, .inr ⟨c, hcall, hqe, h⟩⟩
  exact hthr (fun L D ↦ ReturnedOnOf namedLeg md Et Ep Lc Block N b tb off cd S k ke Hm x Rp program y es bl0 σ0 m0 m L D) _ fun _ _ h ↦ back h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.seed_onPath_call_in
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.calls_of_call_in
