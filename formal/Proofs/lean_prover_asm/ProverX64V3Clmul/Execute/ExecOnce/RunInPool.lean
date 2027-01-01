module

public import ProverX64V3Clmul.Execute.ExecOnce.RunIn
public import ProverX64V3Clmul.Execute.ExecOnce.PublishPoolMid
public import ProverX64V3Clmul.Runtime.PoolSetTied
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Contract.Prove.RunLibs
import ProverX64V3Clmul.Execute.ExecOnce.TopoBase
import ProverX64V3Clmul.Execute.ExecOnce.OnceWayPool
import ProverX64V3Clmul.Execute.ExecOnce.WalkPoolTail
import ProverX64V3Clmul.Execute.ExecOnce.CallerRepr
import ProverAsm.Heavy

/-!
# All calls of `execute_once`, with the pool named (x86-64)

**`runCalls_pool`**: `runCalls_in` with `PoolOf W` on the whole way from `cpu::prove`'s call: `Plan::new`'s setup, the launch's, and no other step can change `POOL`. So at 23 and at `prove_execution`'s entry the pool, if there is one, is in `W`: `MidPoolOf W` stands in the place of `MidOf`, and the chain
`RunCallsIn` is the same. For one execution `W` is `PoolSet` (`PoolEnds.on_tied`).

**Not said**: which of the setups made the pool, and at which of the named states of the chain.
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
open ProverX64V3Clmul.DispKit (LegRead namedLeg firstLeg leg_first Runs CanIn ChainKind SetupStopOf SetupsFrom PoolEndsOf)
open ProverX64V3Clmul.Execute.SegRun.Top (HeadsFullOf SegWayFullIn SegWayFullIn.bind segRun_full_pool_in)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop allocAbort_ok)
open ProverX64V3Clmul.Execute.WalkMem (rowsHeld)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.ExecuteWith (OnceLeft)
open scoped List

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc cd kp k ks ke : Nat} {Block : Type} {Et Ep : MachineState → Prop}

/-- **`runCalls_in` with the pool named** (`MidPoolOf W`): at 23, and at `prove_execution`'s entry after it, the pool, if there is one, is in `W`. `hNW`: each setup of `POOL` on the way gives an address in `W`, or ends in a stop of the way or at a state that no run from `b`'s entry comes to; `hm0`: so is the pool at `cpu::prove`'s call.

**From `cpu::prove`'s call at `m0`, all calls of `execute_once` for a program whose serial run halts**, for some path or for each trace (`μ`). `a0`: where the chain starts, on a run from `b`'s entry; the stops are those of
the runs from this entry. -/
theorem runCalls_pool {W : BitVec 64 → Prop} {tp : Bool} {μ : ChainKind} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {bl0 : List HeapBlock} {σ0 : RtState} {m0 : MachineData}
    {Hm : DataMem → BitVec 64 → Prop} {C : List MachineState} {a0 : MachineState} (hr0 : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ a0)
    -- How much is said of a stop in `segments::run`.
    (hmd : md.Ok x.adv)
    -- The ends of the two setups, as far as this run can call them. For `tp = true`, `TOPOLOGY` is set at `cpu::prove`'s call, and `Et` can be empty.
    (hN : SetupsFrom tp m0.dmem Et Ep b.rt tb off) (hT : tp = true → TopologySet m0.dmem)
    -- The address of each new pool, and that of the pool at the call.
    (hNW : PoolUninit m0.dmem → PoolEndsOf W (fun st ↦ WayStopOf md Et Ep b tb off st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) b.rt tb off) (hm0 : PoolOf W m0.dmem)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at `cpu::prove`'s call, and the run.
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ0 program bl0 m0) (hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0)
    (hld : ExecLoaded (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 (Hm m0.dmem) p) σ0 m0 tb off) (hb : TablesBuilt m0.dmem) (hv : ProverAsm.Statement.ValidInput x) (hser : SerialRun x program m1 y es) :
    CanIn μ a0 C ⟨m0, Kraken.label! cpuProveLabel⟩ (fun L ↦ RunCallsIn namedLeg (WayStopOf md Et Ep b tb off) (MidPoolOf W PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ0 b.m0 m0 (Hm m0.dmem) x program bl0 x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ks ke (Hm m0.dmem) x program y es bl0 σ0 m0 L (C ++ [⟨m0, Kraken.label! cpuProveLabel⟩])) := by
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
  have hsetW : PoolUninit m0.dmem → PoolEndsOf W G (b.rt.withBudget b.rt.budget) tb off := hNW
  -- the first call
  obtain ⟨PR, L0, hPR, hpp, hpi, hLs, conv⟩ := caller_repr hs.pre hs.inputs
  refine .next (publish_through_mid_pool (N := PagesOf) (fun h ↦ h.1) hcp hcw hs A.shared hb hT hPR hpp hpi (e := serialExec (Block := Block) program y es) (ks := ⟨y.2.2.toList⟩) (So := S + segRunFrame + frameSize) hlib.1 (by omega) (by omega) hm0)
    fun s ⟨_, hw, hc, p1, hpm, hgo⟩ r0 r1 ↦ ?_
  obtain ⟨m, pc⟩ := s
  obtain rfl : pc = Kraken.label! executeOnceLabel := hc.pc
  have hemp : onceBuf m = [] := hc.empty (V := publishVocab tb off σ0 m0 m0.dmem) (Sc := b.S - 1024) hw hs.rate hpp ⟨tabled_start hs.shared.1, hs.shared.2⟩ hpi A.shared.hole (fun q hq ↦ A.shared.live q (.inl hq)) (by omega) (by omega)
  obtain ⟨p1, hown⟩ := conv p1
  replace hown := hown fun b hb ↦ (hLs b hb).1
  clear hc hw
  refine CanIn.mono ?_ fun _ _ (h : ∃ q, C ++ [⟨m0, Kraken.label! cpuProveLabel⟩] ++ [⟨m, Kraken.label! executeOnceLabel⟩] ++ [q] <+ _ ∧ _) ↦ ⟨m, (List.sublist_append_left _ _).trans h.choose_spec.1, ⟨p1.base, hown⟩, h⟩
  -- from a state after which each run comes to the first call's return
  have back : ∀ {D : List MachineState} {a : MachineState}, Eventually (step1 Host.exe) (fun r ↦ (r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧
      ExecuteOncePost ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) b.rt (S + segRunFrame + frameSize) σ0 (Hm m0.dmem) program true m r.data ∧ PoolOf W r.data.dmem) ∨ G r) a →
      CanIn μ a0 D a (fun L ↦ RunReturnedIn namedLeg (WayStopOf md Et Ep b tb off) (MidPoolOf W PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ0 b.m0 m0 (Hm m0.dmem) x program bl0 x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ke (Hm m0.dmem) x program y es bl0 σ0 m0 m L (D ++ [a])) := fun {D a} h ↦ by
    refine .next h fun r he k0 k1 ↦ ?_
    rcases he with he | he
    swap
    · exact .pure fun _ hL ↦ ⟨r, hL, .inl (gone he ((hr0.trans k0).trans k1))⟩
    by_cases hnone : fieldOf r.data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1
    swap
    · refine CanIn.mono ?_ fun _ _ (h : ∃ p, D ++ [a] ++ [r] ++ [p] <+ _ ∧ _) ↦ ⟨r, (List.sublist_append_left _ _).trans h.choose_spec.1, .inr ⟨⟨he.1, he.2.1, he.2.2.1.base⟩, .inl ⟨hnone, h⟩⟩⟩
      obtain ⟨σ1, H1, hleft⟩ := id he.2.2.1
      exact .next (hgo r he.1 he.2.1 σ1 H1 hleft he.2.2.2) fun p hp _ _ ↦ .pure fun _ hL ↦ ⟨p, hL, (hp.resolve_right fun h ↦ hnone h.1).2⟩
    -- no result: the second call
    obtain ⟨σ1, H1, hleft⟩ := id he.2.2.1
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨r, hL, .inr ⟨⟨he.1, he.2.1, he.2.2.1.base⟩, .inr ⟨hnone, h⟩⟩⟩
    refine .next (hgo r he.1 he.2.1 σ1 H1 hleft he.2.2.2) fun s hs2 _ _ ↦ ?_
    obtain ⟨-, g1, g2, hp2, g3⟩ := hs2.resolve_left fun h ↦ h.1 hnone
    obtain ⟨m2, pc⟩ := s
    obtain rfl : pc = Kraken.label! executeOnceLabel := g1
    obtain ⟨g2, hown2⟩ := conv g2
    replace hown2 := hown2 (live_after hleft.1 p1 hemp hLs)
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨m2, σ1, H1, hL, ProverX64V3Clmul.Shim.ExecuteWith.OnceLeft.base (b := tp) hleft, ⟨g2.base, hown2⟩, h⟩
    refine .next (second_through_pool (tp := tp) (Block := Block) (Stp := G) (Cs := AllocAbort) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) hpl c1 c2 hs hld A.made hv hser B.contracts B.df henv h1 h2 h3 hab (fun _ h ↦ h)
      allocAbort_ok hset hsetW g2 hp2) fun w hw k0 k1 ↦ ?_
    rcases hw with hw | ⟨-, w1, w2, -, wn, KW, σw, bl', tw, w3, w4, w5⟩
    · exact .pure fun _ hL ↦ ⟨w, hL, .inl (gone hw ((hr0.trans k0).trans k1))⟩
    replace w1 : w.pc = Host.addrOf ke := w1.trans (hke.label (j := 0) ExecuteMem.entry_at)
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨w, hL, .inr ⟨⟨w1, w2, wn hb⟩, KW, σw, bl', tw, w3, w4, h⟩⟩
    refine .next w4.returns fun e he _ _ ↦ ?_
    rcases he with he | he
    · exact .pure fun _ hL ↦ ⟨e, hL, .inl (.inl (md.ofAbort (fun _ h ↦ .inl h.1) he))⟩
    refine CanIn.mono ?_ fun _ hL h ↦ ⟨e, hL, .inr ⟨he, h⟩⟩
    exact .next (w5 e he.1 he.2.1 he.2.2) fun r2 hr2 _ _ ↦ .next (g3 r2 hr2.1 hr2.2.1 hr2.2.2.1 hr2.2.2.2) fun p hp _ _ ↦ .pure fun _ hL ↦ ⟨r2, (List.sublist_append_left _ _).trans hL, ⟨hr2.1, hr2.2.1, hr2.2.2.1.base⟩, p, hL, hp⟩
  -- the call of `segments::run`, and all passes
  refine .next (once_named_pool (W := W) (tp := tp) (Block := Block) (Stp := G) (Cs := AllocAbort) (Way := SegWayFullIn μ a0 G (WayStopOf md Et Ep b tb off) off) (S := S) (Sc := Sc) (rt := b.rt) (Sl := b.rt.budget) (fun h ↦ SegWayFullIn.bind h)
    hpl hkm c1 c2 c3 hks hs hld A.made hv hser B.contracts B.df henv h1 h2 h3 hab (fun _ h ↦ h) allocAbort_ok hset hsetW
    (fun e a1 a2 a3 a4 hpu L F hE hT' hk _ hpe ⟨f1, f2, f3⟩ ↦ segRun_full_pool_in (Wp := W) (J := md.Stops JoinStop) (fun _ h hr ↦ gone h (hr0.trans hr)) md.stopsOk
      (fun _ k0 k1 k2 k3 F' ↦ SegRun.Top.SegMode.passStops (md := md) hmd hv A.made hser (k1 ▸ f1) (k2.trans f2) (k3.trans f3) c2.merge (by rw [k0, a2]; exact .of_contracts B.contracts.withBudget) F' fun _ h ↦ .inl (.inl h)) (fun _ h ↦ .inl (.inl h))
      (by rw [a2, a4]; exact fun hu ↦ hsetW (hpu hu)) hpe L F (a1 ▸ hks) (by rw [a2, a4]; exact B.contracts.withBudget.1)
      (show b.rt.budget ≤ e.S by rw [a3]; have e1 : WalkMem.walkFrame = 2688 := rfl; have e2 : SegRun.workerFrame = 2096 := rfl; omega) hE hT' hk) p1 hpm) fun q hq k0 k1 ↦ ?_
  rcases hq with hq | ⟨c, ⟨-, hcall⟩, -, hqe, hthr⟩
  · exact .pure fun _ hL ↦ ⟨q, hL, .inl (gone hq ((hr0.trans k0).trans k1))⟩
  refine CanIn.mono ?_ fun _ hL h ↦ ⟨q, hL, .inr ⟨c, hcall hb, hqe, h⟩⟩
  exact hthr (fun L D ↦ RunReturnedIn namedLeg (WayStopOf md Et Ep b tb off) (MidPoolOf W PagesOf kp b.rt tb off b.S (b.S - 1024) b.σ₀ σ0 b.m0 m0 (Hm m0.dmem) x program bl0 x.rho (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) Block b tb off S k ke (Hm m0.dmem) x program y es bl0 σ0 m0 m L D) _ fun _ _ h ↦ back h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.runCalls_pool
