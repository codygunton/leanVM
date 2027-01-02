module

public import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinNarrow
public import ProverX64V3Clmul.Execute.ExecOnce.SerialWalk
public import ProverX64V3Clmul.Execute.ExecOnce.SegJoinAtRun
public import ProverX64V3Clmul.Execute.SegRun.Top.EachPass
public import ProverX64V3Clmul.Runtime.OwnEnd
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
import ProverX64V3Clmul.Execute.ExecOnce.TightShare
import ProverX64V3Clmul.Execute.SegRun.Top.NarrowStops
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.SegRun.Top.PoolShare
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Contract.Prove.SegSerial
import ProverAsm.Heavy

/-!
# From a call of `execute_once` in one given execution: the seed, the first walk, the first dispatch (x86-64)

`r` is one execution, and at its place `n` it is at a call of `execute_once` with segments, in a call of Prove or of `cpu::prove` from the entry `b` (`OwnOnce`). The memory `Hm` that the process's calls share is any, and so is the layout of the program (`CallShape`). **`stages_of_own`** (`OnceStages`): from `n` on `r` comes

- `seed`: to the call of `segments::run`, with its arguments, its return address, the plan and the first state of the model (`SeedOf`);
- `walk`: to the first call of `walk::<Mem>`, with its precondition; from there it returns with the model's walk, or an allocation fails (`AtFirstWalk`);
- `join`: to `segments::run`'s epilogue with no dispatch before it, or to the launch of the first dispatch, with what holds there, and from there to the workers' join, where output `i` holds the model's segment `i` if the model's segments succeed (`WarmJoin`). If the pool is not set up, first through its setup, and then to the join in the same call (`ColdJoinEntry`).

- `each`: to the call `e` of `segments::run`, and from there to **each pass** of the model's run, the first or a later one: each of its calls of `walk::<Mem>` with its return, and its launch with the join (`PassOnTrace`). The call `c` that runs then is `e`, or `e` from the end of a setup of the pool on (`Later`).

In the place of each: a failed allocation, or, if the pool is not set up at Prove's entry, an end inside a call of a setup, before this call returns (`ColdOrAbort`). After the launch the claims stop only at a failed allocation, by `eventsFit`: no capacity overflow and no `resume_unwind`.

These are statements about one call; each has its own places in `r`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg eventsFit)
open ProverAsm.Statement (Input ValidInput)
open ProverX64V3Clmul.DispKit (OrOff PoolInitIn Runs SetupStopOf SetupsEnd Trace eventually_runsBy setupStops_ends)
open ProverX64V3Clmul.Execute.SegRun.Top (AtRet ColdJoin ColdJoinEntry FewKit KitStops Later Layout PassHead PassOnTrace WarmJoin joins_of_launch_at loopBy_seed runFits_start segRun_each)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop allocAbort_ok)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy ShortBy)
open ProverX64V3Clmul.Execute.WalkMem (MemWalkKit WalkMemSpecIn walkMemCode walkMem_placed)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)

@[expose] public section

/-- **An end in `E` of a setup, in a process whose pool is not set up at Prove's entry `b`.** -/
def ColdEnd [Host] (b : ProverX64V3Clmul.Shim.Ctx) (E : MachineState → Prop) (q : MachineState) : Prop := PoolUninit b.m0.dmem ∧ E q

/-- **A stop of a call of Prove from `b`**: a failed allocation; or, if the pool is not set up at Prove's entry, an end inside a call of the setup of `TOPOLOGY` (in `Et`) or of `POOL` (in `Ep`): a run from Prove's entry comes to the setup's entry, and from there to `q`, and on this way the
setup has not returned (`SetupStopOf`). So a stop after the setup's return is none. -/
def ColdOrAbort [Host] (Et Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (q : MachineState) : Prop :=
  AllocAbort q ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q

/-- **An end in `Ep` inside `POOL`'s setup in the build**, from its start at 118 in a state that a run from the entry `b` comes to: on the way from there the setup has not returned. -/
def BuildSetupStop [Host] (Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (q : MachineState) : Prop :=
  ∃ (m : MachineData) (Si : Nat), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Host.addrOf (cd + 118)⟩ ∧ ProverAsm.Contract.Prove.EntryImage.PoolStopInOf Ep (holeRt b.rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ q

/-- **What the execution `r` comes to from its place `n`**, where it is at the call of `execute_once` at `m`, of the call of `cpu::prove` at `m0` with the runtime at `σ0`, on the program `program`. A state that `r` does not have (`OrOff`) can be an end of the pool's setup for another way of the machine only. -/
structure OnceStages [WalkMem.SitesLaw] [Host] (Et Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState)
    (m0 m : MachineData) (r : Nat → MachineState) (n : Nat) : Prop where
  seed : ∃ j, n ≤ j ∧ (ColdOrAbort Et Ep b tb off (r j) ∨ ∃ P : PoolSt, P.At σ0 tb (tb + addrOf workerIdDtpoffLabel) off m.dmem ∧ SeedOf b tb off S k ks ke Hm x program σ0 m0 true m P (r j))
  walk : ∃ j, n ≤ j ∧ (ColdOrAbort Et Ep b tb off (r j) ∨ AtFirstWalk b.rt S k ks ke x program true (r j))
  join : ∃ j, n ≤ j ∧ (ColdOrAbort Et Ep b tb off (r j) ∨ ∃ c, RunCallTight b.rt tb off S ks x program m c ∧ (AtRet c (r j) ∨
    ∃ (s t yp : WalkState GPow) (p : Prediction Arg) (len Sc : Nat), LoopBy s ∧ b.rt.budget + 6128 ≤ Sc ∧
      (WarmJoin AllocAbort off Sc c s t yp p len (r j) ∨ ColdJoinEntry AllocAbort (PoolStopOf (OrOff (ColdEnd b Ep) r) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩) off c s t yp p len (r j))))
  each : ∃ i, n ≤ i ∧ (ColdOrAbort Et Ep b tb off (r i) ∨ ∃ e, RunCallTight b.rt tb off S ks x program m e ∧ r i = ⟨e.m0, Host.addrOf e.k⟩ ∧ ∀ (k : Nat) (s : WalkState GPow), PassHead e.plan e.threads e.x0 k s →
    ∃ j, i ≤ j ∧ (ColdOrAbort Et Ep b tb off (r j) ∨ ∃ c, Later e c ∧ Layout c ∧ PassOnTrace (PoolStopOf (OrOff (ColdEnd b Ep) r) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩) off r c s j))

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {off Sw S Sc k ks ke n : Nat} {Hm : DataMem → BitVec 64 → Prop}
  {ex : Execution x.prog} {Et Ep : MachineState → Prop} {r : Nat → MachineState}

/-- An end inside a setup, at a place of `r`. -/
theorem setupStop_on {i : Nat} {s0 : MachineState} (h : SetupStopOf (OrOff (ColdEnd b Et) r) (OrOff (ColdEnd b Ep) r) b.rt tb off s0 (r i)) : PoolUninit b.m0.dmem ∧ SetupStopOf Et Ep b.rt tb off s0 (r i) := by
  rcases h with ⟨S, h1, h2, σ, h, h3⟩ | ⟨S, h1, h2, σ, T, h, h3⟩
  · exact ⟨h.on.1, .inl ⟨S, h1, h2, σ, h.on.2, h3⟩⟩
  · exact ⟨h.on.1, .inr ⟨S, h1, h2, σ, T, h.on.2, h3⟩⟩

/-- A stop at a place of `r`. -/
private theorem stop_on {i : Nat} (h : AllocAbort (r i) ∨ PoolUninit b.m0.dmem ∧ SetupStopOf (OrOff (ColdEnd b Et) r) (OrOff (ColdEnd b Ep) r) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (r i)) : ColdOrAbort Et Ep b tb off (r i) :=
  h.imp_right fun ⟨_, h⟩ ↦ setupStop_on h

/-- **From a call of `execute_once` with segments, in one given execution of Prove.** -/
theorem stages_of_own [CallShape] (hf : eventsFit x.adv = true) (hN : PoolUninit b.m0.dmem → SetupsEnd (OrOff (ColdEnd b Et) r) (OrOff (ColdEnd b Ep) r) b.rt tb off) (hl : ListPlaced) (hm : MorePlaced)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hex : Exec.execute x.prog x.input x.adv = .ok ex) {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock}
    {σ0 : RtState} {m0 m : MachineData} (A : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m)
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) (hn : r n = ⟨m, Kraken.label! executeOnceLabel⟩) : OnceStages Et Ep b tb off S k ks ke Hm x program σ0 m0 m r n := by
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
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have hs : PublishStart (b.rt.withBudget b.rt.budget) tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0 := A.start
  have runs (i : Nat) : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r i) := h0 ▸ hr.runs (Nat.zero_le i)
  -- the pool of `cpu::prove`'s call is not set up only if that of Prove's entry is not
  have cold : PoolUninit m0.dmem → PoolUninit b.m0.dmem := fun hu ↦ Classical.byContradiction fun hn ↦ A.warm hn hu
  let Et' := OrOff (ColdEnd b Et) r
  let Ep' := OrOff (ColdEnd b Ep) r
  let G (st : MachineState) : Prop := AllocAbort st ∨ PoolUninit b.m0.dmem ∧ SetupStopOf Et' Ep' b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st
  have seed : ∃ j, n ≤ j ∧ (ColdOrAbort Et Ep b tb off (r j) ∨ ∃ P : PoolSt, P.At σ0 tb (tb + addrOf workerIdDtpoffLabel) off m.dmem ∧ SeedOf b tb off S k ks ke Hm x program σ0 m0 true m P (r j)) := by
    obtain ⟨P, hP, seed⟩ := seed_at_run_elems (rt := b.rt) (Sl := b.rt.budget) (S := S) (Cs := AllocAbort)
      (Stp := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hpl hks hke c1 hs A.loaded A.built A.made hv
      hser.frame B.contracts B.df henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok
      ⟨fun _ h ↦ .inl (.inl h), fun hu ↦ setupStops_ends (hN (cold hu)) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨cold hu, h⟩⟩ A.pre A.own
    rw [← hk] at seed
    obtain ⟨j, hj, h | ⟨T, r1, t1, h, g1, g2, pb, bl', g3, g4, g5, g6, g7⟩⟩ := seed.along_trace hr hbase hn
    · exact ⟨j, hj, .inl (stop_on (h.resolve_right fun hn ↦ hn (runs j)))⟩
    · exact ⟨j, hj, .inr ⟨P, hP, T, r1, t1, h, g1, g2, pb, bl', g3, g4, g5, g6, g7.1⟩⟩
  refine ⟨seed, ?_, ?_, ?_⟩
  · -- the first walk
    obtain ⟨j, hj, h | ⟨P, -, T, r1, t', -, -, hpw, pb, bl', -, he⟩⟩ := seed
    · exact ⟨j, hj, .inl h⟩
    have le : Kraken.label! ExecuteMem.entryLabel = Host.addrOf ke := hke.label (j := 0) ExecuteMem.entry_at
    have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := A.loaded.align (by decide +kernel)
    have W : ∀ {K : MemWalkKit} {Sx : Nat}, b.rt.budget + 3344 ≤ Sx → WalkMemSpecIn K b.rt Sx := fun hx ↦
      walkMem_placed (fns := walkMemCode.map fun b ↦ ("", b)) B.contracts hal' (by
        rw [List.map_map]
        exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
        exact c2.walk b hb) hx
    obtain ⟨hpc, -, hw, hsh⟩ := he
    have pools : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
      intro q hq
      simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact A.loaded.align (by decide +kernel)
    obtain ⟨j', hj', hpc', hret, σ, hw⟩ := (SegRun.Top.Serial.segRun_walk hks pools B.contracts.1 (by omega) (by omega) (hw (fun _ ↦ False) fun _ h ↦ h.elim) hsh hpw).along_trace hr hbase (i := j) (by rw [← hpc])
    have hc := serial_walk (W (by omega)) hser (.refl _) .first hw
    rw [← hpc'] at hc
    refine ⟨j', by omega, .inr ⟨hpc'.trans le, hret, _, σ, bl', t', ?_, hc⟩⟩
    rfl
  · -- the first dispatch
    obtain ⟨Gw, hGw, wb, hw, seed⟩ := seed_heap (rt := b.rt) (Sl := b.rt.budget) (S := S) (Cs := AllocAbort)
      (Stp := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hpl hks hke c1 hs A.loaded A.built A.made hv
      hser.frame B.contracts B.df henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok
      ⟨fun _ h ↦ .inl (.inl h), fun hu ↦ setupStops_ends (hN (cold hu)) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨cold hu, h⟩⟩ A.pre
    rw [← hk] at seed
    obtain ⟨j, hj, h | ⟨T, r1, t', h⟩⟩ := seed.along_trace hr hbase hn
    · exact ⟨j, hj, .inl (stop_on (h.resolve_right fun hn ↦ hn (runs j)))⟩
    obtain ⟨c, hc, hcj, hcold, hcut⟩ := call_cuts_tight (rt := b.rt) (Sl := b.rt.budget)
      (Stop := fun st ↦ (JoinStop st ∨ SetupStopOf Et' Ep' b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hks c2 c3 A.loaded A.made hv hser
      B.contracts B.df h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun hu ↦ setupStops_ends (hN (cold hu)) (fun _ h _ ↦ .inl (.inl h.1)) fun _ h ↦ .inr h) hGw (hn ▸ hr.runs hj) h
    obtain ⟨j', hj', h | h | ⟨s, t1, yp, p, len, hb, h, -⟩⟩ := hcut.along_trace hr hbase rfl
    · exact ⟨j', by omega, .inr ⟨c, hc, .inl h⟩⟩
    · exact ⟨j', by omega, .inl (.inl h)⟩
    replace hc : RunCallTight b.rt tb off S ks x program m c := hc
    refine ⟨j', by omega, .inr ⟨c, hc, .inr ⟨s, t1, yp, p, len, ?_⟩⟩⟩
    have C := hc.1
    obtain ⟨Sc', L1, F⟩ := C.libs
    have hT := KitStops.narrow (Stp := fun _ ↦ True) (off := off) (Sc := Sc') c2.merge (.of_contracts B.contracts) (runFits_start hv A.made hser hf) fun _ _ ↦ trivial
    rw [← C.plan, ← C.seed, ← C.rt] at hT
    obtain ⟨R', hK, hnl⟩ := hc.2
    have hK : FewKit c.K := hK ▸ ⟨tightKit_bare R', hnl⟩
    have hfit := runFits_start hv A.made hser hf
    rw [← C.plan, ← C.seed] at hfit
    have hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off →
        PoolInitIn (fun st ↦ PoolStopOf Ep' b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) c.rt Si (c.σ0.tls 0) off := fun hw Si hS h ↦ by
      rw [C.rt] at hS
      rw [C.rt, C.tls] at h ⊢
      exact poolInit_tied (hN (cold (hcold hw))) B.df hS h
    obtain ⟨_, hps⟩ := F.closure
    exact ⟨Sc', hb, C.rt ▸ F.claimRoom, (joins_of_launch_at allocAbort_ok (hT c _ _ _ hK rfl rfl rfl L1 F).1 (fun K ↦ (hT (SegRun.Top.coldCtx c _ _ _ _ _ _) _ _ _ hK rfl rfl rfl (L1.cold K) (F.cold K)).1) L1 F hb hset h).imp_right fun h ↦
      (h.entry allocAbort_ok (fun σ1 pn ↦ SegRun.Top.Prep.claimRuns_narrow (c := c.rebase σ1 pn) hps F.code F.claimRoom F.table (WalkMem.BareKit.short hK.1) hK.2 hfit.room) L1 F hb hset).tied (fun _ h ↦ h) (runs j')⟩
  · -- each pass
    obtain ⟨Gw, hGw, wb, hw, seed⟩ := seed_heap (rt := b.rt) (Sl := b.rt.budget) (S := S) (Cs := AllocAbort)
      (Stp := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hpl hks hke c1 hs A.loaded A.built A.made hv
      hser.frame B.contracts B.df henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok
      ⟨fun _ h ↦ .inl (.inl h), fun hu ↦ setupStops_ends (hN (cold hu)) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨cold hu, h⟩⟩ A.pre
    rw [← hk] at seed
    obtain ⟨j, hj, h | ⟨T, r1, t', h⟩⟩ := seed.along_trace hr hbase hn
    · exact ⟨j, hj, .inl (stop_on (h.resolve_right fun hn ↦ hn (runs j)))⟩
    obtain ⟨c, hc, hcj, hcold, hpool⟩ := call_tight (rt := b.rt) (Sl := b.rt.budget) hks c2 c3 A.loaded B.contracts B.df h1 h2 h3 hGw (hn ▸ hr.runs hj) h
    replace hc : RunCallTight b.rt tb off S ks x program m c := hc
    refine ⟨j, hj, .inr ⟨c, hc, hcj, fun k s hs ↦ ?_⟩⟩
    have C := hc.1
    obtain ⟨Sc', L1, F⟩ := C.libs
    obtain ⟨R', hK, hnl⟩ := hc.2
    have hfit := runFits_start hv A.made hser hf
    rw [← C.plan, ← C.seed] at hfit
    rw [← C.tls] at L1
    obtain ⟨j', hj', h | ⟨c', a1, a2, h⟩⟩ := segRun_each (U := PoolUninit b.m0.dmem) (Stop := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st)
      (Setup := fun st ↦ PoolStopOf Ep' b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hr hbase hcj c2.merge (by rw [C.rt]; exact .of_contracts B.contracts) hfit (hK ▸ ⟨tightKit_bare R', hnl⟩) L1 F C.pre
      (by rw [C.rt, C.tls]; exact B.contracts.1) (by rw [C.stack]; omega) hpool (C.seed ▸ loopBy_seed) (C.seed ▸ ShortBy.start hv A.made) (fun hw ↦ cold (hcold hw)) (fun _ h ↦ .inl (.inl h))
      (fun hu ↦ by rw [C.rt, C.tls]; exact (setupStops_ends (hN hu) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨hu, h⟩).poolEnds)
      (fun hu Si hS h ↦ by
        rw [C.rt] at hS
        rw [C.rt, C.tls] at h ⊢
        exact poolInit_tied (hN hu) B.df hS h) hs
    · exact ⟨j', hj', .inl (stop_on (h.resolve_right fun hn ↦ hn (runs j')))⟩
    · exact ⟨j', hj', .inr ⟨c', a1, a2, h.map fun q ⟨t, yp, p, len, Sc, g1, g⟩ ↦ ⟨t, yp, p, len, Sc, g1, g.imp_right (·.tied (fun _ h ↦ h) (runs q))⟩⟩⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.stages_of_own
