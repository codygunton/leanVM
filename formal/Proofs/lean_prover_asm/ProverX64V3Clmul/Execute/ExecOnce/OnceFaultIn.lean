module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.OnceFault
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTied
public import ProverX64V3Clmul.Execute.ExecOnce.SegLanes
import ProverX64V3Clmul.Execute.WalkMem.LanesSpec
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Contract.Prove.HoldShared
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `execute_once` in `cpu::prove`'s run, for a run that fails (x86-64)

- `once_in_fault`, `once_closed_seg_fault`: `once_in` and `once_closed_seg` for the error;
- **`once_tied_fault`**: in the run from a given state, `execute_once` returns with its postcondition for `faultRun e`, or it stops: at an allocation failure's entry (the failing walk can stop with a capacity
  overflow too, `FailStop`), inside a setup of the pool, or inside `segments::run`; or the run is `LanesLost`;
- **`once_tied_fault_closed`**: the same without `LanesLost`, and for a main frame that is too large too (`RunFails`). A stop inside `segments::run` is then `SegStopLanes`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_laws callRepr_name)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput AtAllocFailure)
open ProverAsm.Model.End
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit (Runs Returned SetupStops SetupStopIn setupStops_abort eventually_runsBy)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok allocAbort_ok)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)

@[expose] public section

/-- **`LostAt` with the error `e`, in a call of `execute_once` that the run from `s0` makes.** -/
def LanesLost [Host] (e : ExecError) (s0 st : MachineState) : Prop :=
  ∃ k m, Placed code k ∧ Runs Host.exe s0 ⟨m, Kraken.label! executeOnceLabel⟩ ∧ Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ st ∧ LostAt k e m st

end

public section

section
variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {ρ : Nat}
  {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData}

/-- **`once_in_fault` where the contract of `segments::run` is only for calls with few shared reads** (`OnceCallsTight`): `execute_once` makes no other. -/
theorem once_in_fault_tight [CallShape] {L : Prop} {k St Sp Sd kr km : Nat} {Stp Cs : MachineState → Prop} {e : ExecError}
    (hpl : Placed code k) (hs : PublishStart rt tb off S0 x program bl0 ρ σ0 H0 m0)
    (hl : OnceImage (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hset : PoolUninit m0.dmem → ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs)
    (roomT : rt.budget ≤ St ∧ St + 8 ≤ S + segRunFrame) (roomP : rt.budget ≤ Sp ∧ Sp + 8 ≤ S + segRunFrame) (topo : TopologyInitSpec rt St tb) (pool : PoolInitSpec rt Sp tb off)
    (roomD : Sd + drainFrame ≤ S + segRunFrame) (roomC : rt.budget + 656 ≤ Sd) (drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (lone : LoneLib rt tb) (hbc : BcmpSpecDf rt.budget) (hcode : OnceCode) (hroom : rt.budget + onceCallRoom ≤ S + segRunFrame)
    (henv : EnvLookupSite rt (S + segRunFrame) off) (hkey : KeyConst (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
    (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off) (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunInAnd (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp (publishVocab tb off σ0 m0 m0.dmem) rt S (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0) (OnceCallsTight rt tb off S0 S x program σ0 H0 m0))
    (hwalk : ∀ R, WalkMemInFew (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp R rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    ∀ σ H p bl seg m, ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 (callRepr.only (· = program)) rt (S + segRunFrame + frameSize) σ H x p bl seg m →
      Eventually (step1 Host.exe) (fun st ↦ Returned (ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H p seg) m st ∨ Stp st ∨
        (¬ L ∧ LostAt k e m st)) ⟨m, Kraken.label! executeOnceLabel⟩ := by
  intro σ H p bl seg m h
  obtain ⟨hprog, rfl⟩ := ProverAsm.Model.End.programAt_only.1 h.prog
  have h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x p bl
      seg m := { h with prog := hprog, inputs := h.inputs }
  obtain ⟨hI, hX⟩ := call_image hs hl h
  -- a live block has no byte of the call's stack and of the lanes' `Vec`
  have live : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m (S + segRunFrame + frameSize) q ∨ InRange (reg m .r9) 24 q) := fun b hb q hq hx ↦
    h.notSrc q hx (h.run.1.live b hb q hq)
  have hlive := stackOff_of_bytes h.rt fun q hq b hb hx ↦ live b hb q hx (.inl hq)
  have hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24 := fun b hb ↦ by
    obtain ⟨-, hn, -, -, hb0, -⟩ := h.rt.2.2.1.2.2 b hb
    exact Fragment.apart_of_disjoint hb0 (by decide) hn (h.objs (reg m .r9, 24) (by simp [onceWr])).2.1 fun q hq hs ↦ live b hb q hq (.inr hs)
  obtain ⟨s1, s2, s3, s4, s5⟩ := hl.site _ _ _ _ _ _ _ _ _ _ (h.preVocab hX) hI
  have hw : Eventually (step1 Host.exe) _ ⟨m, Host.addrOf k⟩ := once_known_fault_tight_uninit (Block := Block) hpl h hsp hv hf hl.once hl.loop hl.seg hl.labs callRepr_laws hlive hvec (fun st h ↦ hcs st (hca st h)) hset hcs hst
    ⟨s1, s2, s3, s4, s5, roomT, roomP, topo, pool, hdk, roomD, by omega, drain, lone, once_claim hcode roomC hca⟩ hX (fun q hq ↦ own_image hs.image.loader.scratch hq) hI (once_format hcode lone hroom) (once_errNew hcode lone hroom) (fun Sh ↦ once_errNew_short hcode lone hroom Sh fun st h ↦ hcs st (hca st h)) (lone.tls.up (by omega))
    (once_lib hcode lone hbc hroom) hl.errno (fun w _ h2 ↦ envLookup_call henv (entry_of_shared h2 hsp hv hl.once callRepr_laws callRepr_name).1 h2 hs.image hl.fixed hkey) (fun q hq hf ↦ hl.fixed q hf (h.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩))) (lone.free.up (by omega)) lone.free (by unfold onceCallRoom at hroom; omega) hkr hkm
    (fun R r H' plan prog T s bl' t d ⟨a, ⟨e0, e, hw, b, b2⟩, c⟩ ↦ hseg R r H' plan prog T s bl' t d ⟨a, ⟨⟨e0, e, hw, σ, H, bl, seg, m, h, b⟩, b2⟩, c⟩) hwalk
  rw [show Kraken.label! executeOnceLabel = Host.addrOf k from hpl.label (j := 0) rfl]
  exact hw

/-- **`execute_once` meets its contract in the published run's call of `cpu::prove`** from `m0`, for a run that fails (`hf`), but without the clause `L` for the end `LostAt`. `hs`: the start of the call; `hl`: the image that the executor reads; `hseg`, `hwalk`: the contracts of the two interpreters; `henv`: the lookup of the profile's
variable finds none, at the key `hkey`; `lone`, `hbc`: the C library's contracts, `hcode`: the placed code of the other callees. `hset`: `Stp` takes the stops inside a setup, for the setups' contracts
(`topo`, `pool`) allow such ends; `Cs`: the stops of the dispatch's claims. -/
theorem once_in_fault [CallShape] {L : Prop} {k St Sp Sd kr km : Nat} {Stp Cs : MachineState → Prop} {e : ExecError}
    (hpl : Placed code k) (hs : PublishStart rt tb off S0 x program bl0 ρ σ0 H0 m0)
    (hl : OnceImage (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hset : ProverX64V3Clmul.DispKit.SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs)
    (roomT : rt.budget ≤ St ∧ St + 8 ≤ S + segRunFrame) (roomP : rt.budget ≤ Sp ∧ Sp + 8 ≤ S + segRunFrame) (topo : TopologyInitSpec rt St tb) (pool : PoolInitSpec rt Sp tb off)
    (roomD : Sd + drainFrame ≤ S + segRunFrame) (roomC : rt.budget + 656 ≤ Sd) (drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (lone : LoneLib rt tb) (hbc : BcmpSpec rt.budget) (hcode : OnceCode) (hroom : rt.budget + onceCallRoom ≤ S + segRunFrame)
    (henv : EnvLookupSite rt (S + segRunFrame) off) (hkey : KeyConst (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
    (hdk : DfKept) (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hseg : SegRunInAnd (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp (publishVocab tb off σ0 m0 m0.dmem) rt S (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0) (OnceCalls rt tb off S0 S x program σ0 H0 m0))
    (hwalk : ∀ R, WalkMemInAnd (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp (fixedKit R rowsHeld) rt (S + 2448) (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)) :
    ∀ σ H p bl seg m, ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 (callRepr.only (· = program)) rt (S + segRunFrame + frameSize) σ H x p bl seg m →
      Eventually (step1 Host.exe) (fun st ↦ Returned (ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H p seg) m st ∨ Stp st ∨
        (¬ L ∧ LostAt k e m st)) ⟨m, Kraken.label! executeOnceLabel⟩ :=
  once_in_fault_tight hpl hs hl hsp hv hf (fun _ ↦ hset) hcs hca hst roomT roomP topo pool roomD roomC drain lone (.of_kept hdk hbc) hcode hroom henv hkey ⟨.of_kept hdk topo, .of_spec hdk pool⟩ hkr hkm
    (fun R r H plan prog T s bl t m ⟨a, b1, c⟩ ↦ hseg R r H plan prog T s bl t m ⟨a, b1.1, c⟩) fun R ↦ (hwalk R).few

end

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **`once_closed_seg_fault` where the contract of `segments::run` is only for calls with few shared reads** (`OnceCallsTight`). -/
theorem once_closed_seg_fault_tight [CallShape] {L : Prop} {Stp Cs : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : PoolUninit m0.dmem → SetupStops Stp (rt.withBudget Sl) tb off)
    (hseg : SegRunInAnd (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0) (OnceCallsTight (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0)) :
    ∀ σ H p bl seg m, ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 (ProverAsm.Model.End.Repr.callRepr.only (· = program))
        (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H x p bl seg m →
      Eventually (step1 Host.exe) (fun st ↦ Returned (ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (faultRun e) (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H p seg) m st ∨ Stp st ∨
        (¬ L ∧ LostAt k e m st)) ⟨m, Kraken.label! executeOnceLabel⟩ := by
  have hR := hRC.withBudget
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have e5 : (rt.withBudget Sl).budget = Sl := rfl
  have e6 : onceCallRoom = 1584 := rfl
  obtain ⟨-, -, -, -, -, hbc, -, -, -, -, -, -, -, -, -, -, topo, pool, -⟩ := id hR.1
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  obtain ⟨_, hkr⟩ := h.merge.rowSetDrop
  exact once_in_fault_tight hpl hs loaded.image hsp hv hf hset hcs hca hst (by omega) (by omega) topo pool (by omega) (by omega) (hR.2.1 (Sc + SegRun.workerFrame) (by omega) h2)
    (ProverX64V3Clmul.Execute.loneLib_of_contracts hRC hdk.bcmp) hdk.bcmp hcode (by omega) henv loaded.key ⟨hdk.withBudget.topology, hdk.withBudget.pool⟩ hkr hkm
    hseg fun R σ prog es bl tb m hm ↦ (walkIn_few (fun K ↦ WalkMem.walkMem_placed_few (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hR hal' (by
      rw [List.map_map]
      exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
      exact h.walk b hb) (by omega)) (fun st h ↦ hcs st (hca st h)) seed_sizes σ prog es bl tb m hm).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ ↦ h.2.2.2⟩

/-- **`once_in_fault` with `walk::<Mem>` proved.** The premises are `once_closed_seg_on`'s, with `hf` for `hser`. -/
theorem once_closed_seg_fault [CallShape] {L : Prop} {Stp Cs : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : SetupStops Stp (rt.withBudget Sl) tb off)
    (hseg : SegRunInAnd (fun d a b ↦ L → WalkMem.LanesOnErr d a b) Stp (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0) (OnceCalls (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0)) :
    ∀ σ H p bl seg m, ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 (ProverAsm.Model.End.Repr.callRepr.only (· = program))
        (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H x p bl seg m →
      Eventually (step1 Host.exe) (fun st ↦ Returned (ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (faultRun e) (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H p seg) m st ∨ Stp st ∨
        (¬ L ∧ LostAt k e m st)) ⟨m, Kraken.label! executeOnceLabel⟩ :=
  once_closed_seg_fault_tight hpl hkm hcode h hs loaded hsp hv hf hRC hdk henv h1 h2 h3 hcs hca hst (fun _ ↦ hset)
    (fun R r H plan prog T s bl t m ⟨a, b1, c⟩ ↦ hseg R r H plan prog T s bl t m ⟨a, b1.1, c⟩)

/-- **`execute_once` in the published run's call of `cpu::prove`**, for a run that fails with `e`, its stops in the run from `s0`. The premises are `once_tied_exact_on`'s, with `hf` for the run that halts. -/
theorem once_tied_fault_on [CallShape] {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : FaultRun x program m1 e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AtAllocFailure st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopOf (StopOrPool (rt.withBudget Sl) tb off s0) (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st ∨ LanesLost e s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  let G (st : MachineState) : Prop := AtAllocFailure st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopOf (StopOrPool (rt.withBudget Sl) tb off s0) (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st
  have hset := setupStops_abort (rt := rt.withBudget Sl) (tb := tb) (off := off) (s0 := s0) (G := G) (fun _ h _ ↦ .inl h.1) fun _ h ↦ .inr (.inl h)
  have hjoin := setupStops_abort (rt := rt.withBudget Sl) (tb := tb) (off := off) (s0 := s0) (G := fun st ↦ JoinStop st ∨ G st) (fun _ h _ ↦ .inr (.inl h.1)) fun _ h ↦
    .inr (.inr (.inl h))
  have call := once_closed_seg_fault (L := False) (Block := Block) hpl hkm hcode h hs loaded hsp hv (.inl ⟨m1, hf⟩) hRC hdk henv h1 h2 h3 hset.alloc (fun _ h ↦ h) allocAbort_ok hset
    fun R r H plan prog T s bl t m hm ↦ ((segRunIn_ends (W := StopOrPool (rt.withBudget Sl) tb off s0) StopOrPool.of_stop (segRun_closed_on hps h hx loaded hsp hv hRC hdk h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ ↦ hjoin)) (fun _ h ↦ h)
      (fun st h ↦ h.elim (fun h ↦ .inl (.stop (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h))) fun h ↦ h.elim (·.ends) fun h ↦ .inl (.stop (joinStop_ok.1 _ h.1))) fun _ h ↦ .inr (.inr h)) R r H plan prog T s bl t m hm).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2, False.elim⟩
  intro σ H p bl seg m hm
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! executeOnceLabel⟩
  swap
  · exact .done _ (.inr (.inr hr))
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (call σ H p bl seg m hm)).mono fun st ⟨h, h'⟩ ↦ ?_
  rcases h with h | (h | h) | ⟨-, h⟩
  · exact .inl h
  · exact .inr (.inl (h.imp_right (·.imp_right .inl)))
  · exact .inr (.inr h)
  · exact .inr (.inl (.inr (.inr (.inr ⟨k, m, hpl, hr, h', h⟩))))

/-- **`once_tied_fault_on` for the C entry's program** (`shimRepr`). -/
theorem once_tied_fault {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : FaultRun x program m1 e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AtAllocFailure st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopOf (StopOrPool (rt.withBudget Sl) tb off s0) (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st ∨ LanesLost e s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_tied_fault_on hpl hps hkm hcode h hx hs loaded hsp hv hf hRC hdk henv h1 h2 h3 s0

/-- **`once_tied_fault_on` without the end `LanesLost`**, for each run that fails with `e` (`RunFails`), its stops in the run from `s0`. The premises are `once_tied_exact_on`'s, with `hf` for the run that halts. -/
theorem once_tied_fault_closed_on [CallShape] {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AtAllocFailure st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopLanes (StopOrPool (rt.withBudget Sl) tb off s0) (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  let G (st : MachineState) : Prop := AtAllocFailure st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopLanes (StopOrPool (rt.withBudget Sl) tb off s0) (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st
  have hset := setupStops_abort (rt := rt.withBudget Sl) (tb := tb) (off := off) (s0 := s0) (G := G) (fun _ h _ ↦ .inl h.1) fun _ h ↦ .inr (.inl h)
  have hjoin := setupStops_abort (rt := rt.withBudget Sl) (tb := tb) (off := off) (s0 := s0) (G := fun st ↦ JoinStop st ∨ G st) (fun _ h _ ↦ .inr (.inl h.1)) fun _ h ↦
    .inr (.inr (.inl h))
  have call := once_closed_seg_fault (L := True) (Block := Block) hpl hkm hcode h hs loaded hsp hv hf hRC hdk henv h1 h2 h3 hset.alloc (fun _ h ↦ h) allocAbort_ok hset
    fun R r H plan prog T s bl t m hm ↦ ((segRunIn_ends_lanes (W := StopOrPool (rt.withBudget Sl) tb off s0) StopOrPool.of_stop (segRun_closed_lanes_on hps h hx loaded hsp hv hRC hdk h1 h2 h3 (fun _ h ↦ .inl (.inl h)) hjoin) (fun _ h ↦ h)
      (fun st h ↦ h.elim (fun h ↦ .inl (.stop (ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h))) fun h ↦ h.elim (·.ends) fun h ↦ .inl (.stop (joinStop_ok.1 _ h.1))) fun _ h ↦ .inr (.inr h)) R r H plan prog T s bl t m hm).mono
        fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ ↦ h.2.2.2⟩
  exact fun σ H p bl seg m hm ↦ (call σ H p bl seg m hm).mono fun _ h ↦ h.imp_right (·.resolve_right fun h ↦ h.1 trivial)

/-- **`once_tied_fault_closed_on` for the C entry's program** (`shimRepr`). -/
theorem once_tied_fault_closed {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e : ExecError}
    (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : RunFails x program e)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (s0 : MachineState) :
    ExecuteOnceSharedIn (fun st ↦ (AtAllocFailure st ∨ SetupStopIn (rt.withBudget Sl) tb off s0 st ∨ SegStopLanes (StopOrPool (rt.withBudget Sl) tb off s0) (publishVocab tb off σ0 m0 m0.dmem) (rt.withBudget Sl) S s0 st) ∨
      ¬ Runs Host.exe s0 st) (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program)) (faultRun e)
      (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_tied_fault_closed_on hpl hps hkm hcode h hx hs loaded hsp hv hf hRC hdk henv h1 h2 h3 s0

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_in_fault
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_in_fault_tight
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_closed_seg_fault_tight
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_closed_seg_fault
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_tied_fault
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_tied_fault_closed
