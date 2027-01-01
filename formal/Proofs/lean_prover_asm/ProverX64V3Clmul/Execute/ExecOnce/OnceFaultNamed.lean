module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceWay
public import ProverX64V3Clmul.Execute.ExecOnce.OnceFault
public import ProverX64V3Clmul.Execute.ExecOnce.SeedCallAt
import all ProverX64V3Clmul.Execute.ExecOnce.OnceFault
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverX64V3Clmul.Execute.SegRun.Top.PoolShare
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.ExecOnce.EarlyPost
import ProverX64V3Clmul.Execute.ExecOnce.TightShare
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# `execute_once` on an input that fails, with all that its call of `segments::run` has (x86-64)

**`once_fault_named`**: from the call of `execute_once` to a stop, or to its call of `segments::run` with `SeedCallAt` (the arguments, the return address, `TABLES`, the pool and the kit), and from there on any way `Way` to the return with the error or with no result. It is `once_named` for a run that fails.
`seg_call_fault_named`, `back_seg_fault_named`: its two halves, the contract of the call and what comes after it. After an error the return needs the steps' `Vec` whole (`LanesOnErr`). The error leaves `TOPOLOGY` set, with no premise on it at the call (`OnceFactPost`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.End
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState Plan ExecError planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (run0 startMem eventsFit)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW lanesBytes LanesOnErr WalkMemPre)
open LeanVM.Semantics (LeanIsaProgram)
open ProverX64V3Clmul.DispKit (Runs SetupsFrom)
open ProverX64V3Clmul.Execute.SegRun.Top (pool_of_call PoolSite ColdSite WarmW ColdW)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)

open ProverAsm.Contract.Layout (TablesBuilt)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

public section

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {off S Sl Sw Sc ks T : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {σ2 : RtState} {m2 : MachineData} {Z G : BitVec 64 → Prop}

/-- **`segments::run`'s contract at one call of `execute_once` at `mo`, for a run that fails, with the names of the call**: its runtime, its blocks, its kit, its environment and its pool. The premises are the same. -/
theorem seg_call_fault_named [ProverAsm.Model.End.Repr.CallShape] {Stp : MachineState → Prop} {Way : SegRun.Top.Ctx → (MachineState → Prop) → MachineState → Prop}
    (hbind : ∀ {c : SegRun.Top.Ctx} {Q Q' : MachineState → Prop} {st : MachineState}, Way c Q st → (∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stp r) r) → Way c Q' st)
    (hks : Placed SegmentsRun.code ks) (hcode : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced) {W2 : BitVec 64 → Prop} {σ3 : RtState} {m3 : MachineData} (loaded : ExecLoaded W2 σ3 m3 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hway : ∀ {Sd S1 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (e : SegRun.Top.Ctx), e.k = ks → e.rt = rt.withBudget Sl → e.S = S → e.σ0.tls 0 = tb →
      SegRun.Top.Serial.CallLib e (e.σ0.tls 0) (e.σ0.tls 0 + addrOf workerIdDtpoffLabel) off Sd → SegRun.Top.Serial.LaunchLib e off S1 →
      SegRun.Top.OnceEntry (fun s ↦ SegRun.Top.Serial.LoopBy s ∧ SegRun.Top.Serial.ShortBy s) (e.σ0.tls 0 + addrOf workerIdDtpoffLabel) off σs ms H e →
      (∀ q, Hints.TableMem e.tb0 q → HeldMem e.σ0 H q) → TablesKept w e.σ0 e.m0.dmem H →
      (PoolUninit ms.dmem → PoolUninit m2.dmem) →
      SegRun.Top.FewKit e.K ∧ e.plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ e.x0 = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 →
      Way e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧ SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) (e.σ0.tls 0 + addrOf workerIdDtpoffLabel) off σs ms).tabled w).whole e.rt e.S
        e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data ∧ LanesOnErr r.data.dmem (reg e.m0 .rdi) (reg e.m0 .r8)) ⟨e.m0, Host.addrOf e.k⟩)
    {R H G' : BitVec 64 → Prop} {r : RtState} {bl : List Region} {t : Option Hints.GPowHdr} {m mo : MachineData}
    (hpre : ∀ W : BitVec 64 → Prop, (∀ q, W q → G q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) (rt.withBudget Sl) S r (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl t m) (hpl : NoWrap (reg m .rsi) 48)
    (hC : CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ2 m2 G' S T r t m R bl) (hTi : TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams m)
    (hG : ∀ q, G' q → G q) (hsh : (publishVocab tb off σ2 m2 m2.dmem).Sh.At r m.dmem H) (hoff : ∀ q, HeldMem r H q → ¬ scratchRet m (S + segRunFrame) q ∧ ¬ WalkW m bl q)
    (hr : Runs Host.exe ⟨mo, Kraken.label! executeOnceLabel⟩ ⟨m, Kraken.label! segRunLabel⟩) :
    ∃ c, (RunCall (rt.withBudget Sl) tb off S ks x program mo c ∧ c.m0 = m ∧ c.σ0 = r ∧ c.bl0 = bl ∧ (∃ R', c.K = tightKit R' ∧ SegWalk.NoLong R' ∧ ∀ q, R' q → R q) ∧ (∃ W, c.E = topoEnv W) ∧
      SegRun.Top.PoolCall c (tb + addrOf workerIdDtpoffLabel) off 0 ∧ WideAt c G R) ∧ Way c (fun r2 ↦ r2.pc = retOf m ∧ rspOf r2.data = rspOf m + 8#64 ∧
      SegRunPostShared (fixedKit R rowsHeld) (publishVocab tb off σ2 m2 m2.dmem) (rt.withBudget Sl) S r H (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl m r2.data ∧ LanesOnErr r2.data.dmem (reg m .rdi) (reg m .r8)) ⟨m, Kraken.label! segRunLabel⟩ := by
  have hR := hRC.withBudget
  have hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
    intro q hq
    simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact loaded.align (by decide +kernel)
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  have ht := hC.tls
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : drainFrame = 128 := rfl
  have hS : drainFrame + 232 ≤ S + WalkMem.walkFrame := by omega
  subst ht
  rw [show Kraken.label! segRunLabel = Host.addrOf ks from hks.label (j := 0) rfl] at hr ⊢
  obtain ⟨R', hTi⟩ := hTi
  let e0 : SegRun.Top.Ctx := {
    K := tightKit R', KSreads := R', KSentries := fun _ _ _ ↦ True, E := topoEnv fun _ ↦ False, rt := rt.withBudget Sl, S := S, σ0 := r, plan := (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1, prog := x.prog,
    threads := T, x0 := seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1, es0 := [], bl0 := bl, tb0 := t, m0 := m, k := ks }
  obtain ⟨W, -, hst, hcall, hrest, hro, hrd, -⟩ := pool_of_call (c := e0) (Sd := 0) (hC.sub hTi.sub) (fun W hW ↦ (hpre W hW).tight hTi) hG (by show 0 + drainFrame + 232 ≤ S + _; omega)
  have hL : SegRun.Top.Layout (e0.withW W) := .of_pre hst.toSegRunPre (fun q hq ↦ (hst.planOff q hq).2) hpl hC.here.noWrap.1 (.of_reads fun q hq ↦ .inr (.inl hq))
    ⟨hal _ (.head _), hal _ (.tail _ (.head _))⟩
  have hpool : (∃ P l, PoolSite (e0.withW W) P r l t bl m.dmem ∧ P.tbs 0 = r.tls 0 ∧ P.off = off ∧ P.cell = r.tls 0 + addrOf workerIdDtpoffLabel ∧
        ∀ q, W q → WarmW (e0.withW W) P l q) ∨
      ∃ (J : Image) (line : BitVec 64 × Nat), ColdSite J (e0.withW W) r (r.tls 0) off line m.dmem ∧ ∀ q, W q → ColdW (e0.withW W) line q := by
    rcases hcall with ⟨P, l, A, h0, h1, h2, -, hw⟩ | ⟨line, C, -, hw⟩
    · refine .inl ⟨P, l, A, h0, h1, h2, fun q hq ↦ ?_⟩
      rcases (hw q).1 hq with h | h | h | ⟨b, hb, h⟩
      · exact .inl h
      · exact .inr (.inl ⟨h.1, .inl h⟩)
      · exact .inr (.inl ⟨h.1, .inr h.2⟩)
      · obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
        refine .inr (.inr ⟨i, List.mem_range.1 hi, ?_⟩)
        rcases List.mem_cons.1 hb with rfl | hb
        · exact .inl h
        · rw [List.mem_singleton.1 hb] at h
          exact .inr h
    · refine .inr ⟨_, line, C, fun q hq ↦ ?_⟩
      rcases (hw q).1 hq with h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · rw [scratchCell_obj C.cold.loader.scratch] at h
        exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
  obtain ⟨hW, hT, M, hM⟩ := SegRun.Top.ready_start (e := e0.withW W) (H := H) hsh.1 hoff hC.here proveImage_statics hst.table.1
    (hpool.imp_left fun ⟨P, l, A, h⟩ ↦ ⟨P, l, A.ready, h⟩)
  have hE : SegRun.Top.OnceEntry (fun s ↦ SegRun.Top.Serial.LoopBy s ∧ SegRun.Top.Serial.ShortBy s) (r.tls 0 + addrOf workerIdDtpoffLabel) off σ2 m2 H (e0.withW W) :=
    ⟨hst, hL, ⟨SegRun.Top.loopBy_seed, .start hv hsp⟩, hrest, ⟨W, rfl⟩, hC.here.loader.scratch, hro, hrd, hW, M, hM⟩
  obtain ⟨L, F⟩ := SegRun.Top.onceLibs_of_contracts_at (A := fun _ ↦ True) (rt := rt.withBudget Sl) (S := S) (KE := fun _ _ _ _ ↦ True) hR hcode hx hdk.withBudget hal hal' loaded.tableAt h1 h2 h3 R' H (e0.withW W) trivial rfl rfl rfl rfl rfl hks hE
  refine ⟨e0.withW W, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hst, hL, ⟨Sc, L, F⟩, hr⟩, rfl, rfl, rfl, ⟨R', rfl, hTi.few, hTi.sub⟩, ⟨W, rfl⟩, hcall, hpre⟩,
    hbind (hway (e0.withW W) rfl rfl rfl rfl L F hE hT hsh.2 id ⟨⟨tightKit_bare R', hTi.few⟩, rfl, rfl⟩) fun _ hp ↦ .done _ (.inl ⟨hp.1, hp.2.1, SegRunPostShared.wide hTi.sub hp.2.2.1, hp.2.2.2⟩)⟩

end

section
variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 w : DataMem} {Z : BitVec 64 → Prop} {σ0 σ r : RtState} {m0 m : MachineData}
  {rt : Runtime} {S k T : Nat} {H Hq : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {Stp : MachineState → Prop}
  {t : Option Hints.GPowHdr} {st : MachineState} {wb : List Region}

/-- **From the call of `segments::run` to `execute_once`'s return**, for a run that fails, on the way that the call's contract says (`hseg`): `back_seg_way_from` for the error. The contract also gets the runtime and the shared reads there. -/
theorem back_seg_fault_named [ProverAsm.Model.End.Repr.CallShape] {ι : Type} {Way : ι → (MachineState → Prop) → MachineState → Prop}
    (hbind : ∀ {c : ι} {Q Q' : MachineState → Prop} {st : MachineState}, Way c Q st → (∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stp r) r) → Way c Q' st)
    {Block : Type} {tp : Bool} {e : ExecError} {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed code k)
    (h : ExecuteOncePre ((onceVocab tb cell off σs ms w0).whole.topoIf tp) Z σ0 m0 ProverAsm.Model.End.Repr.callRepr rt (S + segRunFrame + frameSize) σ H x program bl true m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hP : ProgramLaws ProverAsm.Model.End.Repr.callRepr) (hC : LabsRo Z σ0 m0)
    (hf : FaultRun x program m1 e) (hout : SameOutside m.dmem w InTopo) (htop : ∀ q, InTopo q → HeldMem σ H q) (hT : tp = true → TopologyAt T w)
    (h2 : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) Z σ0 m0 ProverAsm.Model.End.Repr.callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true
      { m with dmem := w })
    (hlv : EntryLive (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hlb : EoLabs (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (b1 : (callVocab tb cell off σs ms w0 σ H m h.base.histPre w).Sh.At r st.data.dmem Hq)
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
      (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 rt S T (HeapByte Z σ0 m0)
      (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧
        TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) true r Hq t st)
    (hfree : FreeSpec rt (S + segRunFrame)) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S + segRunFrame)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    {X : ι → MachineData → Prop} (hseg : ∀ (R H1 : BitVec 64 → Prop) (r1 : RtState) (bl : List Region) (t : Option Hints.GPowHdr),
      (∀ W : BitVec 64 → Prop, (∀ q, W q → HeapByte Z σ0 m0 q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r1 (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl t st.data) → NoWrap (reg st.data .rsi) 48 →
      CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m (· ∈ onceBuf m)) S T r1 t st.data R bl →
      TightAt R (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data → (onceVocab tb cell off σs ms w0).whole.Sh.At r1 st.data.dmem H1 →
      (∀ q, HeldMem r1 H1 q → ¬ scratchRet st.data (S + segRunFrame) q ∧ ¬ WalkW st.data bl q) → r1 = r → (∃ pb, R = eoReadsOf (onceCall (callVocab tb cell off σs ms w0 σ H m h.base.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) wb pb ∧ ∀ b ∈ pb, b ∈ r1.live ∧ b ∉ bl) → ∃ c, X c st.data ∧ Way c (fun r2 ↦ r2.pc = retOf st.data ∧ rspOf r2.data = rspOf st.data + 8#64 ∧
          SegRunPostShared (fixedKit R rowsHeld) (onceVocab tb cell off σs ms w0).whole rt S r1 H1 (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog T
            (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] bl st.data r2.data ∧ LanesOnErr r2.data.dmem (reg st.data .rdi) (reg st.data .r8)) ⟨st.data, Kraken.label! segRunLabel⟩) :
    ∃ c, X c st.data ∧ Way c (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      OnceFactPost ((onceVocab tb cell off σs ms w0).whole.topoIf tp) TopologySet (faultRun e) (faultRepr Block) rt (S + segRunFrame + frameSize) σ H program true
        m st'.data) st := by
  obtain ⟨d0, pb, bl1, hd0, hpb, ⟨hk, hvk, g, P, st0, B0, F, rest, n1, n2, n3, hA, hm, hd, hrt, hb, rfl, hB, hN, hrest⟩, ⟨hpc, hret⟩, hpre, hsh⟩ := hc
  obtain ⟨hs2, hm2, hb0⟩ := back_facts h.base hout htop h2
  have he := (entry_of_shared h2 hsp hv hO hP ProverAsm.Model.End.Repr.callRepr_name).1
  have hbuf := hb0 hk 0 hvk
  rw [hbuf] at hb hpre hsh hpb
  -- the shared memory at the call
  obtain ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩ := b1
  have hTn : tp = true → ∃ T, TopologyAt T st.data.dmem := fun e ↦ ⟨T, topo_at_call (h0 := h.base.histPre) (hT e) ⟨⟨H1, h1, hla, h3, h4⟩, hx1, hx2⟩⟩
  have hheld : ∀ q, HeldMem r H1 q → Hq q := fun q hq ↦ (h4.held q).2 (.inl hq)
  have est : st = ⟨st.data, Kraken.label! segRunLabel⟩ := by rw [← hpc]
  have hnwp : NoWrap (reg st.data .rsi) 48 := by
    rw [hd.rsi]
    exact (he.ok.frame_clean.sub (show 600 + 48 ≤ frameSize + 8 by decide) (by decide)).1
  obtain ⟨c, hX, hthr⟩ := hseg _ H1 r _ t hpre hnwp hsh.1 hsh.2 h1 (fun q hq ↦ ⟨fun hx ↦ by
    have hown : (view r Hq fun _ ↦ False).own q := .inr (.inl (.inl (hheld q hq)))
    exact he.ok.not_scratchRet_of_heapish (hrt.own q hown) (he.ok.scratch_sub hd.rsp hx),
    fun hx ↦ (wOwn_call he hlv hrt hd hb q hx).1 (.inr (.inl (.inl (hheld q hq))))⟩) rfl ⟨pb, rfl, hpb⟩
  rw [← est] at hthr
  refine ⟨c, hX, hbind hthr fun st2 hst ↦ ?_⟩
  obtain ⟨hpc2, hsp2, ⟨r', H1', bl', eb, hstep, res, hloops, hres⟩, hlan⟩ := hst
  rw [hret] at hpc2
  have hSer : startMem GPow (onePlan program) (x.input.word0, x.input.word1) = .ok m1 := hf.start
  have hstart : seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 =
      (m1, run0 (onePlan program), #[]) := seedState_start hSer
  rcases res with e' | ⟨_ | y'⟩
  · -- the error is the serial walk's
    obtain ⟨hae, hie, htk, hM, y0, hk', n', hMf, hv', rfl⟩ := hres
    have hloops' := hloops
    rw [hstart] at hloops'
    replace hie := errIs_code (hf.seg_code hv hsp hloops') hie
    have hal : hk'.ptr ≠ 0 ∧ hk'.ptr.toNat % 8 = 0 := (hlan.form hae).of_hdr hv'
    exact (seg_post_err_topology (Block := Block) (Rel := faultRunAny e) (topoIf_stable (whole_stable _)) h hm2 hs2 rfl hpl he hlv hlb hC hfree hfs hSf hkr hkm
      (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest (ExecVocab.topoIf_entry h1 hTn) hla h3 h4.topoIf rfl hstep.topoIf hpc2 hsp2 hMf hv' htk hae hie hal fun _ ↦ .inr rfl).mono fun _ ⟨a1, a2, a3, a4⟩ ↦ .inl ⟨a1, a2, .inl ⟨post_fault a3, a4⟩⟩
  · -- `Ok(false)`
    obtain ⟨rfl, ⟨z, es', hz⟩, ht0, ht1⟩ := hres
    rw [List.append_nil] at hstep
    exact (seg_post_none (Block := Block) (Rel := OnceRel.none (faultRunAny e)) (topoIf_stable (whole_stable _)) h hm2 hs2 rfl hpl he hlv hlb hC hfree hfs hSf hkr hkm
      (fun _ ↦ False.elim) hA hm hd hrt hb hB hN hrest (ExecVocab.topoIf_entry h1 hTn) hla h3 h4.topoIf rfl hstep.topoIf hpc2 hsp2 (heldRows_fixed _) hz ⟨ht0, ht1⟩ ⟨.inl ⟨rfl, rfl⟩, rfl⟩).mono fun _ ⟨a1, a2, a3⟩ ↦ .inl ⟨a1, a2, .inr (post_fault_none a3)⟩
  · -- `Ok(true)` is not possible
    obtain ⟨-, ⟨rows, hrows, -⟩, -⟩ := hres
    rw [hstart] at hrows
    exact absurd hrows (hf.seg_none hv hsp)

end

section
variable [Host] {rt : Runtime}

/-- **`once_way` for a run that fails**: from the call at `m`, a stop, or the call `c` of `segments::run` at the program's seed, with all that the call has there (`SeedCallIn`), and from it on the way `Way` to the return with the error or with `None`. `hb`: `TABLES` are built at `cpu::prove`'s call. For `tp = true` the call comes with `TOPOLOGY` set, so no stop of its setup is asked. After the error `TOPOLOGY` is set for each `tp`. -/
theorem once_fault_named [ProverAsm.Model.End.Repr.CallShape] {tp : Bool} {Stp Cs : MachineState → Prop} {Way : SegRun.Top.Ctx → (MachineState → Prop) → MachineState → Prop}
    (hbind : ∀ {c : SegRun.Top.Ctx} {Q Q' : MachineState → Prop} {st : MachineState}, Way c Q st → (∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stp r) r) → Way c Q' st)
    {Block : Type} {tb : BitVec 64} {off S S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {e' : ExecError}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (hc2 : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced) (hps : Placed SegmentsRun.code ks)
    (hb : TablesBuilt m0.dmem) (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hf : FaultRun x program m1 e')
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : SetupsFrom tp m0.dmem Stp Stp (rt.withBudget Sl) tb off)
    (hway : ∀ {Sd S1 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (e : SegRun.Top.Ctx), e.k = ks → e.rt = rt.withBudget Sl → e.S = S → e.σ0.tls 0 = tb →
      SegRun.Top.Serial.CallLib e (e.σ0.tls 0) (e.σ0.tls 0 + addrOf workerIdDtpoffLabel) off Sd → SegRun.Top.Serial.LaunchLib e off S1 →
      SegRun.Top.OnceEntry (fun s ↦ SegRun.Top.Serial.LoopBy s ∧ SegRun.Top.Serial.ShortBy s) (e.σ0.tls 0 + addrOf workerIdDtpoffLabel) off σs ms H e →
      (∀ q, Hints.TableMem e.tb0 q → HeldMem e.σ0 H q) → TablesKept w e.σ0 e.m0.dmem H →
      (PoolUninit ms.dmem → PoolUninit m0.dmem) →
      SegRun.Top.FewKit e.K ∧ e.plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧ e.x0 = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1 →
      Way e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧ SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) (e.σ0.tls 0 + addrOf workerIdDtpoffLabel) off σs ms).tabled w).whole e.rt e.S
        e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data ∧ LanesOnErr r.data.dmem (reg e.m0 .rdi) (reg e.m0 .r8)) ⟨e.m0, Host.addrOf e.k⟩)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h' : ExecuteOncePre ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 ProverAsm.Model.End.Repr.callRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl true m) :
    Eventually (step1 Host.exe) (fun q ↦ Stp q ∨ ∃ c, SeedCallIn (rt.withBudget Sl) tb off S k ks x program σ H m c ∧ q = ⟨c.m0, Host.addrOf c.k⟩ ∧
      Way c (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        OnceFactPost ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) TopologySet (faultRun e') (faultRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
          program true m st'.data) q) ⟨m, Kraken.label! executeOnceLabel⟩ := by
  have h := h'.base
  have hR := hRC.withBudget
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have e5 : (rt.withBudget Sl).budget = Sl := rfl
  have e6 : onceCallRoom = 1584 := rfl
  obtain ⟨-, -, -, -, -, hbc, -, -, -, -, -, -, -, -, -, -, topo, pool, -⟩ := id hR.1
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  obtain ⟨_, hkr⟩ := hc2.merge.rowSetDrop
  have hl := loaded.image
  have lone := ProverX64V3Clmul.Execute.loneLib_of_contracts hRC hdk.bcmp
  have hroom : (rt.withBudget Sl).budget + onceCallRoom ≤ S + segRunFrame := by omega
  have roomS : Sl ≤ Sl ∧ Sl + 8 ≤ S + segRunFrame := by omega
  have roomD : Sc + SegRun.workerFrame + drainFrame ≤ S + segRunFrame := by omega
  have hP := ProverAsm.Model.End.Repr.callRepr_laws
  obtain ⟨hI, hX⟩ := call_image hs hl h
  -- a live block has no byte of the call's stack and of the lanes' `Vec`
  have live : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m (S + segRunFrame + frameSize) q ∨ InRange (reg m .r9) 24 q) := fun b hb q hq hx ↦
    h.notSrc q hx (h.run.1.live b hb q hq)
  have hlive := stackOff_of_bytes h.rt fun q hq b hb hx ↦ live b hb q hx (.inl hq)
  have hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24 := fun b hb ↦ by
    obtain ⟨-, hn, -, -, hb0, -⟩ := h.rt.2.2.1.2.2 b hb
    exact Fragment.apart_of_disjoint hb0 (by decide) hn (h.objs (reg m .r9, 24) (by simp [onceWr])).2.1 fun q hq hs ↦ live b hb q hq (.inr hs)
  obtain ⟨s1, s2, s3, s4, s5⟩ := hl.site _ _ _ _ _ _ _ _ _ _ (h.preVocab hX) hI
  have hnm : (program.decoded.witness.map (·.1)).Nodup := by
    obtain ⟨-, -, hwit, -⟩ := hsp.context hv
    rw [hwit]
    exact hv.2.2.2.2
  have htop : ∀ q, InTopo q → HeldMem σ H q := fun q hq ↦ .inl (hX q (stat_image (.inl ⟨(topologyLabel, 24), by decide +kernel, hq⟩))).1
  -- the witness's columns are in the blocks that hold it
  obtain ⟨wbl, hwo, ⟨wbh, hwh, hws'⟩, hwl, hwf⟩ := witness_blocks h
  have hws := fun V w ↦ hwf V (rt.withBudget Sl) (S + segRunFrame) w
  have hk : Kraken.label! executeOnceLabel = Host.addrOf k := hpl.label (j := 0) rfl
  have seed := seed_run_at hpl h hsp hv hl.once hl.loop hl.seg hP hlive hvec hwl hws hf.frame hnm ⟨fun st h ↦ hcs st (hca st h), fun hu hc ↦ hset.topo (Bool.eq_false_iff.2 fun e ↦ (ExecVocab.topoIf_set h'.shared.1 e).elim fun _ ht ↦ not_topoCold ht hc) hu, hset.pool⟩ hcs hst
    ⟨s1, s2, s3, s4, s5, roomS, roomS, topo, pool, ⟨hdk.withBudget.topology, hdk.withBudget.pool⟩, roomD, by omega, hR.2.1 (Sc + SegRun.workerFrame) (by omega) h2, lone, once_claim hcode (by omega) hca⟩ hX (fun q hq ↦ own_image hs.image.loader.scratch hq) hI (once_format hcode lone hroom) (once_errNew hcode lone hroom) (lone.tls.up (by omega))
    (once_lib hcode lone hdk.bcmp hroom) hl.errno (fun w _ h2 ↦ envLookup_call henv (entry_of_shared h2 hsp hv hl.once ProverAsm.Model.End.Repr.callRepr_laws ProverAsm.Model.End.Repr.callRepr_name).1 h2 hs.image hl.fixed loaded.key) (fun q hq hf ↦ hl.fixed q hf (h.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩)))
  rw [← hk] at seed
  refine (ProverX64V3Clmul.DispKit.eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) seed).mono fun st ⟨hst, hrun⟩ ↦ ?_
  rcases hst with hst | ⟨w, T, r, t, Hq, hout, hT, b1, hbk, h2', hlv, hlb, hc⟩
  · exact .inl hst
  have hpc : st.pc = Kraken.label! segRunLabel := by
    obtain ⟨_, _, _, -, -, -, ⟨h, -⟩, -⟩ := hc
    exact h
  -- the arguments, the return address and `TABLES`
  have hargs : SeedArgsAt (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) st.data ∧ retOf st.data = Host.addrOf (k + 1230) := by
    obtain ⟨_, _, _, hd, -, -, ⟨-, h⟩, -⟩ := hc
    exact ⟨⟨hd.rsp, hd.rdi, hd.rsi, hd.rdx, hd.rcx, hd.r8⟩, h⟩
  have htab := tables_from b1 h.shared.1.2 (h.tabled hb) hb
  have est : st = ⟨st.data, Kraken.label! segRunLabel⟩ := by rw [← hpc]
  obtain ⟨c, ⟨hcall, hc0, hσ, hE, hpool, ⟨pb, R', hK, hn, hsub, hpb⟩, hwide⟩, hthr⟩ := back_seg_fault_named (tb := tb) (cell := tb + addrOf workerIdDtpoffLabel) (off := off) (σs := σ0) (ms := m0) (w0 := m0.dmem) (tp := tp) (Way := Way) (@hbind) (Block := Block) hpl h' hsp hv hl.once hP hl.labs hf hout htop (fun _ ↦ hT) h2' hlv hlb b1 hc (lone.free.up (by omega)) lone.free (by omega) hkr hkm
    (X := fun c d ↦ RunCall (rt.withBudget Sl) tb off S ks x program m c ∧ c.m0 = d ∧ c.σ0 = r ∧ (∃ W, c.E = topoEnv W) ∧ SegRun.Top.PoolCall c (tb + addrOf workerIdDtpoffLabel) off 0 ∧
      KitAt (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) wbl c ∧ WideCall (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) wbl tb off c) (fun R H1 r1 bl t k1 k2 k3 kt k4 k5 e1 ⟨pb, e2, k6⟩ ↦ by
      have hsame := eoReadsOf_same (c := callOf (rt.withBudget Sl) (S + segRunFrame) σ program m)
        (c' := onceCall (callVocab tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m0.dmem σ H m h.histPre w) (rt.withBudget Sl) (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) (wb := wbl) (pb := pb) rfl rfl hbk
      obtain ⟨c, ⟨a1, a2, a3, a4, ⟨R', a5, a6, a7⟩, a8, a9, a11⟩, a10⟩ :=
        seg_call_fault_named (@hbind) hps hc2 hx loaded hsp hv hRC hdk h1 h2 h3 (@hway) k1 k2 k3 kt (fun q hq ↦ entryWr_heap h hq) k4 k5 (est ▸ hrun)
      refine ⟨c, ⟨a1, a2, a3.trans e1, a8, a9, ⟨pb, R', a5, a6, fun q hq ↦ ?_, fun b hb ↦ ?_⟩, pb, fun b hb ↦ ?_, fun P hP ↦ ?_⟩, a10⟩
      · have hq := a7 q hq
        rw [e2] at hq
        exact cast (congrFun hsame q) hq
      · rw [a3, a4]
        exact k6 b hb
      · rw [a3, a4]
        exact k6 b hb
      · have hs := a11 (DispatchWr σ tb P m.dmem c.threads) fun q hq ↦ h.held q (.inl (dispatchWr_shared hs.image.loader.scratch h.shared.1.1 hP hq))
        rw [e2] at hs
        exact cast (congrArg (fun R ↦ SegRunPre (fixedKit R rowsHeld) (topoEnv (DispatchWr σ tb P m.dmem c.threads)) c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) hsame) hs)
  refine .inr ⟨c, ⟨⟨hcall, by rw [hc0]; exact hargs.1, by rw [hc0]; exact hargs.2, by rw [hc0, hσ]; exact htab, hE, hpool, ⟨wbh, hwh, pb, R', hK, hn, fun q hq ↦ eoReadsOf_mono hws' (hsub q hq), hpb⟩, wbl, ⟨wbh, hwh, hws'⟩, hwide⟩, fun ho ↦ hwo ho ▸ hwide⟩, ?_, hthr⟩
  exact est.trans (by rw [hc0, hcall.k]; exact congrArg (fun p : Int64 ↦ (⟨st.data, p⟩ : MachineState)) (hps.label (l := segRunLabel) (j := 0) rfl))

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_fault_named
