module

public import ProverAsm.Contract.Prove.DispatchShared
public import ProverAsm.Contract.Prove.PublishToExecution
public import ProverX64V3Clmul.Execute.ExecOnce.ImageOnce
public import ProverX64V3Clmul.Execute.ExecOnce.OnceEnd
import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OncePost
import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
import ProverAsm.Heavy

/-!
# `execute_once` to the interpreter's call, from what `cpu::prove`'s run has at the call (x86-64)

`seed_closed` asks four facts of the call that `ExecuteOncePre` does not name. Here they are the run's, or no premises:

- `ExecuteOncePre.pool`: memory shows a pool;
- `ExecuteOncePre.tabled`: `isa::g_pow`'s `TABLES` are built, if they are at `cpu::prove`'s entry;
- `ExecuteOncePre.witness`: some live blocks with no shared byte, none of them the lanes' buffer, hold the witness;
- `EndAtOf`: `EndAt` where the interpreter reads the witness in given blocks; `endAtOf_elems`: with the elements' own blocks it is `EndAt`;
- `seed_end_of`, `seed_blocks`: the run to the interpreter's call for any blocks that hold the witness and for any buffer of the lanes' `Vec`;
- **`seed_at_run`**: the same with no premise on the witness's blocks, the lanes' `Vec`, the pool or `TABLES` at the call. It is for each call of `execute_once`, with segments
  or not;
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr callRepr_laws callRepr_name)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Layout (TablesBuilt)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput SliceAt)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (Plan WalkState planNew maxCells Compiled)
open ProverAsm.Model.End (HeapBlock ProgramRepr shimRepr_name elemsBlocks elemBlocks programBlocks)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkMemPre)
open ProverX64V3Clmul.Shim (WitnessIn)
open LeanVM.Parameters (E)

/-! ## What the call has -/

public section

section
variable [Host] {V : ExecVocab} {tb cell : BitVec 64} {off : Nat} {σs σ0 σ : RtState} {ms m0 m : MachineData} {w : DataMem} {Z H : BitVec 64 → Prop} {PR : ProgramRepr}
  {rt : Runtime} {S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}

/-- **Memory shows a pool at the call**, set up or not. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.pool
    (h : ExecuteOncePre ((readyVocab tb cell off σs ms).tabled w).whole Z σ0 m0 PR rt S σ H x program bl seg m) : ∃ P : PoolSt, P.At σ tb cell off m.dmem := by
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h.shared.1.1
  exact hv.ready.poolSt.imp fun _ h ↦ h.1

/-- **`TABLES` are built at the call**, if they are in `w`, the memory at `cpu::prove`'s entry. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.tabled
    (h : ExecuteOncePre ((readyVocab tb cell off σs ms).tabled w).whole Z σ0 m0 PR rt S σ H x program bl seg m) (hb : TablesBuilt w) :
    ProverAsm.Runtime.WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0 := by
  have ha : (readyVocab tb cell off σs ms).Sh.At σ m.dmem H := h.shared.1.1
  have hk : TablesKept w σ m.dmem H := h.shared.1.2
  have hw : wordOf m.dmem (addrOf gPowTablesLabel + 48#64) 4 = 0 := hk.built hb
  refine ⟨fun i hi ↦ ?_, hw⟩
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
  have hq : InRange (addrOf gPowTablesLabel) 56 (addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i)) := inRange_offset (by omega)
  exact ((readyVocab tb cell off σs ms).Sh.off ha _ (tables_shared ha hq)).1

/-- **The witness at the call** is in blocks that are live, have no shared byte, and are none of the lanes' buffer. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.witness (h : ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg m) :
    ∃ wb : List HeapBlock, WitnessIn PR m.dmem (reg m .rdx).toNat program.decoded.witness wb ∧ ∀ b ∈ wb, b ∈ σ.live ∧ ¬ Meets H b ∧ b ∉ onceBuf m := by
  obtain ⟨-, wb, hw, hb⟩ := h.inputs
  refine ⟨wb, hw, fun b hm ↦ ⟨(hb b hm).1, (hb b hm).2.1, fun hx ↦ ?_⟩⟩
  have h0 := (h.rt.2.2.1.2.2 b (hb b hm).1).2.2.2.2.1
  exact ((hb b hm).2.2 0 h0).2 ⟨b, List.mem_append_right _ hx, inRange_offset h0⟩

end

end

/-! ## The interpreter's call, the witness in given blocks -/

@[expose] public section

/-- **At the interpreter's call** of the caller's call `c`, the witness in the blocks `wb`: `EndAt` with the reads `eoReadsOf c wb pb`. -/
def EndAtOf [Host] (rt : Runtime) (c : Call) (wb : List Region) (plan : Plan) (pr : LeanVM.Semantics.LeanIsaProgram)
    (s : WalkState ProverAsm.Model.Hints.GPow) (W : BitVec 64 → Prop) (D : (BitVec 64 → Prop) → List Region → Prop) (S T k ke ks : Nat) (seg : Bool) (r : RtState)
    (t : Option Hints.GPowHdr) (st : MachineState) : Prop :=
  (rspOf st.data = c.fr.base ∧ reg st.data .rdi = c.fr.base + 216#64 ∧ reg st.data .rsi = c.fr.base + 600#64 ∧
    reg st.data .rdx = c.fr.base + 1496#64 ∧ reg st.data .rcx = c.fr.base + 808#64 ∧ reg st.data .r8 = c.vec) ∧
  NoWrap (reg st.data .rsi) 48 ∧ ∃ pb bl : List Region, (∀ b ∈ pb, b ∈ r.live ∧ b ∉ bl) ∧
    if seg then
      st.pc = Host.addrOf ks ∧ retOf st.data = Host.addrOf (k + 1230) ∧
        (∀ W' : BitVec 64 → Prop, (∀ q, W' q → W q) → SegRunPre (fixedKit (eoReadsOf c wb pb) rowsHeld) (topoEnv W') rt S r plan pr T s [] bl t st.data) ∧
        D (eoReadsOf c wb pb) bl
    else
      st.pc = Host.addrOf ke ∧ retOf st.data = Host.addrOf (k + 1250) ∧ reg st.data .r9 = c.fr.base + 88#64 ∧
        WalkMemPre (fixedKit (eoReadsOf c wb pb) rowsHeld) rt (S + 2448) r plan pr s [] .never bl t st.data

end

public section

section
variable [Host] {rt : Runtime} {c : Call} {wb : List Region} {plan : Plan} {pr : LeanVM.Semantics.LeanIsaProgram} {s : WalkState ProverAsm.Model.Hints.GPow}
  {W W' : BitVec 64 → Prop} {D : (BitVec 64 → Prop) → List Region → Prop} {S T k ke ks : Nat} {seg : Bool} {r : RtState} {t : Option Hints.GPowHdr} {st : MachineState}

/-- **With the elements' own blocks it is `EndAt`.** -/
theorem endAtOf_elems : EndAtOf rt c (elemsBlocks c.m0.dmem c.wit 0 c.n) plan pr s W D S T k ke ks seg r t st ↔ EndAt rt c plan pr s W D S T k ke ks seg r t st := .rfl

/-- `EndAtOf` for a smaller set of write sets. -/
theorem EndAtOf.mono (h : EndAtOf rt c wb plan pr s W D S T k ke ks seg r t st) (hW : ∀ q, W' q → W q) : EndAtOf rt c wb plan pr s W' D S T k ke ks seg r t st := by
  obtain ⟨h1, h2, pb, bl, h3, h4⟩ := h
  refine ⟨h1, h2, pb, bl, h3, ?_⟩
  cases seg with
  | true => exact ⟨h4.1, h4.2.1, fun V hV ↦ h4.2.2.1 V fun q hq ↦ hW q (hV q hq), h4.2.2.2⟩
  | false => exact h4

/-- `RealCall` in the caller's terms, the witness in the blocks `wb`. -/
theorem endAtOf_of [WalkMem.SitesLaw] {c' : Call} {cp : Compiled} {wit : List (String × List (List E))} {v0 v1 : E} {Hq : BitVec 64 → Prop} (hks : Placed SegmentsRun.code ks)
    (hke : Placed ExecuteMem.code ke) (hf : c'.fr.base = c.fr.base) (hve : c'.vec = c.vec) (hpr : c'.prog = c.prog)
    (hb : programBlocks c'.m0.dmem c'.prog = programBlocks c.m0.dmem c.prog) (hnw : NoWrap c.fr.base (frameSize + 8))
    (h : RealCall k c' cp wit wb pr v0 v1 rt S T W D seg r Hq t st) : EndAtOf rt c wb (planNew cp wit).1 pr (seedState cp wit c'.mf v0 v1) W D S T k ke ks seg r t st := by
  have ls : Kraken.label! segRunLabel = Host.addrOf ks := hks.label (j := 0) SegmentsRun.entry_at
  have le : Kraken.label! ExecuteMem.entryLabel = Host.addrOf ke := hke.label (j := 0) ExecuteMem.entry_at
  obtain ⟨d0, pb, bl', hd, hpb, -, hc⟩ := h
  have e1 : rspOf st.data = c'.fr.base := hd.rsp
  have e2 : reg st.data .rdi = c'.fr.base + 216#64 := hd.rdi
  have e3 : reg st.data .rsi = c'.fr.base + 600#64 := hd.rsi
  have e4 : reg st.data .rdx = c'.fr.base + 1496#64 := hd.rdx
  have e5 : reg st.data .rcx = c'.fr.base + 808#64 := hd.rcx
  have er : eoReadsOf c' wb pb = eoReadsOf c wb pb := by
    funext q
    unfold eoReadsOf callerBlksOf
    rw [hb, hpr, hf]
  rw [hf] at e1 e2 e3 e4 e5
  rw [er, hf] at hc
  have e6 : NoWrap (reg st.data .rsi) 48 := by
    have hz : frameSize = 2896 := rfl
    rw [e3]
    unfold NoWrap at hnw ⊢
    rw [BitVec.toNat_add, show (600#64 : BitVec 64).toNat = 600 from rfl]
    omega
  refine ⟨⟨e1, e2, e3, e4, e5, hd.r8.trans hve⟩, e6, pb, bl', hpb, ?_⟩
  cases seg with
  | true => exact ⟨hc.1.1.trans ls, hc.1.2, hc.2⟩
  | false => exact ⟨hc.1.1.trans le, hc.1.2, hc.2.1, hc.2.2.1⟩

end

/-! ## The run -/

variable [Host] {rt : Runtime} {tb : BitVec 64} {off S0 S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 : List HeapBlock} {ρ : Nat} {σ0 : RtState}
  {H0 : BitVec 64 → Prop} {m0 : MachineData}

/-- **`seed_end` for a witness in the blocks `wb`** and for each buffer of the lanes' `Vec`. -/
theorem seed_end_of [CallShape] {cell : BitVec 64} {σs σ : RtState} {ms m : MachineData} {Z H : BitVec 64 → Prop} {n k ke ks St Sp Sd : Nat} {bl : List HeapBlock} {seg : Bool}
    {Stp Cs : MachineState → Prop} {wb : List Region} (hpl : Placed ExecuteExecuteOnce.code k) (hke : Placed ExecuteMem.code ke) (hks : Placed SegmentsRun.code ks)
    (h : ExecuteOncePre (onceVocab tb cell off σs ms m.dmem).whole Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0) (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24) (hwl : ∀ b ∈ wb, b ∈ σ.live ∧ ¬ Meets H b ∧ b ∉ onceBuf m)
    (hws : ∀ V w, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) →
      WitSrc wb w program.decoded.witness (witWe (onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })))
    (hmf : program.decoded.mainFrame < maxCells) (hnm : (program.decoded.witness.map (·.1)).Nodup)
    (hTa : ProverAsm.Runtime.WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0) (hset : PlanJob.StartStops ProverX64V3Clmul.Runtime.AllocAbort Stp rt tb off ms) (hcs : ∀ st, Cs st → Stp st) (hst : StopsOk Cs)
    (hD : PlanSite Cs rt (planCall tb cell off σs ms m.dmem rt (S + segRunFrame) σ H program m h.histPre) σ tb cell off St Sp Sd)
    (hX : ∀ q, ImgRw tb q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXO : ∀ q, OwnThread tb cell off q → ImgRw tb q) (hI : ImageHere proveImage n σ tb off m)
    (hfmt : ∀ Sh, TwiceFormatSpec (plainRt rt Sh) (S + segRunFrame))
    (hnew : ∀ Sh, ProverX64V3Clmul.Execute.SegWalk.ExecErrorNewAllocSpec (plainRt rt Sh) (S + segRunFrame)) (htls : TlsGetAddrSpec rt (S + segRunFrame) tb)
    (L : ∀ Sh, OnceLib (plainRt rt Sh) (S + segRunFrame)) (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8)
    (henv : ∀ w, SameOutside m.dmem w InTopo →
      ExecuteOncePre (callVocab tb cell off σs ms m.dmem σ H m h.histPre w) Z σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl seg { m with dmem := w } →
      EnvLookupP (onceCall (callVocab tb cell off σs ms m.dmem σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }))
    (hvi : ∀ q, InRange (reg m .r9) 24 q → ¬ InRegions proveImage.fixed q) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
      (GPowTablesAt r st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
        ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → st.data.dmem.get? q = m.dmem.get? q) ∧
      EndAtOf rt (callOf rt (S + segRunFrame) σ program m) wb (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
        x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
        (HeapByte Z σ0 m0) (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms m.dmem σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧ TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data) S T k ke ks seg r t st)
      ⟨m, Host.addrOf k⟩ := by
  have hnw := frame_noWrap (entry_of_shared h hsp hv hO callRepr_laws callRepr_name).1
  refine (seed_run hpl h hsp hv hO hCl hC callRepr_laws hlive hvec
    (fun b hb ↦ ⟨mem_view.2 ⟨(hwl b hb).1, fun hm ↦ (hwl b hb).2.1 ((heldMem_held h.rt.2.2.1 (hwl b hb).1).1 hm)⟩, (hwl b hb).2.2⟩) hws hmf hnm hset hcs hst hD hX hXO hI hfmt
    hnew htls L hte henv hvi).mono fun st a ↦ a.imp_right fun ⟨w, T, r, t, Hq, _, _, b1, hb, _, _, _, hc⟩ ↦ ⟨T, r, t, tables_same b1 hTa, ?_⟩
  exact endAtOf_of (c := callOf rt (S + segRunFrame) σ program m)
    (c' := onceCall (callVocab tb cell off σs ms m.dmem σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) hks hke rfl rfl rfl hb hnw hc

/-- **From a call of `execute_once` in the run of `cpu::prove` from `m0` to the interpreter's call**, or a stop, the witness's columns in the blocks `wb`. The premises are those of
`seed_closed`, but `hwl` and `hws` are on these blocks, and the lanes' `Vec` has any buffer. -/
theorem seed_blocks [CallShape] {wb : List Region} {Sl Sw Sc k ks ke : Nat} {seg : Bool} {Stp Cs : MachineState → Prop} (hpl : Placed ExecuteExecuteOnce.code k)
    (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (hcode : OnceCode)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hmf : program.decoded.mainFrame < maxCells)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : PlanJob.StartStops ProverX64V3Clmul.Runtime.AllocAbort Stp (rt.withBudget Sl) tb off m0)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData} {P : PoolSt}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl seg m)
    (hwl : ∀ b ∈ wb, b ∈ σ.live ∧ ¬ Meets H b ∧ b ∉ onceBuf m)
    (hws : ∀ V w, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) → WitSrc wb w program.decoded.witness
      (witWe (onceCall V (rt.withBudget Sl) (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })))
    (hTa : ProverAsm.Runtime.WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0) (hP : P.At σ tb (tb + addrOf workerIdDtpoffLabel) off m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
      (GPowTablesAt r st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
        ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → st.data.dmem.get? q = m.dmem.get? q) ∧
      EndAtOf (rt.withBudget Sl) (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) wb
        (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
        x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
        (DispatchWr σ tb P m.dmem T)
        (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧ TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data)
        S T k ke ks seg r t st) ⟨m, Host.addrOf k⟩ := by
  have hR := hRC.withBudget
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have e5 : (rt.withBudget Sl).budget = Sl := rfl
  have e6 : onceCallRoom = 1584 := rfl
  obtain ⟨-, -, -, -, -, hbc, -, -, -, -, -, -, -, -, -, -, topo, pool, -⟩ := id hR.1
  have drain := hR.2.1 (Sc + SegRun.workerFrame) (by omega) h2
  have lone := ProverX64V3Clmul.Execute.loneLib_of_contracts hRC hdk.bcmp
  have hl := loaded.image
  have hroom : (rt.withBudget Sl).budget + onceCallRoom ≤ S + segRunFrame := by omega
  have roomS : Sl ≤ Sl ∧ Sl + 8 ≤ S + segRunFrame := by omega
  have roomD : Sc + SegRun.workerFrame + drainFrame ≤ S + segRunFrame := by omega
  obtain ⟨hI, hX⟩ := call_image hs hl h
  have h : ExecuteOncePre (onceVocab tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem).whole (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr
      (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H x program bl seg m := { h with shared := ⟨tabled_start h.shared.1.1, h.shared.2⟩ }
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
  exact (seed_end_of hpl hke hks h hsp hv hl.once hl.loop hl.seg hlive hvec hwl hws hmf hnm hTa hset hcs hst
    ⟨s1, s2, s3, s4, s5, roomS, roomS, topo, pool, ⟨hdk.withBudget.topology, hdk.withBudget.pool⟩, roomD, by omega, drain, lone, once_claim hcode (by omega) hca⟩ hX
    (fun q hq ↦ own_image hs.image.loader.scratch hq) hI (once_format hcode lone hroom) (once_errNew hcode lone hroom) (lone.tls.up (by omega))
    (once_lib hcode lone hdk.bcmp hroom) hl.errno
    (fun w _ h2 ↦ envLookup_call henv (entry_of_shared h2 hsp hv hl.once callRepr_laws callRepr_name).1 h2 hs.image hl.fixed loaded.key)
    (fun q hq hf ↦ hl.fixed q hf (h.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩)))).mono fun st a ↦ a.imp_right fun ⟨T, r, t, ht, he⟩ ↦
      ⟨T, r, t, ht, he.mono fun q hq ↦ h.held q (.inl (dispatchWr_shared hs.image.loader.scratch h.shared.1.1 hP hq))⟩

/-- **`execute_once` to the interpreter's call, at each call in the run of `cpu::prove` from `m0`**, or a stop: `seed_closed` with no premise on the witness's blocks, the lanes'
`Vec`, the pool or `TABLES` at the call. `hb`: `start` built `TABLES`. The blocks `wb` hold the witness, are live and have no shared byte; the interpreter reads the witness in them. `P`: the
pool that memory shows. -/
theorem seed_at_run [CallShape] {Sl Sw Sc k ks ke : Nat} {seg : Bool} {Stp Cs : MachineState → Prop} (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks)
    (hke : Placed ExecuteMem.code ke) (hcode : OnceCode)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hb : TablesBuilt m0.dmem) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hmf : program.decoded.mainFrame < maxCells)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt Sl tb off) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : PlanJob.StartStops ProverX64V3Clmul.Runtime.AllocAbort Stp (rt.withBudget Sl) tb off m0)
    {σ : RtState} {H : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr (rt.withBudget Sl) (S + segRunFrame + frameSize) σ H
      x program bl seg m) :
    ∃ (wb : List HeapBlock) (P : PoolSt), WitnessIn callRepr m.dmem (reg m .rdx).toNat program.decoded.witness wb ∧
      (∀ b ∈ wb, b ∈ σ.live ∧ ¬ Meets H b ∧ b ∉ onceBuf m) ∧ P.At σ tb (tb + addrOf workerIdDtpoffLabel) off m.dmem ∧
      Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
        (GPowTablesAt r st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
          ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → st.data.dmem.get? q = m.dmem.get? q) ∧
        EndAtOf (rt.withBudget Sl) (callOf (rt.withBudget Sl) (S + segRunFrame) σ program m) wb
          (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
          x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
          (DispatchWr σ tb P m.dmem T)
          (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem σ H m (· ∈ onceBuf m)) S T r t st.data R bl ∧ TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams st.data)
          S T k ke ks seg r t st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨wb, hw, hwb⟩ := h.witness
  obtain ⟨P, hP⟩ := h.pool
  refine ⟨wb, P, hw, hwb, hP, seed_blocks hpl hks hke hcode hs loaded hsp hv hmf hRC hdk henv h1 h2 h3 hcs hca hst hset h hwb (fun V w keep ↦ ?_) (h.tabled hb) hP⟩
  exact witSrc_in (c := onceCall V (rt.withBudget Sl) (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w })
    (fun b hb ↦ (h.rt.2.2.1.2.2 b (hwb b hb).1).2.2.2.2.2) fun d' hd' ↦ hw d' fun b hb i hi ↦ (hd' b hb i hi).trans (keep _ fun hx ↦
      (hwb b hb).2.1 ((heldMem_held h.rt.2.2.1 (hwb b hb).1).1 ⟨_, hx, inRange_offset hi⟩))

end

#guard_axioms ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.pool
#guard_axioms ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.tabled
#guard_axioms ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.witness
#guard_axioms endAtOf_elems
#guard_axioms endAtOf_of
#guard_axioms seed_end_of
#guard_axioms seed_blocks
#guard_axioms seed_at_run

end ProverX64V3Clmul.Execute.ExecOnce
