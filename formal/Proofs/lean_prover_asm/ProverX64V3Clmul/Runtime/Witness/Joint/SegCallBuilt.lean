import ProverX64V3Clmul.Runtime.Witness.Joint.At1216
import ProverX64V3Clmul.Runtime.Witness.Joint.SegOut
import ProverX64V3Clmul.Execute.ExecOnce.SeedAtRun
import ProverX64V3Clmul.Execute.ExecOnce.SegCutsAtRun
import ProverX64V3Clmul.Runtime.OnRun
import ProverX64V3Clmul.Runtime.TraceBack
import ProverX64V3Clmul.Execute.ExecOnce.CallsFrom
import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
import ProverAsm.Heavy

/-!
# The calls of `segments::run` and of `walk::<Mem>`, from the built state of `execute_once`

`seg_call_built`: from a call of `execute_once` with its precondition, in the run of `cpu::prove`, for a program of one instruction: the state past the last allocation
(`at1216_built`, built), and an execution from it to the call of the interpreter (`segments::run` if the flag `seg` in the state's register is set, else `walk::<Mem>`), where its precondition and the facts on the pool hold (`EndAtOf`). No stop is on this way. `seg_call_low`: and where the heap ends there.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.End.Repr
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Execute (Cell Compiled planNew WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.DispKit
open ProverAsm.Statement (Input ValidInput)
open LeanVM.Parameters (E)

/-- The walk's start at the plan with no hint and no stream is the model's. -/
theorem callState_nil [Host] {c : ProverX64V3Clmul.Execute.ExecOnce.Call} {cp : Compiled} {wit : List (String × List (List E))} {g : Nat → BitVec 64} {Es : List ProverAsm.Statement.TranscriptTier.Region} {F : DataMem → Prop}
    {ph : Nat → PlanJob.PartHdr} {pn : Nat → Nat → BitVec 64} {hp : BitVec 64} {mf : Nat} {v0 v1 : E} :
    callState (planPCx c cp.prog.size cp.hints wit g Es F ph pn hp) mf cp.prog.size v0 v1 = seedState cp wit mf v0 v1 := by
  have hm : modelAt (planPCx c cp.prog.size cp.hints wit g Es F ph pn hp) (planPCx c cp.prog.size cp.hints wit g Es F ph pn hp).T = planFold cp wit := modelAt_plan rfl rfl
  unfold callState seedState ProverX64V3Clmul.Execute.ExecOnce.startRun
  rw [hm]
  rfl

/-- `GPow::new`'s read-only constants, from the image's regions at the entry. -/
theorem hintRo_image [Host] {c : ProverX64V3Clmul.Execute.ExecOnce.Call} (hro : EntryRo c) (hI : SegRunImage c.m0.dmem)
    (hte : Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8) : HintRo c (· = c.m0.dmem) := by
  have mem : ∀ r ∈ WalkMem.constRegs, r ∈ segRunImageRegions := fun r hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
  exact {
    look := fun l hl ↦ ⟨hro.area _ (mem _ (List.mem_append_left _ (List.mem_map_of_mem hl))), (hI.lookups l hl).2⟩
    frob := hro.area _ (mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    errno := ⟨hro.area (Hints.errnoSlot, 8) (mem _ (List.mem_append_right _ (by simp))), hte⟩
    bytes := fun d hd ↦ hd ▸ ⟨fun l hl ↦ (hI.lookups l hl).1, hI.frob⟩ }

variable [CallShape] [Host] {tb : BitVec 64} {B off S S0 k ks ke T ρ : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 σ : RtState}
  {H0 H : BitVec 64 → Prop} {m0 m : MachineData} {rt rt0 : Runtime}

/-- **The interpreter's call from the built state**, for each flag `seg`: the walk past 1216 reads the flag in a register only. `t` is the execution: at `0` the state past the last allocation. The
runtime `rt` is any that has the heap of the built state (`hw`), and whose states `rt0` has too: no call of the library is on this way. -/
theorem seg_call_built_of (hw : ∀ σ d, HeapInv σ d 0x10300BD0 → rt.Inv σ d) (hr : ∀ σ d, rt.Inv σ d → rt0.Inv σ d) (hpl : NativeRustcX64.Placed ExecuteExecuteOnce.code k) (hks : NativeRustcX64.Placed SegmentsRun.code ks) (hke : NativeRustcX64.Placed ExecuteMem.code ke)
    (hnl : ∀ a, ¬ Host.library.entry a) (htp : Host.tp = ProverAsm.Runtime.LibcWitness.modelTp)
    (hs : PublishStart rt0 tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ H
      x program bl true m)
    (hi : HeapInv σ m.dmem Cells1216.bump0) (hbase : 0x20000000 + 2896 ≤ (rspOf m).toNat) (hT : TopologyAt T m.dmem)
    (h1 : program.decoded.prog.length = 1) (h2 : program.decoded.hints = []) (h3 : program.decoded.witness = []) (h4 : program.decoded.mainFrame = 0) (seg : Bool) :
    ∃ (wb : List HeapBlock) (t : Nat → MachineState) (j : Nat) (r : RtState) (tab : Option Hints.GPowHdr), Trace t ∧ (t 0).pc = Host.addrOf (k + 1216) ∧ (t 0).data.fsBase = Host.tp ∧
      EndAtOf rt (callOf rt (S + segRunFrame) σ program m) wb
        (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
        (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
        (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m0.dmem σ H m (· ∈ onceBuf m)) S T r tab (t j).data R bl ∧
          TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams (t j).data ∧
          ∃ H1, (publishVocab tb off σ0 m0 m0.dmem).Sh.At r (t j).data.dmem H1 ∧ ∀ q, HeldMem r H1 q → ¬ scratchRet (t j).data (S + segRunFrame) q ∧ ¬ WalkMem.WalkW (t j).data bl q)
        S T k ke ks seg r tab (t j) ∧
      (seg = true → ∀ q, ¬ σ.own q → ¬ InRange (rspOf m - 2896#64) 2896 q → (t j).data.dmem.get? q = m.dmem.get? q) := by
  have hl := loaded.image
  have h' : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr rt0 (S + segRunFrame + frameSize) σ H x program bl true m :=
    { h with rt := ⟨h.rt.1, hr _ _ h.rt.2.1, h.rt.2.2⟩ }
  obtain ⟨hI, hX⟩ := call_image hs hl h'
  have hmf : program.decoded.mainFrame < ProverAsm.Model.Hints.maxCells := by rw [h4]; decide
  -- a live block has no byte of the call's stack and of the lanes' `Vec`
  have live : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m (S + segRunFrame + frameSize) q ∨ InRange (reg m .r9) 24 q) := fun b hb q hq hx ↦
    h.notSrc q hx (h.run.1.live b hb q hq)
  have hlive := stackOff_of_bytes h.rt fun q hq b hb hx ↦ live b hb q hx (.inl hq)
  have hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24 := fun b hb ↦ by
    obtain ⟨-, hn, -, -, hb0, -⟩ := h.rt.2.2.1.2.2 b hb
    exact Fragment.apart_of_disjoint hb0 (by decide) hn (h.objs (reg m .r9, 24) (by simp [onceWr])).2.1 fun q hq hs ↦ live b hb q hq (.inr hs)
  obtain ⟨wb, hwit, hwl⟩ := h.witness
  have hprog := h.prog
  have hrt := h.rt
  have h : ExecuteOncePre (onceVocab tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m0.dmem).whole (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr
      rt (S + segRunFrame + frameSize) σ H x program bl true m := h
  have hp := h.preVocab hX
  let V := callVocab tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m0.dmem σ H m h.histPre m.dmem
  have hq : ExecuteOncePre V (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr rt (S + segRunFrame + frameSize) σ (HeldMem σ H) x program bl true m :=
    hp.change (V' := V) (e := m.dmem) ⟨hp.shared.1.1, fun _ _ ↦ rfl, hp.shared.1.2.2⟩ (fun _ ↦ rfl) fun _ _ ↦ rfl
  let c := onceCall V rt (S + segRunFrame) σ (HeldMem σ H) program m
  have he : Entry c := (entry_of_shared hq hsp hv hl.once callRepr_laws callRepr_name).1
  obtain ⟨hk, lq, ops, hS⟩ := entrySeg_blocks hq hsp hv hl.once hl.loop hl.seg callRepr_laws hlive hvec
    (fun b hb ↦ ⟨mem_view.2 ⟨(hwl b hb).1, fun hm ↦ (hwl b hb).2.1 ((heldMem_held hrt.2.2.1 (hwl b hb).1).1 hm)⟩, (hwl b hb).2.2⟩)
    (witSrc_in (c := c) (fun b hb ↦ (hrt.2.2.1.2.2 b (hwl b hb).1).2.2.2.2.2) fun d' hd' ↦ hwit d' hd')
  obtain ⟨-, hlab, -⟩ := hl.site V rt (S + segRunFrame) σ (HeldMem σ H) x program bl true m hq hI
  -- the state past the last allocation
  have s1 : (program.decoded.compiled program.decoded.hints).prog.size = 1 := by
    show program.decoded.prog.length = 1
    exact h1
  have s2 : (program.decoded.compiled program.decoded.hints).hints = [] := h2
  have hF : c.fr.base.toNat = (rspOf m).toNat - 2896 := he.ok.rsp_toNat.2.2.2
  obtain ⟨G, F, ph, pn, hpp, lp, lq', st, hDs, hAt, hst, hkeep⟩ := at1216_built (k := k) (rt := rt) (Sh := V.Sh) (r := σ) (H := HeldMem σ H) he hlab hS.loop (hintRo_image hS.ro hS.image hl.errno)
    (by show program.decoded.witness.map (·.1) = []; rw [h3]; rfl) (by omega) hw rfl rfl hq.shared.1 hi hrt.2.2.1 hrt.2.2.2.2.1 s1 s2 program.decoded.witness x.input.word0 x.input.word1 seg
  have hS' : EntrySeg c (program.decoded.compiled program.decoded.hints) program.decoded.witness wb hk lq' ops := { hS with
    hints := fun j hj ↦ absurd hj (by rw [s2]; exact Nat.not_lt_zero _) }
  obtain ⟨hwf, hEn⟩ := hsp.plan hv program.decoded.witness
  obtain ⟨t, ht, h0⟩ := trace_exists (fun _ h ↦ absurd h (hnl _)) st
  have e4 : c.mf = 0 := h4
  have hc : ∃ j, AtCalls k c (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog x.input.word0 x.input.word1 seg (t j) ∧
      (seg = true → ∀ q, ¬ InRange (rspOf m - 2896#64) 8 q → (t j).data.dmem.get? q = st.data.dmem.get? q) := by
    cases seg with
    | true =>
      obtain ⟨j, -, a1, a2, ⟨σ', bl', a3, ak, a4, a7, a8, a9, a5⟩, a10⟩ := (to_segRun_out (pr := x.prog) (v0 := x.input.word0) (v1 := x.input.word1) hpl hS' hDs (by rw [s2]; exact fun _ h ↦ by cases h) hwf
        (hEn.insMatch _) (by rw [s1, s2]; decide) (by decide) (by rw [s1]; decide) (by rw [s1]; decide) (by rw [s1]; decide) (by rw [s2]; decide) hAt).along_trace ht (by rw [h0, hst, htp]) h0
      rw [callState_nil] at a5
      exact ⟨j, ⟨_, _, σ', bl', a2, a3, ak, a4, a7, ⟨hk, hS.vec, a8⟩, a1, fun g1 g2 g3 ↦ by
        rw [e4]
        exact a5 g1 g2 g3, a9⟩, fun _ ↦ a10⟩
    | false =>
      obtain ⟨j, -, a1, a2, a6, σ', bl', a3, ak, a4, a7, a8, a9, a5⟩ := (to_walkMem (pr := x.prog) (v0 := x.input.word0) (v1 := x.input.word1) hpl hS' hDs hwf
        (hEn.insMatch _) (by rw [s1, s2]; decide) (by decide) (by rw [s1]; decide) (by rw [s1]; decide) (by rw [s1]; decide) (by rw [s2]; decide) hAt).along_trace ht (by rw [h0, hst, htp]) h0
      rw [callState_nil] at a5
      exact ⟨j, ⟨_, _, σ', bl', a2, a3, ak, a4, a7, ⟨hk, hS.vec, a8⟩, a1, a6, fun g1 g2 g3 ↦ by
        rw [e4]
        exact a5 g1 g2 g3, a9⟩, nofun⟩
  obtain ⟨j, hc, hout⟩ := hc
  obtain ⟨himg, -⟩ := hl.site V rt (S + segRunFrame) σ (HeldMem σ H) x program bl true m hq hI
  obtain ⟨r, tab, Hq, b1, b2⟩ := calls_real (m2 := m) (W := HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0) hT (topoRo_of hq hl.seg fun _ h ↦ h) hl.seg.got
    (fun q hq ↦ entryWr_heap h hq) hlive he hI (fun q hq ↦ (himg.fixed q hq).1)
    (fun q hq hf ↦ hl.fixed q hf (h.run.2 q (.inr ⟨(reg m .r9, 24), by simp [onceWr], hq⟩))) hc
  obtain ⟨d0, pb, bl1, hd0, hpb, hcb, hcall⟩ := b2
  obtain ⟨hk', -, g, P, st0, B0, Fo, rest, n1, n2, n3, -, -, hd, hrt', hb, hbl, -, -, -⟩ := id hcb
  subst hbl
  -- the shared memory at the call
  obtain ⟨⟨H1, k1, -, -, k4⟩, -, -⟩ := b1
  have hheld : ∀ q, HeldMem r H1 q → Hq q := fun q hq ↦ (k4.held q).2 (.inl hq)
  have hoff : ∀ q, HeldMem r H1 q → ¬ scratchRet (t j).data (S + segRunFrame) q ∧ ¬ WalkMem.WalkW (t j).data (Fo ++ hk'.block _) q := fun q hq ↦ ⟨fun hx ↦
    he.ok.not_scratchRet_of_heapish (hrt'.own q (.inr (.inl (.inl (hheld q hq))))) (he.ok.scratch_sub hd.rsp hx),
    fun hx ↦ (wOwn_call he hS.live hrt' hd hb q hx).1 (.inr (.inl (.inl (hheld q hq))))⟩
  refine ⟨wb, t, j, r, tab, ht, ?_, by rw [h0, hst, htp], endAtOf_of (c := callOf rt (S + segRunFrame) σ program m) (c' := c) hks hke rfl rfl rfl rfl (show NoWrap c.fr.base (frameSize + 8) from frame_noWrap he)
    ⟨d0, pb, _, hd0, hpb, hcb, ?_⟩, fun hs q h1 h2 ↦ (hout hs q fun h ↦ h2 (Nat.lt_of_lt_of_le h (by decide))).trans (hkeep q h1 h2)⟩
  rotate_left
  · cases seg with
    | false => exact hcall
    | true => exact ⟨hcall.1, hcall.2.1, hcall.2.2.1, hcall.2.2.2 (.of_sums (callRepr_bare hprog) (hsp.sums hv)), H1, k1, hoff⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hA⟩ := hAt
  rw [h0]
  exact hA.pc

/-- The same for the witness's runtime. -/
theorem seg_call_built (hpl : NativeRustcX64.Placed ExecuteExecuteOnce.code k) (hks : NativeRustcX64.Placed SegmentsRun.code ks) (hke : NativeRustcX64.Placed ExecuteMem.code ke)
    (hnl : ∀ a, ¬ Host.library.entry a) (htp : Host.tp = ProverAsm.Runtime.LibcWitness.modelTp)
    (hs : PublishStart ((wrt B).withBudget B) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr ((wrt B).withBudget B) (S + segRunFrame + frameSize) σ H
      x program bl true m)
    (hi : HeapInv σ m.dmem Cells1216.bump0) (hbase : 0x20000000 + 2896 ≤ (rspOf m).toNat) (hT : TopologyAt T m.dmem)
    (h1 : program.decoded.prog.length = 1) (h2 : program.decoded.hints = []) (h3 : program.decoded.witness = []) (h4 : program.decoded.mainFrame = 0) (seg : Bool) :
    ∃ (wb : List HeapBlock) (t : Nat → MachineState) (j : Nat) (r : RtState) (tab : Option Hints.GPowHdr), Trace t ∧ (t 0).pc = Host.addrOf (k + 1216) ∧ (t 0).data.fsBase = Host.tp ∧
      EndAtOf ((wrt B).withBudget B) (callOf ((wrt B).withBudget B) (S + segRunFrame) σ program m) wb
        (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
        (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
        (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m0.dmem σ H m (· ∈ onceBuf m)) S T r tab (t j).data R bl ∧
          TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams (t j).data ∧
          ∃ H1, (publishVocab tb off σ0 m0 m0.dmem).Sh.At r (t j).data.dmem H1 ∧ ∀ q, HeldMem r H1 q → ¬ scratchRet (t j).data (S + segRunFrame) q ∧ ¬ WalkMem.WalkW (t j).data bl q)
        S T k ke ks seg r tab (t j) := by
  obtain ⟨wb, t, j, r, tab, h1, h2, hb, h3, -⟩ := seg_call_built_of (rt := (wrt B).withBudget B) (fun _ _ h ↦ ⟨_, h⟩) (fun _ _ h ↦ h) hpl hks hke hnl htp hs loaded hsp hv h hi hbase hT h1 h2 h3 h4 seg
  exact ⟨wb, t, j, r, tab, h1, h2, hb, h3⟩

/-! ## The heap's place at the call -/

/-- **The witness's runtime, for the states whose heap ends at most at `B`.** No contract of an allocation holds for it: it is for a stretch of code that calls no library function. -/
def lowRt (S B : Nat) : Runtime :=
  { wrt S with
    Inv := fun σ d ↦ ∃ h ≤ B, HeapInv σ d h
    inv_frame := fun _ _ _ ⟨h, hb, hi⟩ he ↦ ⟨h, hb, hi.frame he⟩
    inv_rec := fun σ d ⟨h, _, hi⟩ ↦ (wrt S).inv_rec σ d ⟨h, hi⟩
    inv_tls := fun σ σ' d ⟨h, _, hi⟩ ⟨h', _, hi'⟩ ↦ (wrt S).inv_tls σ σ' d ⟨h, hi⟩ ⟨h', hi'⟩ }

/-- **The call of `segments::run` from the built state**, and where the heap ends there: at most where it ended in the built state. -/
theorem seg_call_low (hpl : NativeRustcX64.Placed ExecuteExecuteOnce.code k) (hks : NativeRustcX64.Placed SegmentsRun.code ks) (hke : NativeRustcX64.Placed ExecuteMem.code ke)
    (hnl : ∀ a, ¬ Host.library.entry a) (htp : Host.tp = ProverAsm.Runtime.LibcWitness.modelTp)
    (hs : PublishStart ((wrt B).withBudget B) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (h : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 callRepr ((wrt B).withBudget B) (S + segRunFrame + frameSize) σ H
      x program bl true m)
    (hi : HeapInv σ m.dmem Cells1216.bump0) (hbase : 0x20000000 + 2896 ≤ (rspOf m).toNat) (hT : TopologyAt T m.dmem)
    (h1 : program.decoded.prog.length = 1) (h2 : program.decoded.hints = []) (h3 : program.decoded.witness = []) (h4 : program.decoded.mainFrame = 0) :
    ∃ (wb : List HeapBlock) (t : Nat → MachineState) (j : Nat) (r : RtState) (tab : Option Hints.GPowHdr), Trace t ∧ (t 0).pc = Host.addrOf (k + 1216) ∧ (t 0).data.fsBase = Host.tp ∧
      EndAtOf ((wrt B).withBudget B) (callOf ((wrt B).withBudget B) (S + segRunFrame) σ program m) wb
        (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
        (HeapByte (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0)
        (fun R bl ↦ CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m0.dmem σ H m (· ∈ onceBuf m)) S T r tab (t j).data R bl ∧
          TightAt R (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1.streams (t j).data ∧
          ∃ H1, (publishVocab tb off σ0 m0 m0.dmem).Sh.At r (t j).data.dmem H1 ∧ ∀ q, HeldMem r H1 q → ¬ scratchRet (t j).data (S + segRunFrame) q ∧ ¬ WalkMem.WalkW (t j).data bl q)
        S T k ke ks true r tab (t j) ∧ (∃ hb ≤ 0x10300BD0, HeapInv r (t j).data.dmem hb) ∧
      (rspOf (t j).data).toNat ≤ (rspOf m).toNat ∧ ∀ q, ¬ σ.own q → ¬ InRange (rspOf m - 2896#64) 2896 q → (t j).data.dmem.get? q = m.dmem.get? q := by
  have hl : ∀ σ d, (lowRt B 0x10300BD0).Inv σ d → ((wrt B).withBudget B).Inv σ d := fun _ _ ⟨h, _, hi⟩ ↦ ⟨h, hi⟩
  obtain ⟨wb, t, j, r, tab, ht, h0, hbt, ⟨a1, a2, pb, bl1, a3, a4, a5, a6, a7⟩, a8⟩ := seg_call_built_of (rt := lowRt B 0x10300BD0) (fun _ _ h ↦ ⟨_, Nat.le_refl _, h⟩) hl hpl hks hke hnl htp hs loaded hsp hv
    { h with rt := ⟨h.rt.1, ⟨_, by decide, hi⟩, h.rt.2.2⟩ } hi hbase hT h1 h2 h3 h4 true
  obtain ⟨hb, hle, hH⟩ := (a6 (fun _ ↦ False) fun _ h ↦ h.elim).rt.2.1
  refine ⟨wb, t, j, r, tab, ht, h0, hbt, ⟨a1, a2, pb, bl1, a3, a4, a5, fun W hW ↦ { a6 W hW with rt := ⟨(a6 W hW).rt.1, hl _ _ (a6 W hW).rt.2.1, (a6 W hW).rt.2.2⟩ }, a7⟩, ⟨hb, hle, hH⟩, ?_, a8 rfl⟩
  rw [a1.1]
  show (rspOf m - 2896#64).toNat ≤ _
  bv_omega

#guard_axioms seg_call_built
#guard_axioms seg_call_low

end ProverX64V3Clmul.Runtime.Witness.Joint
