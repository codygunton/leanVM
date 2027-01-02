module

public import ProverAsm.Layout.TableFill.Job
public import ProverAsm.Layout.FnSite.Fn
public import ProverAsm.Runtime.X64.LoneClaim
public import ProverAsm.Runtime.X64.CallRule

/-!
# `Table::fill` from `__tls_get_addr`'s return to its return

One proof for the five fills: `FnC` names what differs in the code around the dispatch, `EnvIn` the job's environment in the frame.

- `AtHead`: the function at `__tls_get_addr`'s return.
- `AtFin`: at the dispatch's end, before `IN_TASK`'s clear: every window of the height holds its column.
- `head_run`: from `AtHead` the function dispatches (`pool_run`), or its thread runs all tasks (`inl_run`), to `AtFin` or to a stop.
- `fin_run`: from `AtFin` to the return, with the postcondition.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.Runtime
open ProverAsm.Layout.FnSite (SiteC FnC Caller Way JByte FrW JobAt SiteEnd HeadEnd InlEnd ExitEnd inRange_split)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- **What the frame's top holds**: the saved registers and the return address of the call entered at `m0`. -/
structure TopSaved [Kraken.Labels] (C : FnC) (c : Call) (F : BitVec 64) (d : DataMem) : Prop where
  regs : ∀ p ∈ C.saved, BitVec.ofNat 64 (wordOf d (F + BitVec.ofNat 64 p.2) 8) = reg c.m0 p.1
  ret : Int64.ofBitVec (BitVec.ofNat 64 (wordOf d (F + BitVec.ofNat 64 (C.fsz - 8)) 8)) = retOf c.m0

/-- **The function at `__tls_get_addr`'s return**, the runtime at `σc`, the job's environment `y` in the frame at `F`. -/
structure AtHead [Host] (C : FnC) (k : Nat) (c : Call) (F : BitVec 64) (y : FillEnv) (σc : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + C.head)
  rsp : rspOf st.data = F
  rax : reg st.data .rax = c.tb
  df : st.data.df = false
  tasks : reg st.data C.nR = BitVec.ofNat 64 ((c.a.height + runRows - 1) / runRows)
  height : reg st.data C.hR = BitVec.ofNat 64 c.a.height
  envR : ∀ r ∈ C.envR.toList, reg st.data r = F + BitVec.ofNat 64 C.env
  lt : c.a.height < 2 ^ 64
  now : Now c σc c.sc.lines st.data.dmem
  it : WordAt st.data.dmem c.it 1 0
  env : EnvIn C.toSiteC c F y st.data.dmem
  filled : UsizeAt st.data.dmem (off c.ctx 96) c.n
  saved : TopSaved C c F st.data.dmem

/-- **The function after the head**, before the dispatch or the inline path: `IN_TASK` set, RBP its address. -/
structure AtTest [Host] (C : FnC) (c : Call) (F : BitVec 64) (y : FillEnv) (σc : RtState) (st : MachineState) :
    Prop where
  rsp : rspOf st.data = F
  rbp : reg st.data .rbp = c.it
  df : st.data.df = false
  tasks : reg st.data C.nR = BitVec.ofNat 64 ((c.a.height + runRows - 1) / runRows)
  height : reg st.data C.hR = BitVec.ofNat 64 c.a.height
  envR : ∀ r ∈ C.envR.toList, reg st.data r = F + BitVec.ofNat 64 C.env
  lt : c.a.height < 2 ^ 64
  now : Now c σc c.sc.lines st.data.dmem
  env : EnvIn C.toSiteC c F y st.data.dmem
  filled : UsizeAt st.data.dmem (off c.ctx 96) c.n
  saved : TopSaved C c F st.data.dmem

/-- **The frame at `F`** of a function entered at `m0` with `S` bytes of stack, `Sd` of them for a claim below the
frame. -/
structure FrameAt [Kraken.Labels] (C : FnC) (S Sd : Nat) (m0 : MachineData) (F : BitVec 64) : Prop where
  stack : StackOk m0 S
  low : (rspOf m0).toNat - S + (Sd + drainFrame + 8) ≤ F.toNat
  high : F.toNat + C.fsz ≤ (rspOf m0).toNat + 8
  align : F.toNat % 16 = 0

/-- **The function at the dispatch's end.** -/
structure AtFin [Host] (C : FnC) (k : Nat) (c : Call) (F : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + C.fin)
  rsp : rspOf st.data = F
  rbp : reg st.data .rbp = c.it
  df : st.data.df = false
  now : ∃ σ1 l1, Now c σ1 l1 st.data.dmem
  filled : UsizeAt st.data.dmem (off c.ctx 96) c.n
  saved : TopSaved C c F st.data.dmem
  cols : ∀ i (h : i < c.a.windows.length), c.a.windows[i].2 = c.a.height →
    KsAt st.data.dmem c.a.windows[i].1 ((c.kind.fill (c.a.ctx c.kind) c.a.out).getD i #[]).toList

/-- **The numbers of a function**, with `Sd` bytes of stack for a claim: its frame and its stack, its job's vtable, and the registers' slots off the
site's. -/
structure Fits (C : FnC) (c : Call) (Sd : Nat) : Prop where
  align : C.fsz % 16 = 0
  room : C.fsz + Sd + drainFrame ≤ c.S
  vt : (C.vt, C.tramp) ∈ tableFillVtables
  tramp : C.tramp = fillTrampoline c.kind
  slots : ∀ s ∈ C.frW, s.1 + s.2 + 56 ≤ C.fsz

end

public section

/-- **A claim that calls the C library's memory functions only is a run of the program**, from these functions' contracts, where the
C library's fixed bytes are in place at its start and off the claim's bytes. -/
theorem quiet_run [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} (hM : MemSpecs rt rt.budget) {P : MachineState → Prop} {st : MachineState}
    (h : Eventually (RunStepIn Host.exe rt.loose Rd Wr) P st) (hd : rt.DataOk (fun q ↦ Rd q ∨ Wr q) st.data.dmem) : Eventually (step1 Host.exe) P st := by
  replace h := run_data h hd
  clear hd
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    rcases h with h | h
    · exact .step _ _ (Kraken.Effects.AllAcc.all (NativeRustcX64.Sym.step1Acc_iff.mpr (step1In_writes h))) fun s1 hm => ih s1 hm.1
    · exact Eventually.bind (memCall_step1 hM h) fun s1 hm => ih s1 hm.1

section
variable [Kraken.Labels] {C : FnC} {c : Call} {F : BitVec 64} {d d' : DataMem}

/-- The frame's top is as it was when its bytes are. -/
theorem TopSaved.agree (h : TopSaved C c F d) (h56 : 56 ≤ C.fsz) (hm : ∀ q, InRange F C.fsz q → (d.get? q).isSome)
    (ha : ∀ i, C.fsz ≤ i + 56 → i < C.fsz → d'.get? (F + BitVec.ofNat 64 i) = d.get? (F + BitVec.ofNat 64 i)) : TopSaved C c F d' := by
  have key : ∀ o, C.fsz ≤ o + 56 → o + 8 ≤ C.fsz → wordOf d' (F + BitVec.ofNat 64 o) 8 = wordOf d (F + BitVec.ofNat 64 o) 8 := fun o h1 h2 ↦ by
    have hw : WordAt d (F + BitVec.ofNat 64 o) 8 (wordOf d (F + BitVec.ofNat 64 o) 8) := ⟨fun i hi ↦ by
      rw [add_ofNat_add]
      exact hm _ (inRange_ofLt (by omega)), rfl⟩
    exact (hw.of_agree fun i hi ↦ by rw [add_ofNat_add]; exact ha _ (by omega) (by omega)).2
  refine ⟨fun p hp ↦ ?_, by rw [key _ (by omega) (by omega)]; exact h.ret⟩
  rw [← h.regs p hp, key p.2 ?_ ?_] <;>
    · simp only [FnC.saved, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

end

namespace FrameAt
section
variable [Kraken.Labels] {C : FnC} {S Sd : Nat} {m0 : MachineData} {F q : BitVec 64} (h : FrameAt C S Sd m0 F)
include h

/-- The frame does not wrap around. -/
theorem top : F.toNat + C.fsz ≤ 2 ^ 64 := by
  have := h.high
  have := h.stack.2.1
  omega

/-- The call's stack, as numbers. -/
theorem stk_iff : scratchRet m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := by
  have h1 := h.stack.1
  have h2 := h.stack.2.1
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [ProverAsm.Runtime.Fragment.sub_toNat h1]; omega), ProverAsm.Runtime.Fragment.sub_toNat h1]
  omega

theorem frame_iff : InRange F C.fsz q ↔ F.toNat ≤ q.toNat ∧ q.toNat < F.toNat + C.fsz := Sym.inRange_iff h.top

theorem frame_stk (hq : InRange F C.fsz q) : scratchRet m0 S q := by
  have h1 := h.low
  have h2 := h.high
  have h3 := h.frame_iff.1 hq
  exact h.stk_iff.2 (by omega)

end
end FrameAt

section
variable [Host] {C : FnC} {c : Call} (he : Entry c) {Sd : Nat} (hN : Fits C c Sd)
include he hN

/-- The frame's place. -/
theorem frame_at (h8 : 8 ≤ C.fsz) : (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64).toNat = (rspOf c.m0).toNat + 8 - C.fsz := by
  have h1 := he.rtPre.1.1
  have h2 := he.rtPre.1.2.1
  have h3 := hN.room
  have e : (rspOf c.m0 - BitVec.ofNat 64 C.fsz).toNat = (rspOf c.m0).toNat - C.fsz := ProverAsm.Runtime.Fragment.sub_toNat (by omega)
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by rw [e]; omega), e]
  omega

/-- **The function's frame.** -/
theorem frameAt (h8 : 8 ≤ C.fsz) : FrameAt C c.S Sd c.m0 (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) := by
  have h1 := he.rtPre.1.1
  have h3 := hN.room
  have h4 := hN.align
  have h5 := he.align
  have e := frame_at he hN h8
  refine ⟨he.rtPre.1, ?_, ?_, ?_⟩ <;> rw [e] <;> omega

/-- **The function as a caller of its dispatch site**, with the pool ready. -/
theorem caller (hw : c.cold = none) (h8 : 8 ≤ C.fsz) : Caller C.toSiteC c.rt c.S Sd c.σ c.T c.pool c.wp c.cell c.sc []
    (Kraken.label! C.tramp) c.m0
    (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) := by
  have h1 := he.rtPre.1.1
  have h3 := hN.room
  have h4 := hN.align
  have h5 := he.align
  have hv := he.vts _ hN.vt
  have e := frame_at he hN h8
  refine ⟨he.ok hw hN.vt, fun q hq ↦ (he.src q (.inr (.inr (.inr (.inr (.inl ⟨_, hN.vt, hq⟩)))))).1.pool, hv,
      he.panicNw, ?_, ?_, ?_⟩ <;> rw [e] <;> omega

variable {k : Nat} (hC : C.Ok) (hp : Placed C.code k)
include hC hp

/-- **From the dispatch's end to the return**, with the postcondition. -/
theorem fin_run {st : MachineState} (A : AtFin C k c (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) st) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ FillPost c st.data) st := by
  have h56 := hC.size
  have H := frameAt he hN (by omega)
  obtain ⟨σ1, l1, N⟩ := A.now
  set F := rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64 with hF
  have hit : ∀ q, InRange c.it 1 q → InRegions c.ws q := fun q h ↦ ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
  have hself : InRange c.it 1 c.it := by unfold InRange; rw [BitVec.sub_self]; decide
  have hfi : ∀ q, InRange F C.fsz q → ¬ InRange c.it 1 q := fun q h h' ↦ (he.wsUse q (hit q h')).1.stack (H.frame_stk h)
  refine (ProverAsm.Layout.FnSite.exit_run hC hp A.pc A.rsp A.rbp A.df (fun i hi ↦ (N.stack he (H.frame_stk (inRange_ofLt hi))).1) H.top
    (N.mapped (he.wsUse _ (hit _ hself)).1) (ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by decide) fun i hi h ↦
      hfi _ h (inRange_ofLt hi))).mono fun st' X ↦ ?_
  have hs : SameOutside st.data.dmem st'.data.dmem (InRange c.it 1) := X.off
  refine ⟨X.pc.trans A.saved.ret, ?_, (N.write he X.kept hs fun q h ↦ .inr (hit q h)).post he X.df (fun r hr ↦ ?_) X.clear
    (usizeAt_agree A.filled fun i hi ↦ hs _ fun h ↦ filled_off he (inRange_ofLt hi) h)
    fun i hi hh ↦ ksAt_agree (A.cols i hi hh) fun j hj ↦ hs _ fun h ↦ (win_off he ⟨(c.a.windows[i].1, 8 * c.a.windows[i].2), List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩, ?_⟩).2 h⟩
  · rw [X.rsp, hF, BitVec.add_assoc, BitVec.add_comm (8#64), ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · have key : ∀ o, (r, o) ∈ C.saved → st'.data.regs.get64 r = c.m0.regs.get64 r := fun o ho ↦ (X.regs _ ho).trans (A.saved.regs _ ho)
    cases r <;> first | exact absurd hr (by decide) | exact key _ (by simp [FnC.saved]; rfl)
  · have hs : ((c.kind.fill (c.a.ctx c.kind) c.a.out).getD i #[]).size = c.a.windows[i].2 := by
      by_cases h0 : c.a.windows[i].2 = 0
      · have e : (c.a.out.getD i #[]).size = 0 := by simp [FillArgs.out, Array.getD_eq_getD_getElem?, hi, h0]
        rw [h0, ← e]
        cases c.kind <;> exact (ProverAsm.Contract.Layout.runs_inv _ _ _ _ _ _ i).1
      · rw [size_col hi h0, hh]
    refine inRange_ofLt ?_
    rw [Array.length_toList, hs] at hj
    exact hj

variable {F : BitVec 64} (hF : F = rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) {y : FillEnv} {σc : RtState}
include hF

omit hC hp in
/-- **The dispatch's premises at the site's start**, with `IN_TASK` set, the pool ready and two threads or more: the caller, the
way from the entry, and the job. -/
theorem pool_site (h56 : 56 ≤ C.fsz) (hs : C.toSiteC.Ok) (hw : c.cold = none)
    {Stp : MachineState → Prop} (hst : FillStop c.a.trace c.a.prog Stp)
    (hD : FillDispatchAt c.rt Sd c.cell c.sc.off c.kind Stp) {st : MachineState}
    (A : AtTest C c F y σc st) (hT : 2 ≤ c.T) :
    Caller C.toSiteC c.rt c.S Sd c.σ c.T c.pool c.wp c.cell c.sc [] (Kraken.label! C.tramp) c.m0 F ∧
    Way c.rt c.σ c.T c.pool c.wp c.cell (addrOf C.vt) c.sc [] c.m0 c.sc.lines σc st.data.dmem ∧
    JobAt C.toSiteC c.rt c.S Sd c.σ c.T c.pool c.wp c.cell c.sc c.m0 F c.sc.lines σc
      (fillJob c.kind y.data (addrOf C.vt) c.a.height) (FillBytes c.kind y c.a (gPowBlocks c.m0.dmem))
      (fun _ ↦ FillRd c.kind y c.a (gPowBlocks c.m0.dmem)) (fillW c.kind c.a) (fillEff c.kind c.a)
      (InRegions (fillColRegions c.kind c.a)) Stp st.data := by
  have N := A.now
  have E := A.env
  have hfl := A.filled
  have hsv := A.saved
  have H := caller he hN hw (by omega)
  rw [← hF] at H
  have hlow := H.low
  have hhigh := H.high
  have W : Way c.rt c.σ c.T c.pool c.wp c.cell (addrOf C.vt) c.sc [] c.m0 c.sc.lines σc st.data.dmem := {
    rt := N.rt
    live := fun b hb _ _ ↦ (N.live b).2 hb
    since := N.since hT
    tls := N.ready.tls
    idle := fun h2 ↦ PoolIdle.of_pre ((N.ready.warm h2).1.2.1 h2)
    fixed := fun _ q hq ↦ by
      rcases hq with (hq | hq | hq) | hq | hq | hq
      · exact N.static he (.inl hq)
      · exact N.static he (.inr (.inl hq))
      · exact N.static he (.inr (.inr (.inl hq)))
      · refine N.out q ?_
        obtain ⟨h1, h2, h3, h4, -⟩ := he.shared.2.2.2.2.1 hT q hq
        have hm := (he.shared.2.2.2.2.2 hT).1 q (.inr hq)
        obtain ⟨h5, h6⟩ := ((he.ready.warm hT).2.2.2.1 hT).2.2 q hq
        rintro (hx | ⟨-, hx⟩ | (hx | hx | ⟨i, hi, hx⟩) | hx)
        · exact h1 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
        · rcases hx with hx | hx | hx
          · exact h5 ⟨hT, .inl hx⟩
          · exact h5 ⟨hT, .inr (.inl hx)⟩
          · exact h6 hx
        · exact h2 hx
        · exact not_none hm hx
        · exact h4 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
        · exact (he.wsUse q hx).2.2 hT hq
      · have hu := he.src q (.inr (.inr (.inr (.inr (.inl ⟨_, hN.vt, hq⟩)))))
        exact N.same hu.1 hu.2
      · exact N.static he (.inr (.inr (.inr hq))) }
  have hreg : reg st.data C.nR = BitVec.ofNat 64 ((c.a.height + runRows - 1) / runRows) := A.tasks
  have hn : (reg st.data C.nR).toNat = (c.a.height + runRows - 1) / runRows := by
    rw [hreg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := A.lt
    simp only [runRows]
    omega
  exact ⟨H, W, fillJob_at he hN.vt hs H hT W N E A.lt hn hD hst⟩

omit hC in
/-- **The dispatch**, from the site's start with `IN_TASK` set and the pool ready. -/
theorem pool_run (h56 : 56 ≤ C.fsz) (hs : C.toSiteC.Ok) (hrb : C.regs = [(.rbp, .kept)]) (hw : c.cold = none)
    {Stp : MachineState → Prop} (hst : FillStop c.a.trace c.a.prog Stp) (hso : StopsOk Stp)
    (hbud : c.rt.budget ≤ Sd + drainFrame) (hD : FillDispatchAt c.rt Sd c.cell c.sc.off c.kind Stp) {st : MachineState}
    (A : AtTest C c F y σc st) (hpc : st.pc = Host.addrOf (k + C.start)) (hT : 2 ≤ c.T) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ AtFin C k c F st) st := by
  have N := A.now
  have E := A.env
  have hfl := A.filled
  have hsv := A.saved
  have H := caller he hN hw (by omega)
  rw [← hF] at H
  have hlow := H.low
  have hhigh := H.high
  obtain ⟨-, W, hJ⟩ := pool_site he hN hF h56 hs hw hst hD A hT
  refine (ProverAsm.Layout.FnSite.site_run hs hp H hT W (fun _ _ _ r hr ↦ absurd hr List.not_mem_nil) hpc A.rsp A.df
      A.envR hbud hso
    (by show Kraken.label! (fillTrampoline c.kind) = _; rw [hN.tramp]) hJ).mono fun st' hx ↦ hx.imp_right fun ⟨σ1, l1, X⟩ ↦ ?_
  have hFw : ∀ q, FrW C.toSiteC F q → InRange F C.fsz q := fun q hq ↦ ProverAsm.Layout.FnSite.frW_frame hs hq
  have rtm : ∀ {q}, RtMem σc c.T c.sc.lines st.data.dmem q → RtMem c.σ c.T c.sc.lines c.m0.dmem q := fun {q} hq ↦ by
    rcases hq with hq | hq | hq
    · exact N.own q hq
    · refine Classical.byContradiction fun hn ↦ ?_
      cases hx : c.m0.dmem.get? q with
      | none => exact hn (.inr (.inl (by rw [hx]; rfl)))
      | some v => exact not_none (N.kept q hn (by rw [hx]; rfl)) hq
    · exact .inr (.inr hq)
  have scr : ∀ {q}, scratchRet c.m0 c.S q → q.toNat < (rspOf c.m0).toNat → scratch c.m0 c.S q := fun hq hlt ↦ by
    have h1 := he.rtPre.1.1
    have h2 := H.stk_iff.1 hq
    unfold scratch
    rw [Sym.inRange_iff (by rw [ProverAsm.Runtime.Fragment.sub_toNat h1]; omega), ProverAsm.Runtime.Fragment.sub_toNat h1]
    omega
  have hWay := X.way
  have N1 : Now c σ1 l1 st'.data.dmem := {
    rt := hWay.rt
    ready := by
     rw [hw]
     exact poolReady_of_since H.ok (fun _ ↦ hWay.since) (hWay.since.threads) hWay.live hWay.tls hWay.idle fun q hq _ ↦
         hWay.fixed hT q (by
      rcases hq with hq | hq | hq | hq
      · exact .inl (.inl hq)
      · exact .inl (.inr (.inl hq))
      · exact .inl (.inr (.inr hq))
      · exact .inr (.inr (.inr hq)))
    live := fun b ↦ by
      refine ⟨fun hb ↦ Classical.byContradiction fun hn ↦ ?_, fun hb ↦ ?_⟩
      · rcases X.new b hb (.inl fun h ↦ hn ((N.live b).1 h)) with h | ⟨i, hi, h⟩
        · exact absurd h List.not_mem_nil
        · rw [X.lines i hi] at h
          have hpos := (hWay.rt.2.1.2.2 b hb).2.2.2.2.1
          have hp : 0 < (c.sc.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h] at hpos
            unfold lineBlock at hpos
            rw [h0] at hpos
            exact absurd hpos (Nat.lt_irrefl 0)
          exact hn (h ▸ (he.ready.tls i hi).2.1 hp)
      · by_cases hl : ∃ i < c.T, b = lineBlock (c.sc.lines i)
        · obtain ⟨i, hi, rfl⟩ := hl
          have hpos := (he.rtPre.2.2.1.2.2 _ hb).2.2.2.2.1
          have hp : 0 < (c.sc.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
            unfold lineBlock at hpos
            rw [h0] at hpos
            exact absurd hpos (Nat.lt_irrefl 0)
          have := (hWay.tls i hi).2.1 (by rw [X.lines i hi]; exact hp)
          rwa [X.lines i hi] at this
        · exact X.live b ((N.live b).2 hb) fun i hi h ↦ hl ⟨i, hi, h⟩
    lines := X.lines
    since := fun _ ↦ hWay.since
    own := fun q hq ↦ rtm (X.own q hq)
    threads := hWay.since.threads
    hole := fun q hq hn ↦ X.hole q hq (N.hole q hq hn)
    kept := fun q hn hm ↦ X.kept q (fun h ↦ hn (rtm h)) (N.kept q hn hm)
    out := fun q hn ↦ (X.out q (by
      rintro (hx | hx | hx | hx | hx)
      · exact hn (.inl (scr (H.stk_iff.2 (by omega)) (by omega)))
      · exact hn (.inr (.inl ⟨hT, hx⟩))
      · exact hn (.inr (.inr (.inl (rtm hx))))
      · exact hn (.inr (.inr (.inr (win_ws (col_win he hx)))))
      · refine hn (.inl (scr (H.frame_stk (hFw q hx)) ?_))
        obtain ⟨x, hx1, hx2⟩ := hx
        have h1 := hN.slots x hx1
        have h2 := H.top
        obtain ⟨j, hj, rfl⟩ := inRange_split hx2
        rw [add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
        omega)).trans (N.out q hn) }
  have same : ∀ q, JByte c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 F c.sc.lines σc st.data.dmem q → ¬ InRegions (fillColRegions c.kind c.a) q →
      ¬ FrW C.toSiteC F q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 h3 ↦ X.same hT h1 h2 h3
  have hcolJ : ∀ {q}, InRegions (fillColRegions c.kind c.a) q → FillBytes c.kind y c.a (gPowBlocks c.m0.dmem) q := fun hq ↦ (hJ.wr _ hq).1
  exact {
    pc := X.pc
    rsp := X.rsp
    rbp := (X.regs (.rbp, .kept) (by rw [hrb]; exact List.mem_cons_self)).trans A.rbp
    df := X.df
    now := ⟨σ1, l1, N1⟩
    filled := usizeAt_agree hfl fun i hi ↦ by
      have hin : InRange (off c.ctx 96) 8 (off c.ctx 96 + BitVec.ofNat 64 i) := inRange_ofLt hi
      have hu := (he.wsUse _ ⟨_, List.mem_append_right _ List.mem_cons_self, hin⟩).1
      exact same _ (jbyte he N ⟨by omega, by omega⟩ hu) (fun h ↦ (win_off he (col_win he h)).1 hin) fun h ↦ hu.stack (H.frame_stk (hFw _ h))
    saved := hsv.agree h56 (fun q hq ↦ (W.frame H hq).mapped) fun i h1 h2 ↦ same _ (W.frame H (inRange_ofLt h2))
      (fun h ↦ (he.wsUse _ (win_ws (col_win he h))).1.stack (H.frame_stk (inRange_ofLt h2))) fun ⟨x, hx1, hx2⟩ ↦ by
        have h3 := hN.slots x hx1
        have h4 := H.top
        rw [Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx2
        omega
    cols := cols_of_run (fill_layout he) fun _ ↦ by
      obtain ⟨m, m', D, h1, h2, h3⟩ := X.ends
      obtain ⟨cs, ht, hs⟩ := D.run
      refine ⟨c.T, cs, m.dmem, ht, fun q hq ↦ (h3 q (hcolJ hq)).trans (hs q fun hx ↦ h2 q (hcolJ hq) ?_)⟩
      rcases hx with h | h | h | ⟨h, -⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)) }

/-- **The inline path**: the thread runs all tasks itself, in one claim of the job. -/
theorem lone_run {Stp : MachineState → Prop} (hst : FillStop c.a.trace c.a.prog Stp) (hmem : MemSpecs c.rt c.rt.budget)
    (hD : FillClaimAt c.rt Sd c.kind Stp) {st : MachineState}
    (A : AtTest C c F y σc st) (hpc : st.pc = Host.addrOf (k + C.inl)) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ AtFin C k c F st) st := by
  have N := A.now
  have E := A.env
  have hfl := A.filled
  have hsv := A.saved
  have h56 := hC.size
  have H := frameAt he hN (by omega)
  rw [← hF] at H
  have hlow := H.low
  have hhigh := H.high
  have htop := H.top
  have hroom := hN.room
  have hal := H.align
  have hl := fill_layout he
  have hrsp0 := he.rtPre.1.1
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := ProverAsm.Runtime.Fragment.sub_toNat (n := 8) (by omega)
  have hhr : (reg st.data C.hR).toNat = c.a.height := by
    rw [A.height, BitVec.toNat_ofNat, Nat.mod_eq_of_lt A.lt]
  have below : ∀ {q : BitVec 64}, F.toNat - 8 - Sd ≤ q.toNat → q.toNat < F.toNat → scratch c.m0 c.S q := fun h1 h2 ↦ by
    unfold scratch
    rw [Sym.inRange_iff (by rw [ProverAsm.Runtime.Fragment.sub_toNat hrsp0]; omega), ProverAsm.Runtime.Fragment.sub_toNat hrsp0]
    omega
  have ret : ∀ {q}, scratch c.m0 c.S q → scratchRet c.m0 c.S q := fun h ↦ Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  have hmap : Mapped st.data.dmem (F - 8#64) (8 + C.fsz) := fun i hi ↦ by
    refine (N.stack he (H.stk_iff.2 ?_)).1
    rw [toNat_add_ofNat _ _ (by omega), hF8]
    omega
  refine Eventually.bind (ProverAsm.Layout.FnSite.inl_run hC hp hpc A.rsp A.df hmap (by unfold NoWrap; omega)) fun st1
      hx ↦ ?_
  obtain ⟨hbp, hdf1, hx⟩ := hx
  rcases hx with ⟨hpc1, h0, hsp1, hd⟩ | ⟨hpc1, h0, hret1, hsp1, hdi1, hsi1, hdx1, hk1, hs1⟩
  · -- no row
    refine .done _ (.inr ⟨hpc1, hsp1, hbp.trans A.rbp, hdf1, ⟨_, _, by rw [hd]; exact N⟩, by rw [hd]; exact hfl, by
        rw [hd]; exact hsv,
      cols_of_run hl fun hne ↦ absurd (hhr.symm.trans h0) hne⟩)
  rw [hhr] at h0
  -- the claim's entry
  have hslot : ∀ q, InRange (F - 8#64) 8 q → scratch c.m0 c.S q := fun q hq ↦ by
    rw [Sym.inRange_iff (by omega), hF8] at hq
    exact below (by omega) (by omega)
  have offslot : ∀ {q}, InRange F C.fsz q → ¬ InRange (F - 8#64) 8 q := fun h1 h2 ↦ by
    rw [H.frame_iff] at h1
    rw [Sym.inRange_iff (by omega), hF8] at h2
    omega
  have hs1' : SameOutside st.data.dmem st1.data.dmem (InRange (F - 8#64) 8) := hs1
  have N1 := N.write he hk1 hs1' fun q hq ↦ .inl (hslot q hq)
  have E1 : EnvIn C.toSiteC c F y st1.data.dmem := by
    refine ⟨fillEnvAt_agree E.env he.winLen fun p hp ↦ hs1 p fun hx ↦ ?_, E.data, E.ctx, E.frame, E.noWrap⟩
    by_cases hc : InRange y.ctx 96 p
    · rw [E.ctx] at hc
      obtain ⟨j, hj, rfl⟩ := inRange_split hc
      exact (he.src _ (.inl (he.ctxReads j hj))).1.stack (ret (hslot _ hx))
    · exact offslot (E.frame p hp hc).1 hx
  have hinv := fillInv_of he N1 E1 fun q hq ↦ H.frame_stk hq
  have hstk1 : ∀ {q}, scratchRet st1.data Sd q → F.toNat - 8 - Sd ≤ q.toNat ∧ q.toNat < F.toNat := fun {q} hq ↦ by
    unfold scratchRet at hq
    have e : (rspOf st1.data - BitVec.ofNat 64 Sd).toNat = F.toNat - 8 - Sd := by
      rw [ProverAsm.Runtime.Fragment.sub_toNat (by rw [hsp1, hF8]; omega), hsp1, hF8]
    rw [Sym.inRange_iff (by rw [e]; omega), e] at hq
    omega
  have hstk1' : ∀ {q}, scratchRet st1.data Sd q → scratch c.m0 c.S q := fun hq ↦ below (hstk1 hq).1 (hstk1 hq).2
  have hT0 : 0 < c.T := he.ready.pos
  set n := (c.a.height + runRows - 1) / runRows with hn
  have hn0 : 0 < n := by rw [hn]; simp only [runRows]; omega
  have hnlt : n < 2 ^ 64 := by have := A.lt; rw [hn]; simp only [runRows]; omega
  have cellB : ∀ i < 8, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem (c.cell + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inl (inRange_ofLt hi))))
  have hpre : ClaimPre Sd (fillJob c.kind y.data (addrOf C.vt) c.a.height) c.cell
      (FillInv c.kind y c.a (gPowBlocks c.m0.dmem))
      (FillBytes c.kind y c.a (gPowBlocks c.m0.dmem)) (fun _ _ ↦ True) ⟨0, n, 0⟩ st1.data := by
    refine ⟨hdi1.trans E.data.symm, by rw [hsi1]; rfl, ?_, ⟨by rw [hsp1, hF8]; omega, by rw [hsp1, hF8]; omega, fun i hi ↦ ?_⟩, by rw [hsp1, hF8]; omega,
      fun p hp hJ ↦ ?_, ?_, hinv, trivial, hdf1⟩
    · rw [hdx1, A.tasks, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
    · exact (N1.stack he (ret (hstk1' (inRange_ofLt hi)))).1
    · have hx := hstk1 hp
      have hy := ret (hstk1' hp)
      have hc : InRegions c.a.regions p ∨ (FillReads c.kind y c.a p ∨ InRegions (gPowBlocks c.m0.dmem) p) := by
        rcases hJ with (h | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      rcases hc with h | h
      · exact (he.wsUse p (win_ws h)).1.stack hy
      · rcases rd_cases he E1 h with ⟨-, h, -⟩ | h
        · have := H.frame_iff.1 h; omega
        · exact (he.src p h).1.stack hy
    · exact he.ready.worker.of_agree fun i hi ↦ N1.static he (.inr (.inr (.inl (inRange_ofLt hi))))
  have hgot : GotSeen st1.data Sd := ⟨fun l hl ↦ ⟨(N1.rt.2.2.1 l hl).1, (N1.rt.2.2.1 l hl).2.1⟩, fun q hq ↦ (N1.stack he (ret (hstk1' hq))).2.2.1⟩
  have hclaim : ClaimOf c.T n ⟨0, n, 0⟩ := ⟨hn0, Nat.le_refl _, hT0⟩
  obtain ⟨m1, pc1⟩ := st1
  change pc1 = Kraken.label! C.tramp at hpc1
  have hent : (fillJob c.kind y.data (addrOf C.vt) c.a.height).entry = pc1 := by
    rw [hpc1, hN.tramp]; rfl
  have hrun := hD c.T y (addrOf C.vt) c.a (gPowBlocks c.m0.dmem) c.cell hst ⟨0, n, 0⟩ hclaim m1 hpre hgot
  rw [hent] at hrun
  -- the library's fixed bytes are the runtime's, and no byte of the claim is
  have offU : ∀ {q}, c.Usable q → ¬ σc.own q := fun u ho ↦ (N1.own _ ho).elim u.off.1 fun h ↦
    h.elim (not_none u.mapped) fun ⟨i, hi, h⟩ ↦ u.off.2.2 i hi (.inr h)
  have offS : ∀ {q}, scratchRet m1 Sd q → ¬ σc.own q := fun hq ↦ (N1.stack he (ret (hstk1' hq))).2.1
  have offW : ∀ {q}, fillW c.kind c.a ⟨0, n, 0⟩ q → ¬ σc.own q := fun hq ↦ offU (he.wsUse _ (win_ws (col_win he (fillW_windows hq)))).1
  have offR : ∀ {q}, FillReads c.kind y c.a q ∨ InRegions (gPowBlocks c.m0.dmem) q → ¬ σc.own q := fun hq ↦ (rd_cases he E1 hq).elim
    (fun h ↦ (N1.stack he (H.frame_stk h.2.1)).2.1) fun h ↦ offU (he.src _ h).1
  have offG : ∀ {q}, CallGot q → ¬ σc.own q := fun {q} ⟨l, hl, hq⟩ ↦ by
    have hl' : l ∈ runtimeSyms := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨j, hj, rfl⟩ := inRange_split hq
    exact (N1.rt.2.2.1 l hl').2.2 j hj
  refine (quiet_run hmem hrun (.of_inv N1.rt.1 fun q hq ↦ ?_)).mono fun st2 hq ↦ ?_
  · rcases hq with ((hq | hq | hq) | hq | hq) | hq | hq
    · exact offR (.inl hq)
    · exact offR (.inr hq)
    · exact offG hq
    · exact offW hq
    · exact offS hq
    · exact offW hq
    · exact offS hq
  rcases hq with hq | hq
  swap
  · exact .inl hq
  refine .inr ?_
  obtain ⟨hpc2, hsp2, hs2, hsv2, hdf2⟩ := hq
  have hW : SameOutside m1.dmem st2.data.dmem fun q ↦ scratch m1 Sd q ∨ InRegions (fillColRegions c.kind c.a) q := fun q hq ↦ by
    rw [hs2 q fun h ↦ hq (.inl h)]
    exact get?_wordsEff_not hl.noWrap _ _ fun j hj ↦ hq (.inr (fillW_windows ⟨j, hj⟩))
  have hWs : ∀ q, (scratch m1 Sd q ∨ InRegions (fillColRegions c.kind c.a) q) → scratch c.m0 c.S q ∨ InRegions c.ws q := fun q hq ↦
    hq.imp (fun h ↦ hstk1' (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))) fun h ↦ win_ws (col_win he h)
  have N2 := N1.write he hsv2.2 hW hWs
  exact {
    pc := hpc2.trans hret1
    rsp := by rw [hsp2]; show rspOf m1 + 8#64 = F; rw [hsp1, BitVec.sub_add_cancel]
    rbp := ((hsv2.1 .rbp rfl).trans hbp).trans A.rbp
    df := hdf2
    now := ⟨_, _, N2⟩
    filled := usizeAt_agree hfl fun i hi ↦ by
      have hin : InRange (off c.ctx 96) 8 (off c.ctx 96 + BitVec.ofNat 64 i) := inRange_ofLt hi
      have hu := (he.wsUse _ ⟨_, List.mem_append_right _ List.mem_cons_self, hin⟩).1
      exact (hW _ fun hx ↦ hx.elim (fun h ↦ hu.stack (ret (hstk1' (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))))
        fun h ↦ (win_off he (col_win he h)).1 hin).trans (hs1 _ fun hx ↦ hu.stack (ret (hslot _ hx)))
    saved := hsv.agree h56 (fun q hq ↦ (N.stack he (H.frame_stk hq)).1) fun i h1 h2 ↦ by
      have hf := inRange_ofLt (a := F) h2
      refine (hW _ fun hx ↦ hx.elim (fun h ↦ ?_) fun h ↦ (he.wsUse _ (win_ws (col_win he h))).1.stack (H.frame_stk hf)).trans (hs1 _ (offslot hf))
      have h3 := hstk1 (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
      have h4 := H.frame_iff.1 hf
      omega
    cols := cols_of_run hl fun _ ↦ ⟨c.T, [⟨0, n, 0⟩], m1.dmem, ⟨rfl, hn0, Nat.le_refl _, hT0, Nat.le_refl _⟩, fun q hq ↦
      hs2 q fun h ↦ (he.wsUse _ (win_ws (col_win he hq))).1.stack (ret (hstk1' (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))))⟩ }

/-- **The head**: from `__tls_get_addr`'s return to `POOL`'s test with two threads detected or more, or to the inline
path. -/
theorem fn_head {st : MachineState} (A : AtHead C k c F y σc st) :
    Eventually (step1 Host.exe) (fun st ↦ AtTest C c F y σc st ∧
      ((st.pc = Host.addrOf (k + C.start) ∧ 2 ≤ threadsOf c.cold c.T) ∨
        (st.pc = Host.addrOf (k + C.inl) ∧ (threadsOf c.cold c.T % 2 ^ 64 < 2 ∨ c.a.height ≤ runRows)))) st := by
  have h56 := hC.size
  have H := frameAt he hN (by omega)
  rw [← hF] at H
  have N := A.now
  have hit : ∀ q, InRange c.it 1 q → InRegions c.ws q := fun q h ↦ ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
  have hfi : ∀ q, InRange F C.fsz q → ¬ InRange c.it 1 q := fun q h h' ↦ (he.wsUse q (hit q h')).1.stack (H.frame_stk h)
  have top : ∀ i < topoBytes, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_ofLt hi))
  refine Eventually.bind (ProverAsm.Layout.FnSite.head_run hC hp A.pc A.rsp (by rw [A.rax]) A.df
    (fun i hi ↦ (N.stack he (H.frame_stk (inRange_ofLt hi))).1) H.top A.it
    (ProverX64V3Clmul.Runtime.TopologyAt.of_agree he.ready.topo fun i hi ↦ N.static he (.inl (inRange_ofLt hi)))
    he.shared.2.1
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by decide) fun i hi h ↦ hfi _ h (inRange_ofLt hi))
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by decide) fun i hi h ↦ (he.pool_byte (.inl (top i hi))).1 (H.frame_stk h))
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi h ↦
      (he.wsUse _ (hit _ h)).2.1 (.inl (top i hi)))) fun s1 h1 ↦ ?_
  have hs : SameOutside st.data.dmem s1.data.dmem (InRange c.it 1) := h1.off
  have N1 := N.write he h1.kept hs fun q h ↦ .inr (hit q h)
  have E1 : EnvIn C.toSiteC c F y s1.data.dmem := by
    refine ⟨fillEnvAt_agree A.env.env he.winLen fun p hp ↦ hs p fun hx ↦ ?_, A.env.data, A.env.ctx, A.env.frame, A.env.noWrap⟩
    by_cases hc : InRange y.ctx 96 p
    · rw [A.env.ctx] at hc
      obtain ⟨j, hj, rfl⟩ := inRange_split hc
      exact (he.src _ (.inl (he.ctxReads j hj))).2 (hit _ hx)
    · exact hfi _ (A.env.frame p hp hc).1 hx
  have hfl := usizeAt_agree A.filled fun i hi ↦ hs _ fun h ↦ filled_off he (inRange_ofLt hi) h
  have hsv := A.saved.agree h56 (fun q hq ↦ (N.stack he (H.frame_stk hq)).1) fun i _ h2 ↦ hs _ fun h ↦ hfi _ (inRange_ofLt h2) h
  refine .done _ ⟨⟨h1.rsp, h1.rbp, h1.df, (h1.regs _ List.mem_cons_self).trans A.tasks,
    (h1.regs _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans A.height,
    fun r hr ↦ (h1.regs r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (A.envR r hr), A.lt, N1, E1, hfl,
        hsv⟩,
    h1.pc.imp_right fun ⟨h2, h3⟩ ↦ ⟨h2, h3.imp_right fun h3 ↦ ?_⟩⟩
  rw [A.tasks, BitVec.toNat_ofNat] at h3
  have := A.lt
  simp only [runRows] at h3 ⊢
  omega

/-- **From `__tls_get_addr`'s return to the function's return**, with the pool ready. -/
theorem fn_run {Stp : MachineState → Prop} (hst : FillStop c.a.trace c.a.prog Stp) (hso : StopsOk Stp)
    (hbud : c.rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs c.rt c.rt.budget) (hD : FillClaimAt c.rt Sd c.kind Stp)
    (hdr : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hw : c.cold = none) {st : MachineState} (A : AtHead C k c F y σc
    st) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ FillPost c st.data)
        ∨ Stp st) st := by
  refine (fn_head he hN hC hp hF A).bind fun s1 ⟨T1, hpc⟩ ↦ ?_
  have hfin : Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ AtFin C k c F st) s1 := by
    rcases hpc with ⟨hpc, hT⟩ | ⟨hpc, -⟩
    · rw [hw] at hT
      exact pool_run he hN hp hF hC.size hC.site hC.rbp hw hst hso hbud (hD.dispatch hdr) T1 hpc hT
    · exact lone_run he hN hC hp hF hst hmem hD T1 hpc
  refine hfin.bind fun s2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact .done _ (.inr h2)
  · subst hF
    exact (fin_run he hN hC hp h2).mono fun _ h ↦ .inl h

end

#guard_axioms ProverAsm.Layout.TableFill.fn_run

end

end ProverAsm.Layout.TableFill
