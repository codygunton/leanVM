module

public import ProverX64V3Clmul.Pool.SegRun.Dispatch
public meta import ProverX64V3Clmul.Pool.SegRun.Site

/-!
# The segments' job on the caller's thread (x86-64)

With one thread the segments' site calls the segment worker itself, for all segments (`2019` to its return at `2023`),
and goes on to clear `IN_TASK` (`2128`). `seg_inline`: this run ends at the site's end (`2131`) with the same `SegOut`
as the dispatch; what the one claim does is its premise (`InlOut`).
-/

namespace ProverX64V3Clmul.Pool.SegRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Trace (add_ofNat_zero)

@[expose] public section

/-- The frame alone, RSP its base. -/
def inlS : SState := initRo [] [2456] [(.rsp, .ptr 0 8)] [] [] []

/-- The site's jumps, with the inline path's to the clear of `IN_TASK`. -/
def jtInl : List (Nat × Nat) := (2023, 2128) :: jt

/-- **The return of the one claim**, entered at `m`, which ran all tasks of `j` on the caller's thread: the registers
that the site keeps, the runtime's step, and the job's end `End`; the claim wrote what the job may, its stack, the
scratches' cells and the runtime's memory. -/
structure InlOut [Kraken.Labels] (F : SiteG) (rt : Runtime) (j : PassJob)
    (End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) →
        Prop) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = retOf m
  rsp : rspOf st.data = rspOf m + 8#64
  rbx : reg st.data .rbx = reg m .rbx
  df : st.data.df = false
  step : ∃ σ' l', RtStep rt F.T F.tbs F.off F.σ F.lines σ' l' m st.data ∧
      KeptOff (RtMem F.σ F.T F.lines m.dmem) m.dmem st.data.dmem ∧
    End m st.data.dmem σ' l'
  same : SameOutside m.dmem st.data.dmem fun q ↦ j.Wr q ∨ scratchRet m (F.Sd + drainFrame) q ∨
    (∃ i < F.T, InRange (scratchCell (F.tbs i) F.off) scratchCellBytes q) ∨ RtMem F.σ F.T F.lines m.dmem q

/-- **The one claim's entry**: the memory of the site's start but for `IN_TASK` and the return slot, the frame, and the
worker's arguments: the environment, worker `0`, `n` tasks. -/
structure InlIn [Host] (F : SiteG) (k n : Nat) (m : MachineData) : Prop where
  kept : Kept F.d m.dmem
  same : SameOutside F.d m.dmem fun q ↦ InRange F.it 1 q ∨ InRange (F.R - 8#64) 8 q
  rsp : rspOf m = F.R - 8#64
  ret : retOf m = Host.addrOf (k + 2023)
  rdi : reg m .rdi = F.R + BitVec.ofNat 64 448
  rsi : reg m .rsi = 0
  rdx : reg m .rdx = BitVec.ofNat 64 n
  df : m.df = false

end

set_option Elab.async false

sym_walk sInlI := run code jtInl cuts 2019 inlS
sym_walk sInlJ := run code jtInl cuts 2023 inlS

public section

theorem sInlI_eq : run code jtInl cuts 2019 inlS = some [⟨[], sInlI.S0, .call segTrampoline 2023⟩] := by
  rw [sInlI]; rfl

theorem sInlI_S : sInlI.S0.reg .rsp = some (.ptr 0 0) ∧ sInlI.S0.reg .rdi = some (.ptr 0 456) ∧
    sInlI.S0.reg .rsi = some (.lit 0) ∧
    sInlI.S0.reg .rdx = some (.load 0 80 8) ∧ sInlI.S0.reg .rbx = some (.reg .rbx) ∧ sInlI.S0.mem = [⟨0, 0, 8,
        .retAddr⟩] := by
  decide +kernel

theorem sInlJ_eq : run code jtInl cuts 2023 inlS = some [⟨[], sInlJ.S0, .at 2128⟩] := by
  rw [sInlJ]

theorem sInlJ_S : sInlJ.S0.reg .rsp = some (.ptr 0 8) ∧ sInlJ.S0.reg .rbx = some (.reg .rbx) ∧ sInlJ.S0.mem = [] := by
  decide +kernel

variable [Host] {k : Nat} {F : SiteG} {rt : Runtime}

omit [Host] in
/-- The frame's region alone. -/
theorem frame_wf [Kraken.Labels] {R : BitVec 64} {st : MachineData} {v : Nat → BitVec 64} {ret : BitVec 64}
    (hm : Mapped st.dmem (R - 8#64) 2456)
    (hn : NoWrap (R - 8#64) 2456) : (renv R st [] [] v ret).WFRo := by
  refine Env.wf_of_ro (env := renv R st [] [] v ret) ⟨⟨hm, hn⟩, trivial⟩ ?_
  intro r r' b b' n n' hr hne h1 h2
  have hr2 : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
  have hr2' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
  omega

/-- The claim's entry is a memory of the site. -/
theorem InlIn.near (h : F.PassCtx rt) {n : Nat} {m : MachineData} (I : InlIn F k n m) : F.Near m.dmem := by
  refine ⟨I.kept, fun q hq ↦ I.same q fun hx ↦ hx.elim (fun hx ↦ hq (.inr (.inl hx))) fun hx ↦ hq (.inl ?_)⟩
  have := h.stack.frame.frame_stk (i := (q - (F.R - 8#64)).toNat) (Nat.lt_of_lt_of_le hx (by decide))
  rwa [BarFix.at_off] at this

/-- **To the worker's entry.** -/
theorem inline_call (hp : NativeRustcX64.Placed code k) (h : F.PassCtx rt) {n : Nat}
    (hn : WordAt F.d (F.R + BitVec.ofNat 64 72) 8 n)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2019)) (hrsp : reg st.data .rsp = F.R)
        (hdf : st.data.df = false)
    (hk1 : Kept F.d st.data.dmem) (hs1 : SameOutside F.d st.data.dmem (InRange F.it 1)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! segTrampoline ∧ InlIn F k n st'.data ∧
        reg st'.data .rbx = reg st.data .rbx) st := by
  have hF := h.stack.frame
  have hlo := hF.lo
  let env : Env := renv F.R st.data [] [] (fun _ ↦ 0) (Host.addrOf (k + 2023)).toBitVec
  have hwf : env.WFRo := frame_wf (fun i hi ↦ hk1 _ (h.stk_off (hF.frame_stk hi)).1) hF.noWrap
  have hm0 : Match env inlS st.data := match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp,
      trivial⟩ trivial trivial trivial
  obtain ⟨hs, hdi, hsi, hdx, hbx, hw⟩ := sInlI_S
  have hn1 : WordAt st.data.dmem (F.R + BitVec.ofNat 64 72) 8 n := hn.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hs1 _ (frame_not_it h (by omega))
  refine walk_then hp sInlI_eq hwf ⟨rfl, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm, -, hpc', hret⟩
  refine .done _ ⟨hpc', ⟨fun q hq ↦ hm.kept_ro hwf q (hk1 q hq), fun q hq ↦ ?_, ?_, hret, ?_, hm.regs .rsi _ hsi, ?_,
      hm.df.trans hdf⟩, hm.regs .rbx _ hbx⟩
  · refine (hm.get?_mem0_ro hwf ?_).trans (hs1 q fun hx ↦ hq (.inl hx))
    rintro ⟨w, hw', b, sz, hb, h1, h2⟩
    rw [hw, List.mem_singleton] at hw'
    subst hw'
    cases hb
    refine hq (.inr ?_)
    unfold InRange
    dsimp only at h1 h2
    bv_omega
  · refine (hm.regs .rsp _ hs).trans ?_
    show F.R - 8#64 + BitVec.ofInt 64 0 = _
    exact BitVec.add_zero _
  · refine (hm.regs .rdi _ hdi).trans ?_
    show F.R - 8#64 + BitVec.ofNat 64 (448 + 8) = _
    exact fr_add F.R 448
  · exact (hm.regs .rdx _ hdx).trans (renv_word hn1)

/-- **The inline path**: from `2019`, where only `IN_TASK` changed since the site's start, to a stop entry (the
claim's), or to the site's end (`2131`) with `SegOut`. `hrun`: the claim from the worker's entry. -/
theorem seg_inline (hp : NativeRustcX64.Placed code k) (h : F.PassCtx rt) (hT : F.T < 2)
    (hwit : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat)
    {n : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 →
        Prop} (hn : WordAt F.d (F.R + BitVec.ofNat 64 72) 8 n)
    (hj : F.JobPre (segJob n J Rd Wr W)) {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    (hrun : ∀ m, InlIn F k n m → Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨
        InlOut F rt (segJob n J Rd Wr W) End m st)
      ⟨m, Kraken.label! segTrampoline⟩)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2019)) (hrsp : reg st.data .rsp = F.R)
        (hdf : st.data.df = false)
    (hk1 : Kept F.d st.data.dmem) (hs1 : SameOutside F.d st.data.dmem (InRange F.it 1)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 2131) ∧ SegOut F rt (segJob n J Rd Wr W) End (reg st.data .rbx) st'.data)) st := by
  have hF := h.stack.frame
  have hlo := hF.lo
  have hhi := hF.hi
  refine (inline_call hp h hn hpc hrsp hdf hk1 hs1).bind fun ⟨m, pc⟩ ⟨hpcm, I, hbxm⟩ ↦ ?_
  dsimp only at hpcm I hbxm
  subst hpcm
  have N := I.near h
  refine (hrun m I).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, hrsp1, hbx1, hdf1, ⟨σ', l', hst, hkm, hE⟩, hsm⟩
  · exact .done _ (.inl h1)
  rw [I.ret] at hpc1
  rw [I.rsp, BitVec.sub_add_cancel] at hrsp1
  -- a byte off the job's, the stack's, the cells' and the runtime's is as at the claim's entry
  have quiet : ∀ {q}, ¬ Wr q → ¬ scratchRet m (F.Sd + drainFrame) q → OffRt F.σ F.T F.tbs F.off F.lines q →
      (F.d.get? q).isSome →
      st1.data.dmem.get? q = m.dmem.get? q := fun h1 h2 h3 h4 ↦ hsm _ fun hx ↦ by
    rcases hx with hx | hx | ⟨i, hi, hx⟩ | hx
    · exact h1 hx
    · exact h2 hx
    · exact h3.2.2 i hi (.inl hx)
    · exact offRt_not_rtMem h3 h4 (N.rtMem hx)
  have still1 : ∀ {q}, F.Still q → ¬ Wr q → st1.data.dmem.get? q = F.d.get? q := fun hq hw ↦
    (quiet hw (fun hx ↦ hq.stk (h.drain_stk I.rsp hx)) hq.off hq.m).trans (N.still hq)
  have hfr1 : ∀ o < 2448, st1.data.dmem.get? (F.R + BitVec.ofNat 64 o) = F.d.get? (F.R + BitVec.ofNat 64 o) :=
      fun o ho ↦ by
    obtain ⟨e, hsk⟩ := h.frame_byte ho
    refine (quiet (fun hw ↦ (hj.wrJ _ hw).2.1.stk hsk) (fun hx ↦ by have := h.drain_below I.rsp hx; omega)
        (h.stk_off hsk).2 (h.stk_off hsk).1).trans
      (I.same _ fun hx ↦ hx.elim (frame_not_it h ho) fun hx ↦ ?_)
    unfold InRange at hx
    bv_omega
  obtain ⟨hrt, htl, hnl, hlv, hown, hnew, hthr⟩ := id hst
  have hr : RtReach F.T F.p F.wp F.σ F.lines F.d σ' l' st1.data.dmem :=
    ⟨fun q hq hm ↦ hkm q (fun hx ↦ hq (N.rtMem hx)) (N.kept q hm), fun q hq ↦ N.rtMem (hown q hq), fun i hi q hq ↦
        N.rtMem (hnl i hi q hq),
      fun b hb hb' q hq ↦ N.rtMem (hnew b hb hb' q hq), hlv, hthr, fun h2 ↦ absurd h2 (by omega)⟩
  have hC := h.move hr hrt htl fun q hq ↦ by
    rcases hq with hq | hq | ⟨h2, -⟩
    · exact still1 (h.stat (.inl hq)) fun hw ↦ (hj.wrJ q hw).2.2.1 (.inl hq)
    · exact still1 (h.stat (.inr hq)) fun hw ↦ (hj.wrJ q hw).2.2.1 (.inr hq)
    · omega
  have kept : ∀ {q}, F.NearW q → (st1.data.dmem.get? q).isSome := fun hq ↦
    have hs := h.near_off hq
    hr.kept _ (offRt_not_rtMem hs.2 hs.1) hs.1
  -- the jump to the clear
  let env : Env := renv F.R st1.data [] [] (fun _ ↦ 0) 0
  have hwf : env.WFRo := frame_wf (fun i hi ↦ kept (.inl (hF.frame_stk hi))) hF.noWrap
  have hm0 : Match env inlS st1.data := match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp1,
      trivial⟩ trivial trivial trivial
  obtain ⟨hs, hbx, hw⟩ := sInlJ_S
  refine walk_then hp sInlJ_eq hwf ⟨trivial, trivial⟩ hpc1 hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm, -, hpc2⟩
  have hd : ∀ q, d.dmem.get? q = st1.data.dmem.get? q := fun q ↦ hm.get?_mem0_ro hwf fun ⟨w, hw', _⟩ ↦ by
    rw [hw] at hw'
    exact List.not_mem_nil hw'
  refine (seg_clear hp h hpc2 ((hm.regs .rsp _ hs).trans (rsp8 F.R)) (fun i hi ↦ by rw [hd]; exact kept (.inl
      (hF.frame_stk hi)))
    (by rw [hd]; exact kept (.inr (.inl (BarFix.self _)))) (hwit.of_agree fun i hi ↦ ?_)).mono
    fun st3 ⟨hpc3, hrsp3, hdf3, hbx3, hit3, hk3, hs3⟩ ↦ .inr ⟨hpc3, ?_⟩
  · rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact (hd _).trans (hfr1 _ (by omega))
  have hs3 : SameOutside st1.data.dmem st3.data.dmem (InRange F.it 1) := fun q hq ↦ (hs3 q hq).trans (hd q)
  have hk3 : Kept st1.data.dmem st3.data.dmem := fun q hq ↦ hk3 q (by rw [hd]; exact hq)
  exact
    { rsp := hrsp3
      df := hdf3.trans (hm.df.trans hdf1)
      rbx := hbx3.trans ((hm.regs .rbx _ hbx).trans (hbx1.trans hbxm))
      fr := fun o ho _ ↦ (hs3 _ (frame_not_it h ho)).trans (hfr1 o ho)
      it := hit3
      still := fun q hq hw ↦ (hs3 q hq.it).trans (still1 hq hw)
      next := ⟨σ', l', st1.data.dmem, hr, hC, ⟨hk3, fun q hq ↦ hs3 q fun hin ↦ hq (.inr (.inl hin))⟩, hs3, m,
          st1.data.dmem, N, I.rsp, hE,
        fun _ hq ↦ hq, fun _ _ ↦ rfl⟩ }

end

end ProverX64V3Clmul.Pool.SegRun

#guard_axioms ProverX64V3Clmul.Pool.SegRun.seg_inline
