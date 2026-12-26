module

public import ProverX64V3Clmul.Ntt.Transform.ValTpHin
public import ProverX64V3Clmul.Ntt.Transform.ValTpDrain

/-!
# The transpose's dispatch's head

`Call.tp_hin`: the kit's facts (`KitIn`) at the transpose's head (`c291`), from the pool's contract for race-free jobs
(`DrainSpecRaceFree`) by `tp_drain`, and the closure's contract.
The pool's contract is only here, so that the definitions and the job's lemmas in `ValTpHin` do not depend on its form.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Ntt.Transpose ProverAsm.Model.Ntt
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs (ScratchCellByte CellSame)

@[expose] public section

section
variable [Host] {c : Call}

/-- **The transpose's dispatch's head**: the kit's facts (`KitIn`) at `c291`, from the fact there, under the
closure's contract on the dispatcher's block of thread-local storage (`TlmSpec`, `St` bytes of stack for its
callees), the pool's for race-free jobs (`DrainSpecRaceFree`), the futex wake's (`FutexWakeSpec`, `Sw` bytes), the
stacks within `transform`'s below its frame, and worker `0`'s `SCRATCH` cell apart from the GOT slots (`hGot`). -/
theorem Call.tp_hin {k St Sw : Nat} (h : Pre c)
    (hd : DrainSpecRaceFree c.rt (tlmStack St) c.cell c.sc.off) (hs : TlmSpec c.rt St (c.sc.tbs 0) c.sc.off)
    (hw : FutexWakeSpec Sw) (hSd : tlmStack St + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S)
    (hGot : ∀ p, ScratchCellByte (c.sc.tbs 0) c.sc.off p → GotApart p 1)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 fsz c.Out (c.heap 291) c291 (fact c c.pm 291) g st) :
    KitIn tpK k c.Out c.tpBf c.tpVal (c.tpPreD St) (c.tpPreI St) g (g 8) c.rt c.tpX c.TpHd st.data := by
  obtain ⟨⟨-, hb⟩, -, h17, h8, ⟨f, σc, lines, hdn, hJH, hit, hwf, hro⟩, hmsg⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, hTI, hDt, -⟩ := h.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h30, h31⟩ := hb.tp291 rfl
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  have hD := hdn.choose_spec.1
  obtain ⟨w0, hw0, hlt⟩ := hD.2.2.1.1.2.2.1
  have hI : HeadInv tpK (c.kctx w0) σc lines st.data := h.headInv hS rfl tpK_vt hdn hit hro hw0 hlt
  have hkS : (c.kctx w0).S = c.S - fsz := rfl
  -- the output's bytes: safe or a worker's cell
  have hBfA : ∀ q, c.tpBf q → c.ArgSafe q → ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → False :=
    fun q hq hsf hnw ↦ hq.elim (fun ho ↦ hnw (h.tpOut_win ho))
      fun hc ↦ hsf.scr ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h.T_pos, List.mem_cons_self⟩, hc⟩
  have hcell := h.cell_off hS (K := tpK) rfl hdn w0
  have hbf : ∀ q, c.tpBf q → ¬ tpK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines st.data.dmem q :=
    fun q hq ↦ hq.elim (fun ho ↦ let hsf := (h.jobByte (.inl ho)).1
      ⟨hsf.notStk hS rfl w0, hsf.notShared hdn w0⟩) fun hc ↦ hcell 0 h.T_pos q hc
  -- the closure's numbers
  have hn : (g 31).toNat = c.tpc.tiles := h31
  have hnLt : c.tpc.tiles < 2 ^ 64 := hn ▸ (g 31).isLt
  have ok := h.tlmOk hGot
  have hje : c.tpJob.entry = Kraken.label! tlmLabel := by
    show Kraken.label! tpK.tramp = _
    rw [tpK_tramp]
  -- `WORKER_ID`'s cell off the output and the message
  have hwc : ∀ i < 8, ¬ InRange c.tpc.out (8 * c.tpc.outLen) (c.cell + BitVec.ofNat 64 i) ∧
      ¬ InRange c.tpc.msg (8 * c.tpc.msgLen) (c.cell + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨fun ho ↦ (h.jobByte (.inl ho)).1.reads (.inr (.inr (.inr (.inl (ProverAsm.Commit.X64.inRange_add _ hi))))),
      fun hm ↦ (h.jobByte (.inr (.inl hm))).1.reads
        (.inr (.inr (.inr (.inl (ProverAsm.Commit.X64.inRange_add _ hi)))))⟩
  -- the job's invariant in any memory that keeps the head's bytes off the call's stack and the shared bytes, and
  -- the frame's bytes the dispatch does not write
  have hInv : ∀ d : DataMem, (∀ q, (¬ tpK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines st.data.dmem q) ∨
      (InRange (c.kctx w0).base tpK.fsz q ∧ ¬ DispW tpK (c.kctx w0) st.data q) →
      d.get? q = st.data.dmem.get? q) → Kept st.data.dmem d →
      TlmInv c.sc.off c.tpJob.data (c.tpCapS (g 64)) d := by
    intro d hag hk
    have agS : ∀ q, c.ArgSafe q → d.get? q = st.data.dmem.get? q := fun q hsf ↦
      hag q (.inl ⟨hsf.notStk hS rfl w0, hsf.notShared hdn w0⟩)
    have mapS : ∀ q, c.ArgSafe q → (d.get? q).isSome := fun q hsf ↦ by
      rw [agS q hsf]; exact hdn.choose_spec.2.2.2 q hsf.mapped
    refine ⟨⟨fun i hi ↦ ?_, tlsIndex_eq ▸ hTI.2.1, ?_, by rw [dtpoff_eq]; exact hDt⟩, ?_,
      fun i hi ↦ mapS _ (h.jobByte (.inl (ProverAsm.Commit.X64.inRange_add _ hi))).1,
      fun i hi ↦ mapS _ (h.jobByte (.inr (.inl (ProverAsm.Commit.X64.inRange_add _ hi)))).1⟩
    · exact mapS _ (h.jobByte (.inr (.inr (ProverAsm.Commit.X64.inRange_add _ hi)))).1
    · -- the `tls_index`'s offset word, as at the entry
      rw [tlsIndex_eq]
      refine ProverAsm.Runtime.WordAt.of_agree hTI.2.2 fun i hi ↦ ?_
      have hin : InRange (addrOf scratchTlsIndexLabel) 16 (addrOf scratchTlsIndexLabel + 8#64 + BitVec.ofNat 64 i) := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
        exact ProverAsm.Commit.X64.inRange_add _ (by omega)
      have hin' : InRange tlsIndex 16 (addrOf scratchTlsIndexLabel + 8#64 + BitVec.ofNat 64 i) := by
        rw [tlsIndex_eq]; exact hin
      rw [agS _ (h.jobByte (.inr (.inr hin'))).1,
        hro _ ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hin⟩]
    · rw [Call.tpJob_data]
      show TCaptureAt d (c.tpB + BitVec.ofNat 64 176) (c.tpCapR c.tpB (g 64))
      rw [show c.tpB = g 17 from h17.symm]
      refine c.tpCapR_at hA hb fun o h1 h2 h3 ↦ ?_
      rw [h17]
      exact hag _ (.inr ⟨(tp_notDispW hI h1 h2 h3).2, (tp_notDispW hI h1 h2 h3).1⟩)
  -- the job's bytes: safe bytes off the runtime's state, or the frame's
  have hJ : ∀ p, InRegions (tlmRegions (c.tpCapS (g 64)) c.tpJob.data) p →
      (¬ tpK.Stk (c.kctx w0) p ∧ OffRt σc (c.kctx w0).X.T (c.kctx w0).X.tbs (c.kctx w0).X.off lines p) ∨
      ∃ o, 16 ≤ o ∧ o < tpK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o := by
    have safeC : ∀ p, (InRange c.tpc.out (8 * c.tpc.outLen) p ∨ InRange c.tpc.msg (8 * c.tpc.msgLen) p ∨
        InRange tlsIndex 16 p) → ¬ tpK.Stk (c.kctx w0) p ∧ OffRt σc c.T c.sc.tbs c.sc.off lines p := fun p hq ↦
      let ⟨hsf, hg⟩ := h.jobByte hq
      ⟨hsf.notStk hS rfl w0, hsf.offRt hg hdn⟩
    rintro p ⟨r, hr, hin⟩
    simp only [tlmRegions, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hr
    · exact .inl (safeC p (.inl hin))
    · exact .inl (safeC p (.inr (.inl hin)))
    · exact .inl (safeC p (.inr (.inr hin)))
    · obtain ⟨o, h1, h2, -, -, he⟩ := c.reads_frame (g 64) r hr
      rw [he] at hin
      obtain ⟨o', h3, h4, rfl⟩ := h.frameByte (by omega) hin
      exact .inr ⟨o' + 8, by omega, by show o' + 8 < 640; omega, (kbase_off (fun _ ↦ c.tpB) o').symm⟩
  have hSd' : tlmStack St + drainFrame + 8 ≤ (c.kctx w0).S := by rw [hkS]; omega
  have hSi : tlmStack St + 8 ≤ (c.kctx w0).S := by rw [hkS]; unfold drainFrame at hSd; omega
  obtain ⟨hu, hcf, -, -, -, -, -, -, -, -⟩ := tlm_race (ok (g 64)) hwc
  have hnw : NoWrap c.tpc.out (8 * c.tpc.outLen) := (ok (g 64)).nowrap _ List.mem_cons_self
  have hkl := tlm_keepsLive (T := c.T) (cell := c.cell) hs (ok (g 64)) rfl hje rfl
  refine ⟨c.kctx w0, σc, lines, c.tpc.tiles, tlmStack St, tlmStack St, Sw, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    by unfold kbase; rw [h17]; rfl, hI, hb.b0.df, ?_, ?_, hnLt, hSd', by rw [hkS]; omega, hw, hbf, ?_, fun st' hA' ↦ ⟨g 64,
      drainIn_of_head hI hA' hSd' (fun d hag hk ↦ ⟨hInv d hag hk, fun _ _ _ ↦ trivial⟩) hJ hcell hbf⟩,
    c.kit_cov h hS rfl (by decide) hdn hI hbf hBfA h17, c.kit_keep h hS rfl (by decide) hdn hI hbf hBfA h8⟩,
    ⟨hSi, ?_, fun st' hA' ↦ ⟨g 64, trampIn_of_head hI hA' hSi
      (fun d hag hk ↦ ⟨hInv d hag hk, fun _ _ ↦ trivial⟩) hJ hcell hbf⟩, fun hn0 ↦ ?_⟩,
    h, hb.rl (by decide) (by decide), by rw [hkS]; have := h.stack; omega, hdn, hJH, ⟨f, hwf⟩, hro, hmsg⟩
  · -- `IN_TASK`'s address: RAX (the dispatcher's block) plus `IN_TASK@DTPOFF`
    show (Sym.bin .add .W64 (.reg .rax) (.label ProverAsm.Runtime.inTaskDtpoffLabel)).eval _ = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (tpK.headEnv (c.kctx w0) st.data).regs .rax = st.data.regs.get64 .rax from rfl,
      hA.m.regs .rax _ rfl]
    show g 30 + _ = c.sc.tbs 0 + addrOf inTaskDtpoffLabel
    rw [h30]
    rfl
  · -- the count: R14, the message's rows by the tile's
    show st.data.regs.get64 .r14 = _
    rw [hA.m.regs .r14 _ rfl]
    exact (ofNat_eq_of_toNat hn).symm
  · -- `drain`'s contract
    intro m ⟨hpre, s, hin⟩
    refine (tp_drain hd hs (ok s) hwc rfl hje rfl h.cellsGot m ⟨hpre, hin⟩).mono fun _ hpo ↦ hpo.imp_left
      fun ⟨h1, h2, hq⟩ ↦ ⟨h1, h2, dispPost_mono (fun _ _ _ _ hv ↦ jobVal_keep
        (tlm_keepsLive (T := c.T) (cell := c.cell) hs (ok s) rfl hje rfl) hv) hq⟩
  · -- the trampoline's contract
    intro m ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, s, hin⟩
    have hkl' := tlm_keepsLive (T := c.T) (cell := c.cell) hs (ok s) rfl hje rfl
    obtain ⟨hu', hcf', -⟩ := tlm_race (ok s) hwc
    exact kit_tramp (Keep := True) (Free := fun _ ↦ False) (w0 := w0) hkl' hu' hcf'.1 hnLt
      (fun q hq ↦ ⟨fun _ hw ↦ hq (.inl (tlmW_out (ok s).geom hnw hw)), fun _ h ↦ h, fun h ↦ hq (.inr h)⟩) h.cellsGot m
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hin⟩
  · -- no task: no claim
    refine ⟨⟨[], st.data.dmem, by rw [hn0]; exact Nat.le_refl 0, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩,
      ProverAsm.Runtime.jobHeap_nil, fun _ b hb' hnew ↦ ?_⟩
    rcases hnew with hnew | hl
    · exact absurd hb' hnew
    · exact .inr hl

end

end

end ProverX64V3Clmul.Ntt.Transform
