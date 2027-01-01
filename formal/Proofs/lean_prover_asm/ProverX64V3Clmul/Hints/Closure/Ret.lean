module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Closure.Inv

/-!
# `TABLE`'s closure: the table to `TABLE`, the return

`ret_step`, from `AtB6`: `b6` (`memcpy` of the copy back to the local `GPow`, the giant step in
R15), `b7` (`memcpy` of the `GPow` to `TABLE`), `b8` (the giant step at `TABLE + 648`, the pops,
`ret`): the contract's outcome, `TableClosurePost`.
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.HintsGPowClosure02
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim wordAt_write
  not_inRange_of_apart inRange_mono)

public section

variable [Host] {k : Nat} {c : CCall}

/-- **From `b6` to the return**: the contract's outcome. -/
theorem ret_step (hp : Placed code k) (C : CCtx c)
    {st : MachineState} (H : AtB6 k c st) :
    Eventually c.run.tr (fun st' ↦ (st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧ TableClosurePost c.rt c.S c.σ0 c.slot c.m0 st'.data) ∨
      AllocAbort st') st := by
  obtain ⟨hpc, hr, hdf, h14, hsl, ⟨σ, h, cr, hgc⟩, hgi⟩ := H
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := c.S_eq
  have hcpyN : c.cpy.toNat = c.base.toNat + 680 := (frame_byte C (by decide)).2
  have hlocN : c.loc.toNat = c.base.toNat + 32 := (frame_byte C (by decide)).2
  have hfrm : ∀ o < 1384, scratchRet c.m0 c.N (c.base + BitVec.ofNat 64 o) :=
    fun o ho ↦ (frame_byte C ho).1.1
  have htnw := C.tab_noWrap
  unfold NoWrap at htnw
  have hst := stk_tab C
  unfold Apart at hst
  rw [C.stk_toNat, show (stackRegion c.m0 c.N).2 = c.N + 8 from rfl] at hst
  -- `b6`: `memcpy(loc, cpy, 648)`, the giant step in R15.
  let ret6 := (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  have hwf6 := cpEnv_wf C cr ret6
  refine run_blkRo C.ok.toOk [1] (b6_in_code.trans hp.1 (List.cons_ne_nil _ _)) q6_ro hwf6 rfl
    (.cons (C.frIn (by decide)) (.cons (C.ok.has_got NewProof.memcpy_rt (by decide) (by decide)) .nil)) (fun _ _ ↦ rfl) hpc
    (cpEnv_match cr hr ret6) fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q6_exit] at hpc1
  obtain ⟨hrsp1, hrdi1, hrsi1, hrdx1, hrbx1, hr121, hr151, hk1⟩ := q6_regs
  obtain ⟨cr1, ag1⟩ := blk_step C cr hm1 hwf6 rfl rfl (hi := 8) (by decide) fun w hw ↦ by
    rw [q6_mem, List.mem_singleton] at hw; subst hw; exact ⟨rfl, by decide⟩
  have ersp1 : rspOf st1.data = c.base :=
    (hm1.regs _ _ hrsp1).trans ((ptr_eval (rs := [(gotAddr "memcpy", 8)]) 0).trans
      (LogMissProof.add_zero' _))
  have hag1 : ∀ q, ¬ (InLoc c q ∨ InRange c.tab tableBytes q) →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ ag1 q fun ⟨h1, h2⟩ ↦
    hq (.inl (by rw [C.inLoc_iff]; omega))
  have hgc1 : GPowAt st1.data.dmem c.cpy h babyTable := hgc.of_agree fun q hq ↦ ag1 q fun ⟨h1, h2⟩ ↦ by
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      have hi' : i < 648 := hi
      rw [add_off, (frame_byte C (j := 680 + i) (by omega)).2] at h1 h2
      omega
    · exact cr.blk_not_stk C hq (by rw [C.stk_iff]; omega)
  have e151 : reg st1.data .r15 = reg st.data .rax := hm1.regs _ _ hr151
  have e141 : reg st1.data .r14 = c.tab := (hm1.regs _ _ (hk1 .r14 (by simp))).trans h14
  refine memcpy_call C cr1 (hno := fun i hi ↦ cr1.stk_not_own C (by rw [add_off]; exact hfrm _ (by omega))) ersp1 (hdf1.trans hdf) (dst := c.loc) (src := c.cpy) (n := 648)
    ((hm1.regs _ _ hrdi1).trans (ptr_eval (rs := [(gotAddr "memcpy", 8)]) 32))
    ((hm1.regs _ _ hrsi1).trans (ptr_eval (rs := [(gotAddr "memcpy", 8)]) 680))
    (by rw [show reg st1.data .rdx = _ from hm1.regs _ _ hrdx1]; rfl)
    (fun i hi ↦ cr1.stk_mapped C (by rw [add_off]; exact hfrm _ (by omega)))
    (fun i hi ↦ cr1.stk_mapped C (by rw [add_off]; exact hfrm _ (by omega)))
    (by unfold NoWrap; rw [hlocN]; omega) (by unfold NoWrap; rw [hcpyN]; omega)
    (by unfold Apart; rw [hcpyN, hlocN]; omega) (by unfold Apart; rw [hlocN]; omega)
    (fun q hq ↦ (C.fr_mine (o := 680) (n := 648) (by decide) q hq _).1)
    (fun q hq ↦ (C.fr_mine (o := 32) (n := 648) (by decide) q hq _).2) (.inl (by rw [hlocN]; omega)) hpc1 fun st2 hpc2 hrsp2 hdf2 hsv2 hk2 hcp2 hso2 ↦ ?_
  have hag2 : ∀ q, ¬ (InLoc c q ∨ InRange c.tab tableBytes q) →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦
    hso2 q (fun h ↦ hq (.inl (loc_of_frame C (o := 32) (by decide) h)))
      (fun h ↦ hq (.inl (loc_of_scratch C ersp1 h)))
  have cr2 : CCarry c σ (h.blocks babyTable) st2.data :=
    cr1.write C hk2 fun q hq ↦ hso2 q (fun h' ↦ hq (.inl (loc_of_frame C (o := 32) (by decide) h')))
      (fun h' ↦ hq (.inl (loc_of_scratch C ersp1 h')))
  have hgl2 : GPowAt st2.data.dmem c.loc h babyTable :=
    NewProof.GPowAt.of_copy hgc1 hcp2 fun q hq ↦ hso2 q
      (fun hin ↦ cr1.blk_not_stk C hq (ExtendProof.scratchRet_of_scratch
        (C.loc_scratch (loc_of_frame C (o := 32) (by decide) hin))))
      (fun hs ↦ cr1.blk_not_stk C hq (ExtendProof.scratchRet_of_scratch
        (C.loc_scratch (loc_of_scratch C ersp1 hs))))
  have hsl2 := keep_slot C hag2 (keep_slot C hag1 hsl)
  -- `b7`: `memcpy(TABLE, loc, 648)`.
  let ret7 := (Host.addrOf (k + b7Offset + b7.length)).toBitVec
  have hwf7 := frEnv_wf C cr2 ret7
  have hm7 : Match (frEnv c st2.data ret7) cp2S st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp2.trans (ptr_eval (rs := []) 8).symm,
      (hsv2 .r12 rfl).trans ((hm1.regs _ _ hr121).trans rfl), trivial⟩ trivial trivial trivial
  refine run_blk C.ok.toOk (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) q7.run hwf7 (.cons (C.frIn (by decide)) .nil) (fun _ _ ↦ rfl)
    (by rw [hpc2, Nat.add_assoc, b6_next]) hm7 fun st3 hm3 hpc3 hdf3 ↦ ?_
  rw [q7_exit] at hpc3
  obtain ⟨hrsp3, hrdi3, hrsi3, hrdx3, hr123, hk3⟩ := q7_regs
  obtain ⟨cr3, ag3⟩ := blk_step C cr2 hm3 hwf7 rfl rfl (hi := 8) (by decide) fun w hw ↦ by
    rw [q7_mem, List.mem_singleton] at hw; subst hw; exact ⟨rfl, by decide⟩
  have ersp3 : rspOf st3.data = c.base :=
    (hm3.regs _ _ hrsp3).trans ((ptr_eval (rs := []) 0).trans (LogMissProof.add_zero' _))
  have hag3 : ∀ q, ¬ (InLoc c q ∨ InRange c.tab tableBytes q) →
      st3.data.dmem.get? q = st2.data.dmem.get? q := fun q hq ↦ ag3 q fun ⟨h1, h2⟩ ↦
    hq (.inl (by rw [C.inLoc_iff]; omega))
  have hgl3 : GPowAt st3.data.dmem c.loc h babyTable := hgl2.of_agree fun q hq ↦ ag3 q fun ⟨h1, h2⟩ ↦ by
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      have hi' : i < 648 := hi
      rw [add_off, (frame_byte C (j := 32 + i) (by omega)).2] at h1 h2
      omega
    · exact cr2.blk_not_stk C hq (by rw [C.stk_iff]; omega)
  have e143 : reg st3.data .r14 = c.tab :=
    (hm3.regs _ _ (hk3 .r14 (by simp))).trans ((hsv2 .r14 rfl).trans e141)
  have e153 : reg st3.data .r15 = reg st.data .rax :=
    (hm3.regs _ _ (hk3 .r15 (by simp))).trans ((hsv2 .r15 rfl).trans e151)
  refine memcpy_call C cr3 (hno := fun i hi ho ↦ C.g_not_fresh' (inRange_off0 (by simp only [tableBytes]; omega)) (cr3.own_fresh ho)) ersp3 (hdf3.trans hdf2) (dst := c.tab)
    (src := c.loc) (n := 648) ((hm3.regs _ _ hrdi3).trans ((hsv2 .r14 rfl).trans e141))
    ((hm3.regs _ _ hrsi3).trans ((hsv2 .rbx rfl).trans ((hm1.regs _ _ hrbx1).trans
      (ptr_eval (rs := [(gotAddr "memcpy", 8)]) 32))))
    (by rw [show reg st3.data .rdx = _ from hm3.regs _ _ hrdx3]; rfl)
    (fun i hi ↦ cr3.tab_mapped C i (by simp only [tableBytes]; omega))
    (fun i hi ↦ cr3.stk_mapped C (by rw [add_off]; exact hfrm _ (by omega)))
    (by unfold NoWrap; simp only [tableBytes] at htnw; omega) (by unfold NoWrap; rw [hlocN]; omega)
    (by unfold Apart; rw [hlocN]; simp only [tableBytes] at hst; omega)
    (by unfold Apart; simp only [tableBytes] at hst; omega)
    (fun q hq ↦ (C.fr_mine (o := 32) (n := 648) (by decide) q hq _).1)
    (fun q hq ↦ (C.self q (.inr (inRange_mono hq (by decide))) _).2) (by simp only [tableBytes] at hst; omega) hpc3 fun st4 hpc4 hrsp4 hdf4 hsv4 hk4 hcp4 hso4 ↦ ?_
  have hag4 : ∀ q, ¬ (InLoc c q ∨ InRange c.tab tableBytes q) →
      st4.data.dmem.get? q = st3.data.dmem.get? q := fun q hq ↦
    hso4 q (fun h ↦ hq (.inr (inRange_mono h (by decide))))
      (fun h ↦ hq (.inl (loc_of_scratch C ersp3 h)))
  have cr4 : CCarry c σ (h.blocks babyTable) st4.data :=
    cr3.write C hk4 fun q hq ↦ hso4 q (fun h' ↦ hq (.inr (.inr (.inr (inRange_mono h' (by decide))))))
      (fun h' ↦ hq (.inl (loc_of_scratch C ersp3 h')))
  have hgt4 : GPowAt st4.data.dmem c.tab h babyTable :=
    NewProof.GPowAt.of_copy hgl3 hcp4 fun q hq ↦ hso4 q
      (fun hin ↦ cr3.g_not_blk C (.inr (inRange_mono hin (by decide))) hq)
      (fun hs ↦ cr3.blk_not_stk C hq (ExtendProof.scratchRet_of_scratch
        (C.loc_scratch (loc_of_scratch C ersp3 hs))))
  have hsl4 := keep_slot C hag4 (keep_slot C hag3 hsl2)
  have e144 : reg st4.data .r14 = c.tab := (hsv4 .r14 rfl).trans e143
  have e154 : reg st4.data .r15 = reg st.data .rax := (hsv4 .r15 rfl).trans e153
  have ersp4 : rspOf st4.data = c.base + 8#64 := hrsp4
  -- `b8`: the giant step at `TABLE + 648`, the pops, `ret`.
  have htab648 : (c.tab + BitVec.ofNat 64 648).toNat = c.tab.toNat + 648 :=
    toNat_add_of_lt (by simp only [tableBytes] at htnw; omega)
  let env8 := frameEnv c.m0 st4.data 1376 [(c.tab, 656)]
  have hwf8 : env8.WF := by
    refine Env.wf_of ⟨⟨fun o ho ↦ cr4.stk_mapped C (hfrm o (by omega)),
        by show c.base.toNat + (1376 + 8) ≤ 2 ^ 64; omega⟩,
      ⟨fun i hi ↦ cr4.tab_mapped C i (by simp only [tableBytes]; omega),
        by show c.tab.toNat + 656 ≤ 2 ^ 64; simp only [tableBytes] at htnw; omega⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he
    subst he
    show c.base.toNat + (1376 + 8) ≤ c.tab.toNat ∨ c.tab.toNat + 656 ≤ c.base.toNat
    simp only [tableBytes] at hst
    omega
  have hm8 : Match env8 retS st4.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨ersp4.trans rfl, by
      show reg st4.data .r14 = c.tab + BitVec.ofInt 64 0
      rw [e144, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩ trivial trivial
      trivial
  refine run_blk C.ok.toOk (b8_in_code.trans hp.1 (List.cons_ne_nil _ _)) q8.run hwf8 (.cons (C.frIn (by decide)) (.cons (.of_mine fun i hi ↦ C.self _ (.inr (inRange_off0 hi))) .nil))
    (fun _ h ↦ by rw [q8_exit] at h; cases h) (by rw [hpc4, Nat.add_assoc, b7_next]) hm8
    fun st5 hm5 hpc5 hdf5 ↦ .done _ (.inl ?_)
  rw [q8_exit] at hpc5
  simp only [PcOk] at hpc5
  obtain ⟨hrsp5, hsv8⟩ := q8_regs
  have hso5 : ∀ q, ¬ InRange (c.tab + BitVec.ofNat 64 648) 8 q →
      st5.data.dmem.get? q = st4.data.dmem.get? q := fun q hq ↦
    hm5.get?_mem0 hwf8 fun ⟨w, hw, b, sz, hbw, h1, h2⟩ ↦ hq (by
      rw [q8_mem, List.mem_singleton] at hw
      subst hw
      cases hbw
      simp only at h1 h2
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [htab648]; simp only [tableBytes] at htnw; omega),
        htab648]
      omega)
  have hG5 : ∀ q, InRange (c.tab + BitVec.ofNat 64 648) 8 q → InRange c.tab (giantOff + 8) q :=
    fun q hq ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [htab648]; simp only [tableBytes] at htnw; omega),
        htab648] at hq
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by simp only [tableBytes, giantOff] at htnw ⊢; omega)]
      simp only [giantOff]
      omega
  have cr5 : CCarry c σ (h.blocks babyTable) st5.data :=
    cr4.write C (hm5.kept hwf8) fun q hq ↦ hso5 q fun h' ↦ hq (.inr (.inr (.inr (hG5 q h'))))
  have hgt5 : GPowAt st5.data.dmem c.tab h babyTable := hgt4.of_agree fun q hq ↦ hso5 q fun h' ↦
    hq.elim
      (fun hq ↦ by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [htab648]; simp only [tableBytes] at htnw; omega),
          htab648] at h'
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by simp only [tableBytes, gpowBytes] at htnw ⊢; omega)]
          at hq
        simp only [gpowBytes] at hq
        omega)
      (cr4.g_not_blk C (.inr (hG5 q h')))
  have hsl5 : WordAt st5.data.dmem c.slot 8 0 :=
    keep_slot C (fun q hq ↦ hso5 q fun h' ↦ hq (.inr (by
      have := hG5 q h'
      exact inRange_mono this (by decide)))) hsl4
  have hwg : WordAt st5.data.dmem (c.tab + BitVec.ofNat 64 giantOff) 8 giantStep.lane.toNat := by
    have hw := wordAt_write hm5 (r := 1) (o := 648) rfl (by decide) q8_w
    rwa [show ((Sym.reg .r15).eval env8).toNat = giantStep.lane.toNat by
      show (reg st4.data .r15).toNat = _
      rw [e154, ← hgi]
      rfl] at hw
  -- The registers.
  have hload : ∀ x ∈ saved, reg st5.data x.2 = reg c.m0 x.2 := fun x hx ↦ by
    rw [show reg st5.data x.2 = _ from hm5.regs _ _ (hsv8 x hx)]
    show env8.load 0 x.1 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, show env8.base 0 = c.base from rfl,
      Env.ofMachine_mem0, (cr4.saves x hx).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsv : ∀ r, calleeSaved r = true → st5.data.regs.get64 r = c.m0.regs.get64 r := by
    intro r hr'
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr' <;>
      first
      | exact hload (1328, .rbx) (by simp [saved]) | exact hload (1368, .rbp) (by simp [saved])
      | exact hload (1336, .r12) (by simp [saved]) | exact hload (1344, .r13) (by simp [saved])
      | exact hload (1352, .r14) (by simp [saved]) | exact hload (1360, .r15) (by simp [saved])
  have hstk := ProverX64V3Clmul.Runtime.StackOk.mono C.rtpre.1 (S' := closureFrame)
    (by simp only [closureFrame]; omega)
  refine ⟨hpc5.trans (load_ret (rest := [(c.tab, 656)]) hstk cr4.ret),
    (hm5.regs _ _ hrsp5).trans (frame_add (m0 := c.m0) 1376 8),
    hdf5.trans hdf4, σ, h,
    IndexNewProof.rtPost_of_frame hsv (cr5.fr.mono (fun _ h ↦ h) fun _ h ↦ h.elim) ?_
      (fun q hq _ _ ↦ cr5.g_mapped C hq), hsl5,
    ⟨hgt5, hwg, cr5.live,
      ⟨fun r hr ↦ cr5.disj.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)),
        cr5.disj.2.sublist ((List.Sublist.refl _).cons _ |>.cons _)⟩,
      fun r hr ↦ cr5.constsOff C (o := 32) (n := 8) (by decide) (by decide)
        (L := h.blocks babyTable) (fun b hb ↦ hb) r (List.mem_cons_of_mem _ hr)⟩,
    fun q ⟨r, hr, hq⟩ ↦ by
      rw [List.mem_singleton] at hr; subst hr; exact cr5.g_not_own C (.inl hq),
    fun q ⟨r, hr, hq⟩ ↦ by
      rw [List.mem_singleton] at hr; subst hr; exact cr5.g_not_own C (.inr hq),
    cr5.swap, fun b hb ↦ ⟨(cr5.live b hb).2.1, (cr5.live b hb).2.2, fun i hi ↦
      ⟨(cr5.fresh b hb i hi).elim .inl fun h' ↦ .inr (.inl h'),
        cr5.blk_not_own ⟨b, hb, inRange_off0 hi⟩, cr5.blk_not_stk C ⟨b, hb, inRange_off0 hi⟩⟩⟩,
    cr5.hole⟩
  rintro p (h' | h' | h')
  · exact .inl h'
  · exact h'.elim (fun h' ↦ .inr (.inl h')) fun h' ↦ .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr h'))

end

end ProverX64V3Clmul.Hints.ClosureProof
