module

public import ProverX64V3Clmul.Hints.New.Tail

/-!
# `GPow::new`: growth, the copy out, the return

- `grow_step`: `b29` (`upto / 64 ≥ 1`?), then `extend` (`b33`, `b34`) or not: at `b30` the local
  `GPow` holds `GPow.new upto` (`AtCopy`).
- `copy_ret`: `b30` (`memcpy(out, GPow, 648)`), `b31` (the pops, `ret`): the contract's outcome.
-/

namespace ProverX64V3Clmul.Hints.NewProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowNew ProverAsm.FieldE
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim wordAt_write load_word
  shr6_eval ult_ofNat not_inRange_of_apart)

@[expose] public section

variable [Host]

/-- The upto argument's table. -/
abbrev tNew (c : NCall) : GPow := GPow.new (reg c.m0 .rsi).toNat

/-- **At `b30`**: the local `GPow` holds `GPow.new upto` in the blocks the run handed out. -/
structure AtCopy (k : Nat) (c : NCall) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b30Offset)
  rsp : rspOf st.data = c.base + 8#64
  df : st.data.df = false
  carry : ∃ σ h, NCarry c σ (h.blocks (tNew c)) st.data ∧ GPowAt st.data.dmem c.loc h (tNew c) ∧
    reg st.data .rbx = c.out ∧ ∀ r ∈ [Reg64.rbp, .r12, .r13], reg st.data r = reg c.m0 r

/-- **The contract's outcome.** -/
def Done (c : NCall) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ GPowNewPost c.rt c.S c.σ0 c.m0 st.data

end

public section

variable [Host] {k : Nat} {c : NCall}

omit [Host] in
/-- The local `GPow`'s strides' length, at the frame's `144`. -/
theorem len_word [Host] {d : DataMem} {h : GPowHdr} {t : GPow} (hg : GPowAt d c.loc h t) :
    WordAt d (c.base + BitVec.ofNat 64 144) 8 t.strides.size := by
  have := hg.1.2.2.1
  rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, loc_off] at this

/-- `GPow::extend(self, n)` under the run `R`, its stops in `Stp`. -/
@[expose] def ExtendIn (R : RunCfg) (Stp : MachineState → Prop) (S n : Nat) : Prop :=
  ∀ σ h t, R.FnS Stp (S + extendFrame) (Kraken.label! gpowExtendLabel)
    (fun m ↦ (GPowPre R.rt (S + extendFrame) σ h t m ∧ (reg m .rsi).toNat = n) ∧
      (∀ q, InRange (reg m .rdi) gpowBytes q → R.Mine q) ∧ ∀ q, ConstByte q → ∀ d, R.Rd d q)
    (fun m m' ↦ ∃ σ' h', GPowPost R.rt (S + extendFrame) σ σ' (reg m .rdi) h h' t
      (t.extend (reg m .rsi).toNat) (fun _ ↦ False) none none m m')

/-- **From `b29` to `b30`**, `extend` called, which may stop, if `upto / 64 ≥ 1`. -/
theorem grow_step (hp : Placed code k) (C : NCtx c) {Stp : MachineState → Prop}
    (hext : ExtendIn c.run Stp c.T (reg c.m0 .rsi).toNat)
    {st : MachineState} (H : AtGP k c st) :
    Eventually c.run.tr (fun st' ↦ Stp st' ∨ AtCopy k c st') st := by
  obtain ⟨hpc, hrsp, hdf, σ, h, cr, hgp, hrbx, hr14, hkeep⟩ := H
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := c.S_eq
  let ret29 := (Host.addrOf (k + b29Offset + b29.length)).toBitVec
  have hwf := frEnv_wf C cr ret29
  refine run_blk C.ok.toOk (b29_in_code.trans hp.1 (List.cons_ne_nil _ _)) q29.run hwf (.cons C.frIn .nil)
    (fun _ h ↦ by rw [q29_exit] at h; cases h) hpc (frEnv_match hrsp ret29) fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q29_exit] at hpc1
  simp only [PcOk] at hpc1
  obtain ⟨hrsp1, hkr1⟩ := q29_regs
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf q29_mem
  have hlen : (Sym.load 0 144 8).eval (frEnv c st.data ret29) = BitVec.ofNat 64 1 :=
    load_word (len_word hgp)
  have hc : (SBool.cmp .ult .W64 (.bin .shr .W64 (.reg .r14) (.lit 6)) (.load 0 144 8)).not.eval
      (frEnv c st.data ret29) = decide (1 ≤ (reg c.m0 .rsi).toNat / 64) := by
    simp only [SBool.eval]
    rw [shr6_eval, hlen, show (frEnv c st.data ret29).regs .r14 = reg st.data .r14 from rfl, hr14,
      ExtendProof.ult_ofNat (by have := (reg c.m0 .rsi).isLt; omega) (by decide)]
    by_cases h1 : 1 ≤ (reg c.m0 .rsi).toNat / 64
    · rw [decide_eq_false (by omega : ¬ (reg c.m0 .rsi).toNat / 64 < 1), decide_eq_true h1]; rfl
    · rw [decide_eq_true (by omega : (reg c.m0 .rsi).toNat / 64 < 1), decide_eq_false h1]; rfl
  rw [hc] at hpc1
  have er : ∀ r ∈ [Reg64.rbx, .r14, .r15, .rbp, .r12, .r13], reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs _ _ (hkr1 r hr)
  have ersp1 : rspOf st1.data = c.base + 8#64 := (hm1.regs _ _ hrsp1).trans ((ptr_eval 8).trans rfl)
  have cr1 : NCarry c σ (h.blocks base) st1.data :=
    cr.write C (fun q hq ↦ by rw [hd1]; exact hq) fun q _ ↦ by rw [hd1]
  by_cases hgrow : 1 ≤ (reg c.m0 .rsi).toNat / 64
  · -- `extend(GPow, upto)`.
    simp only [hgrow, decide_true, ↓reduceIte] at hpc1
    have hte : tNew c = base.extend (reg c.m0 .rsi).toNat := by
      have hs : base.strides.size ≤ (reg c.m0 .rsi).toNat / stride := by
        simp only [base, List.size_toArray, List.length_cons, List.length_nil, stride_eq]; omega
      show base.growTo _ = _
      simp only [GPow.growTo, hs, ↓reduceIte]
    let ret33 := (Host.addrOf (k + b33Offset + b33.length)).toBitVec
    have hwf1 := frEnv_wf C cr1 ret33
    refine run_blk C.ok.toOk (b33_in_code.trans hp.1 (List.cons_ne_nil _ _)) q33.run hwf1 (.cons C.frIn .nil) (fun _ _ ↦ rfl)
      (hpc1.trans (by rw [hp.label label_27_at, label_27_eq])) (frEnv_match ersp1 ret33)
      fun st2 hm2 hpc2 hdf2 ↦ ?_
    rw [q33_exit] at hpc2
    obtain ⟨hrsp2, hrdi2, hrsi2, hkr2⟩ := q33_regs
    obtain ⟨cr2, ag2⟩ := blk_step C cr1 hm2 hwf1 rfl rfl (lo := 0) (hi := 0) (by decide) fun w hw ↦ by
      rw [q33_mem, List.mem_singleton] at hw; subst hw; exact ⟨rfl, .inl (by decide)⟩
    have ersp2 : rspOf st2.data = c.base :=
      (hm2.regs _ _ hrsp2).trans ((ptr_eval (rs := []) 0).trans (BitVec.add_zero _))
    have erdi2 : reg st2.data .rdi = c.loc := (hm2.regs _ _ hrdi2).trans (ptr_eval (rs := []) 128)
    have ersi2 : reg st2.data .rsi = reg c.m0 .rsi :=
      (hm2.regs _ _ hrsi2).trans ((er .r14 (by simp)).trans hr14)
    have hgp2 : GPowAt st2.data.dmem c.loc h base := GPowAt.of_agree hgp fun q hq ↦ by
      rw [← hd1]
      rcases hq with hq | hq
      · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
        simp only [gpowBytes] at hi
        rw [loc_off i]
        exact ag2 _ (.inl (frame_byte C (by omega)).1) (avoid_off C (by omega) (by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (dsimp only; omega)))
      · exact ag2 q (.inr hq) (cr1.avoid C hq (by decide))
    have hpre : GPowPre c.rt (c.T + extendFrame) σ h base st2.data := by
      refine ⟨cr2.rtPre C ersp2, hdf2.trans (hdf1.trans hdf), by rw [ersp2, hb]; have := C.align; omega,
        cr2.consts C ersp2, by rw [erdi2]; exact hgp2, base_inv, ?_, ?_⟩
      · rw [erdi2]
        exact cr2.heapOk C ersp2 (o := 128) (n := 648) (by decide) (by decide) (by decide)
          (List.Sublist.refl _)
      · rw [erdi2]
        exact cr2.constsOff C (o := 128) (n := 648) (by decide) (by decide) fun b h ↦ h
    refine fnS_then hpc2 (hext σ h base) ⟨⟨hpre, congrArg BitVec.toNat ersi2⟩, by rw [erdi2]; exact C.fr_mine (by decide), C.rd⟩
      (C.onStk ersp2 (Nat.le_refl _)) (fun st3 hpc3 hrsp3 hpost ↦ ?_)
      fun st' hs ↦ .done _ (.inl hs)
    obtain ⟨σ', h', hdf3, hrt, hown, hgp3, hswap, hmv, -, -, hdisj, hhk3⟩ := hpost
    simp only [erdi2, ersi2] at hrt hown hgp3 hswap hmv hdisj
    have hpos : ∀ b ∈ h'.blocks (base.extend (reg c.m0 .rsi).toNat), 0 < b.2 :=
      fun b hb' ↦ growTo_pos hgp3 hb'
    rw [← hte] at hgp3 hswap hmv hdisj hpos
    have hswap' : LiveSwap σ σ' (h.blocks base) (h'.blocks (tNew c)) := by
      simpa [tableNew] using hswap
    have hlive : BlocksLive σ' st3.data.dmem (h'.blocks (tNew c)) := fun b hb' ↦
      have hl := (hswap' b).2 (.inr hb')
      ⟨hl, (hrt.2.2.1.2.2 b hl).1, (hrt.2.2.1.2.2 b hl).2.1⟩
    have cr3 := cr2.call (P := []) (O := h.blocks base) (N := h'.blocks (tNew c)) (Q := []) C ersp2 hrt (fun _ h ↦ ⟨h, .inr (.inl h)⟩)
      (fun q hq ↦ by
        rcases hq with hq | hq | hq
        · exact .inl ⟨by
            obtain ⟨i, hi, rfl⟩ := inRange_elim hq
            simp only [gpowBytes] at hi
            rw [C.inLoc_iff, loc_off, fr_off C (by omega)]; omega,
            hown q ⟨_, List.mem_singleton_self _, hq⟩⟩
        · exact .inr hq
        · exact hq.elim) (by simp) hlive hswap' hmv hdisj.2
      hpos hhk3
    let ret34 := (Host.addrOf (k + b34Offset + b34.length)).toBitVec
    have cr3' : NCarry c σ' (h'.blocks (tNew c)) st3.data := by simpa using cr3
    have ersp3 : rspOf st3.data = c.base + 8#64 := by rw [hrsp3, ersp2]
    have hwf3 := frEnv_wf C cr3' ret34
    refine run_blk C.ok.toOk (b34_in_code.trans hp.1 (List.cons_ne_nil _ _)) q34.run hwf3 (.cons C.frIn .nil)
      (fun _ h ↦ by rw [q34_exit] at h; cases h)
      (by rw [hpc3, Nat.add_assoc, b33_next]) (frEnv_match ersp3 ret34) fun st4 hm4 hpc4 hdf4 ↦ ?_
    rw [q34_exit] at hpc4
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 q34_mem
    have er4 : ∀ r ∈ [Reg64.rbx, .r14, .r15, .rbp, .r12, .r13], reg st4.data r = reg st3.data r :=
      fun r hr ↦ hm4.regs _ _ (q34_regs.2 r hr)
    have ersp4 : rspOf st4.data = c.base + 8#64 :=
      (hm4.regs _ _ q34_regs.1).trans (ptr_eval (rs := []) 8)
    have hsv : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13], reg st3.data r = reg st.data r := fun r hr ↦ by
      have h1 := hrt.1.1 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> rfl)
      exact h1.trans ((hm2.regs _ _ (hkr2 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))).trans
        (er r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)))
    refine .done _ (.inr ⟨hpc4.trans (by rw [hp.label label_28_at, label_28_eq]),
      ersp4, hdf4.trans hdf3, σ', h',
      cr3'.write C (fun q hq ↦ by rw [hd4]; exact hq) (fun q _ ↦ by rw [hd4]),
      by rw [hd4]; exact hgp3, ?_, fun r hr ↦ ?_⟩)
    · rw [er4 _ (by simp), hsv _ (by simp), hrbx]
    · rw [er4 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto),
        hsv _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)]
      exact hkeep r hr
  · -- No growth: `base`.
    simp only [hgrow, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hte : tNew c = base := by
      have hs : ¬ base.strides.size ≤ (reg c.m0 .rsi).toNat / stride := by
        simp only [base, List.size_toArray, List.length_cons, List.length_nil, stride_eq]; omega
      show base.growTo _ = _
      simp only [GPow.growTo, hs, ↓reduceIte]
    refine .done _ (.inr ⟨hpc1.trans (by rw [Nat.add_assoc, b29_next]), ersp1, hdf1.trans hdf, σ, h,
      hte ▸ cr1, by rw [hte, hd1]; exact hgp, (er .rbx (by simp)).trans hrbx, fun r hr ↦ ?_⟩)
    rw [er r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)]
    exact hkeep r hr

end

end ProverX64V3Clmul.Hints.NewProof
