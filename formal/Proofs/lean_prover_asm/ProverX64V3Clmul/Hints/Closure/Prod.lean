module

public import ProverX64V3Clmul.Hints.Closure.Turn

/-!
# `TABLE`'s closure: the product `g^j` and its home slot (`b13`)

`prod_step`: from `b13` with `j / 64` in R13: `y = g^j`, the product of `strides[j / 64]` and
`first[j % 64]` (the lookup in region 1), in RSI; its mix in R8, its home slot in `index` in R13,
the mask in RCX, the slot count in RDI; on to `b14`. Region 0 is the frame's first 160 bytes, below
the first powers at its `168`.
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.HintsGPowClosure02
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim apart_of_pred load_word
  alignAt_eval align_eval)
open ProverX64V3Clmul.Hints (wordAt_of_kword apart_symm)

public section

variable [Host] {k : Nat} {c : CCall}

/-- **`b13`**: `y = g^j` in RSI, its mix in R8, its home slot in R13, the mask in RCX, the slot
count in RDI; on to `b14`. -/
theorem prod_step (hp : Placed code k) (C : CCtx c) {j : Nat} (hj : j < 131072)
    {σ : RtState} {h : GPowHdr} {d0 : MachineData} (cr : CCarry c σ (h.blocks (tAt j)) d0)
    (hg : GPowAt d0.dmem c.loc h (tAt j)) (h27 : WordAt d0.dmem (c.base + BitVec.ofNat 64 8) 8 27)
    {st : MachineState} {R : MachineState → Prop} (H : HAt k c j b13Offset d0 st)
    (hr13 : reg st.data .r13 = BitVec.ofNat 64 (j / 64))
    (cont : ∀ y st', FindProof.kOf y = (tAt j).pow j → HAt k c j b14Offset d0 st' →
      reg st'.data .rsi = y → reg st'.data .r8 = FindProof.mixB y →
      reg st'.data .r13 = BitVec.ofNat 64 (FindProof.homeOf (LogMissProof.idxOf h (tAt j)) y) →
      reg st'.data .rcx = BitVec.ofNat 64 ((LogMissProof.idxOf h (tAt j)).n - 1) →
      reg st'.data .rdi = BitVec.ofNat 64 (LogMissProof.idxOf h (tAt j)).n →
      Eventually c.run.tr R st') :
    Eventually c.run.tr R st := by
  obtain ⟨hinv, hcovU⟩ := tAt_inv j (by omega)
  set t := tAt j with ht
  have hcov : j / 64 < t.strides.size :=
    (GPow.covers_iff _ _).mp (covers_of hcovU (show j ≤ 131071 by omega))
  have hco := co_at cr hg hinv
  set ci := LogMissProof.idxOf h t with hci
  have hcin : ci.n = t.index.slots.size := rfl
  have hcit : ci.tags = h.index.tags := rfl
  obtain ⟨w40, w48, w64, w72, w88, w96⟩ := gp_words hg
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq
  have hnle := hco.n_le
  have hn2 := hco.n_pos
  have hfrm : ∀ o < 1384, scratchRet c.m0 c.N (c.base + BitVec.ofNat 64 o) :=
    fun o ho ↦ (frame_byte C ho).1.1
  have hfrF : ∀ o < 1384, ¬ Fresh0 c (c.base + BitVec.ofNat 64 o) :=
    fun o ho ↦ C.stk_not_fresh (hfrm o ho)
  have cr0 := cr.congr C H.mem
  have hbp : reg st.data .rbp = FindProof.mixMul := H.regs.rbp
  -- `b13`: `g^j`, the product of `strides[j / 64]` and `first[j % 64]`, its home slot.
  have hi64 : j % 64 < 64 := Nat.mod_lt _ (by decide)
  have hsb : (h.strides, 8 * h.cap.toNat) ∈ h.blocks t := by simp [GPowHdr.blocks]
  have hsnw : NoWrap h.strides (8 * h.cap.toNat) := (cr.live _ hsb).2.2
  have hcap : t.strides.size ≤ h.cap.toNat := hg.1.2.2.2
  have hlm : lookupLabel ∈ lookupLabels := by simp [lookupLabels, lookupLabel]
  have hal := (C.consts.1 lookupLabel hlm).2.1
  have hLnw : NoWrap (addrOf lookupLabel) 16 := (C.consts.1 lookupLabel hlm).2.2.1
  have hlk := cr0.lookup C hlm
  have hsw : WordAt st.data.dmem (h.strides + BitVec.ofNat 64 (8 * (j / 64))) 8
      (t.strides[j / 64]'hcov).lane.toNat := by rw [H.mem]; exact hg.2.2.1 _ hcov
  have hfi : j % 64 < t.first.size := by rw [hg.2.2.2.2.2.1]; exact hi64
  have efst : c.loc + BitVec.ofNat 64 (firstOff + 8 * (j % 64)) =
      c.base + BitVec.ofNat 64 (168 + 8 * (j % 64)) := by
    rw [show c.loc = c.base + BitVec.ofNat 64 32 from rfl, add_off,
      show 32 + (firstOff + 8 * (j % 64)) = 168 + 8 * (j % 64) by simp only [firstOff]; omega]
  have hfw : WordAt st.data.dmem (c.base + BitVec.ofNat 64 (168 + 8 * (j % 64))) 8
      (t.first[j % 64]'hfi).lane.toNat := by rw [H.mem, ← efst]; exact hg.2.2.2.2.2.2 _ hfi
  have h27' : WordAt st.data.dmem (c.base + BitVec.ofNat 64 8) 8 27 := by rw [H.mem]; exact h27
  have hefr : ∀ o < 8, Fresh0 c (h.strides + BitVec.ofNat 64 (8 * (j / 64)) + BitVec.ofNat 64 o) :=
    fun o ho ↦ by rw [add_off]; exact cr.fresh _ hsb _ (by dsimp only; omega)
  have hlkC : ∀ o < 16, ConstByte (addrOf lookupLabel + BitVec.ofNat 64 o) :=
    fun o ho ↦ .inl ⟨lookupLabel, hlm, inRange_off0 ho⟩
  have hsnw' := hsnw
  have hLnw' := hLnw
  unfold NoWrap at hsnw' hLnw'
  have hsj : (h.strides + BitVec.ofNat 64 (8 * (j / 64))).toNat = h.strides.toNat + 8 * (j / 64) :=
    toNat_add_of_lt (by omega)
  have hfj : (c.base + BitVec.ofNat 64 (168 + 8 * (j % 64))).toNat =
      c.base.toNat + (168 + 8 * (j % 64)) := toNat_add_of_lt (by omega)
  have hfjnw : NoWrap (c.base + BitVec.ofNat 64 (168 + 8 * (j % 64))) 8 := by
    unfold NoWrap; rw [hfj]; omega
  have hfjS : ∀ o < 8, scratchRet c.m0 c.N
      (c.base + BitVec.ofNat 64 (168 + 8 * (j % 64)) + BitVec.ofNat 64 o) :=
    fun o ho ↦ by rw [add_off]; exact hfrm _ (by omega)
  set env := Env.ofMachine st.data [(c.base, 160), (addrOf lookupLabel, 16),
    (h.strides + BitVec.ofNat 64 (8 * (j / 64)), 8), (c.base + BitVec.ofNat 64 (168 + 8 * (j % 64)), 8)]
    (fun _ ↦ 0) 0 with henv
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun o ho ↦ cr0.stk_mapped C (hfrm o (by omega)),
        by show c.base.toNat + 160 ≤ 2 ^ 64; omega⟩,
      ⟨fun o ho ↦ by
        show (st.data.dmem.get? (addrOf lookupLabel + BitVec.ofNat 64 o)).isSome
        rw [hlk o (by simp [Field.Inv.spillBytes]; omega)]; rfl, hLnw⟩,
      ⟨hsw.1, by show (h.strides + BitVec.ofNat 64 (8 * (j / 64))).toNat + 8 ≤ 2 ^ 64; rw [hsj]; omega⟩,
      ⟨hfw.1, hfjnw⟩, trivial⟩
      (.cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact apart_symm (apart_of_pred (P := fun q ↦ scratchRet c.m0 c.N q) (by simp) (by simp)
          hLnw (fun o ho hq ↦ (C.const_solid (hlkC o ho)).2.2 hq) fun o ho ↦ hfrm o (by omega))
      · exact apart_of_pred (P := Fresh0 c) (by simp) (by simp)
          (by show c.base.toNat + 160 ≤ 2 ^ 64; omega) (fun o ho ↦ hfrF o (by omega)) hefr
      · show Apart c.base 160 (c.base + BitVec.ofNat 64 (168 + 8 * (j % 64))) 8
        unfold Apart; rw [hfj]; omega
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact apart_of_pred (P := Fresh0 c) (by simp) (by simp) hLnw
          (fun o ho hq ↦ C.const_not_fresh (hlkC o ho) hq) hefr
      · exact apart_of_pred (P := fun q ↦ scratchRet c.m0 c.N q) (by simp) (by simp) hLnw
          (fun o ho hq ↦ (C.const_solid (hlkC o ho)).2.2 hq) hfjS
    · intro e he
      rw [List.mem_singleton] at he
      subst he
      exact apart_symm (apart_of_pred (P := Fresh0 c) (by simp) (by simp) hfjnw
        (fun o ho ↦ C.stk_not_fresh (hfjS o ho)) hefr)
  have l40 : env.load 0 40 8 = h.strides := by
    rw [ld0 (by rw [H.mem]; exact w40), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm : Match env prS st.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨H.rsp.trans rfl, trivial⟩ ⟨rfl, trivial⟩
      ⟨alignAt_eval (base_align C (o := 8) (by simp) (by simp)), align_eval hal, trivial⟩
      ⟨?_, ?_, trivial⟩
    · show BinOp.apply .add .W64 (env.load 0 40 8) (BinOp.apply .mul .W64 (reg st.data .r13)
        (BitVec.ofNat 64 8)) = h.strides + BitVec.ofNat 64 (8 * (j / 64)) + BitVec.ofInt 64 0
      rw [l40, hr13, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
    · show BinOp.apply .add .W64 (BinOp.apply .add .W64 ((Sym.ptr 0 8).eval env)
        (BinOp.apply .mul .W64 (kLow.eval env) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 160) =
          c.base + BitVec.ofNat 64 (168 + 8 * (j % 64)) + BitVec.ofInt 64 0
      rw [kLow_eval (by omega) H.rdx, show (Sym.ptr 0 8).eval env = c.base + BitVec.ofNat 64 8 from
        rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add, show 8 + (j % 64 * 8 + 160) = 168 + 8 * (j % 64) by omega]
  refine run_blkRo C.ok.toOk [1] (b13_in_code.trans hp.1 (List.cons_ne_nil _ _)) q13_ro hwf rfl
    (.cons (C.frIn (by decide)) (.cons (C.lkIn (by simp [lookupLabels, lookupLabel]) (by decide))
      (.cons (cr0.blkIn C (o := 8 * (j / 64)) (n := 8 * h.cap.toNat) (by simp [GPowHdr.blocks]) (by omega))
        (.cons (.of_mine fun i hi ↦ C.fr_mine (o := 168 + 8 * (j % 64)) (n := 8) (by omega) _ (inRange_off0 hi)) .nil))))
    (fun _ h ↦ by rw [q13_exit] at h; cases h) H.pc hm
    fun st3 hm3 hpc3 hdf3 ↦ ?_
  obtain ⟨hrsp3, hrsi3, hr83, hr133, hrcx3, hrdi3, hk3⟩ := q13_regs
  have hd3 : st3.data.dmem = st.data.dmem := hm3.dmem_eq hwf q13_mem
  have l2 : env.load 2 0 8 = (t.strides[j / 64]'hcov).lane.toBitVec := by
    rw [show env.load 2 0 8 = _ from
        load_word (env := env) (r := 2) (off := 0) (by rw [LogMissProof.add_zero']; exact hsw),
      ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l3 : env.load 3 0 8 = (t.first[j % 64]'hfi).lane.toBitVec := by
    rw [show env.load 3 0 8 = _ from
        load_word (env := env) (r := 3) (off := 0) (by rw [LogMissProof.add_zero']; exact hfw),
      ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l08 : (Sym.load 0 8 8).eval env = 27#64 := ld0 h27'
  have l72 : env.load 0 72 8 = BitVec.ofNat 64 (2 ^ ci.e) := by
    rw [ld0 (by rw [H.mem]; exact w72)]; exact congrArg _ hco.pow
  have l72' : env.load 0 72 8 = BitVec.ofNat 64 ci.n := ld0 (by rw [H.mem]; exact w72)
  have l96 : env.load 0 96 8 = BitVec.ofNat 64 ci.n := ld0 (by rw [H.mem]; exact w96)
  set y := ProverAsm.FieldE.mul64 (t.strides[j / 64]'hcov).lane.toBitVec
    (t.first[j % 64]'hfi).lane.toBitVec with hy
  have hxs : xS.eval env = y := by
    show (ExtendProof.mulTG [.load 1 0 8, .load 1 8 8] (.load 2 0 8) (.load 3 0 8)
      (.load 0 8 8)).eval env = y
    rw [ExtendProof.eval_mulTG env (ExtendProof.vecOk_spill env (r := 1) hlk) _ _ _ l08]
    show ProverAsm.FieldE.mul64 (env.load 2 0 8) (env.load 3 0 8) = y
    rw [l2, l3]
  have hky : FindProof.kOf y = t.pow j := by
    show ProverAsm.FieldE.kOf y = _
    rw [hy, ProverAsm.FieldE.kOf_mul64, ProverAsm.FieldE.kOf_lane, ProverAsm.FieldE.kOf_lane,
      GPow.pow, stride_eq, getElem!_pos t.strides _ hcov, getElem!_pos t.first _ hfi]
  have hhome := hco.home_lt y
  have hidx : homeC.eval env = BitVec.ofNat 64 (FindProof.homeOf ci y) := by
    apply BitVec.eq_of_toNat_eq
    rw [homeC_eval hco.e_lt l72 hbp, hxs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      hco.home_eq]
  rw [q13_exit] at hpc3
  have hc13 : (SBool.not (.cmp .ult .W64 homeC (.load 0 96 8))).eval env = false := by
    show (!(CmpOp.apply .ult .W64 (homeC.eval env) (env.load 0 96 8))) = false
    rw [hidx, l96, ult_ofNat (by omega) (by omega)]
    simp [hhome]
  simp only [PcOk, hc13, Bool.false_eq_true, ↓reduceIte] at hpc3
  have er3 : rspOf st3.data = c.base + 8#64 :=
    (hm3.regs _ _ hrsp3).trans rfl
  have ersi3 : reg st3.data .rsi = y := (hm3.regs _ _ hrsi3).trans hxs
  have er83 : reg st3.data .r8 = FindProof.mixB y :=
    (hm3.regs _ _ hr83).trans ((mixC_eval hbp).trans (by rw [hxs]))
  have er133 : reg st3.data .r13 = BitVec.ofNat 64 (FindProof.homeOf ci y) :=
    (hm3.regs _ _ hr133).trans hidx
  have ercx3 : reg st3.data .rcx = BitVec.ofNat 64 (ci.n - 1) :=
    (hm3.regs _ _ hrcx3).trans ((maskC_eval l72).trans (by rw [hco.pow]))
  have erdi3 : reg st3.data .rdi = BitVec.ofNat 64 ci.n := (hm3.regs _ _ hrdi3).trans l72'
  have e3 : ∀ r ∈ [Reg64.rbx, .rdx, .rbp, .r12, .r14, .r15], reg st3.data r = reg st.data r :=
    fun r hr' ↦ hm3.regs _ _ (hk3 r hr')

  exact cont y st3 hky ⟨by rw [hpc3, Nat.add_assoc, b13_next], er3, hdf3.trans H.df,
      H.regs.keep fun r hr' ↦ e3 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; tauto),
      hd3.trans H.mem, (e3 .rdx (by simp)).trans H.rdx⟩ ersi3 er83 er133 ercx3 erdi3

end

end ProverX64V3Clmul.Hints.ClosureProof
