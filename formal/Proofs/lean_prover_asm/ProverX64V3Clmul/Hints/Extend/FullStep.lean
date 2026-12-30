module

public import ProverX64V3Clmul.Hints.Extend.RoomStep

/-!
# `GPow::extend`: a stride without room for it

`full_step`: from the loop's head with the strides full, `b7`, `b8`, `b9` (the last stride spilled
at the frame's `8`, `grow_one`), then `b10` and `b5` to `insert`'s call (`atIns_of`), then
`insert_step`.

The environments: before `grow_one` (`envH`) region 0 the frame, 1 the `GPow`, 2 the last stride;
after it (`envB`) region 2 the next stride's slot in the new block, 3 the lookup.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowExtend ProverAsm.FieldE

public section

variable [Host] {c : Call}

/-- The environment before `grow_one`. -/
abbrev envH (c : Call) (h : GPowHdr) (i : Nat) (d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(stackBelow c.m0 extendFrame, 120), (c.a, gpowBytes), (eltAt h (lastJ c i), 8)]
    (fun _ ↦ 0) ret

/-- The environment after `grow_one`. -/
abbrev envB (c : Call) (h : GPowHdr) (i : Nat) (d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(stackBelow c.m0 extendFrame, 120), (c.a, gpowBytes), (eltAt h (c.len0 + i), 8),
    (addrOf lookupLabel, 16)] (fun _ ↦ 0) ret

theorem envH_wf (C : Ctx c) {σ : RtState} {h : GPowHdr} {i : Nat} {d : MachineData}
    (cr : Carry c σ h (c.ext i) d) (hj : lastJ c i < h.cap.toNat) (ret : BitVec 64) :
    (envH c h i d ret).WF := by
  have G := cr.geo C
  have hb := C.base_toNat
  have hsb := strides_mem h (c.ext i)
  obtain ⟨-, hsm, -⟩ := cr.live _ hsb
  have e1 : (h.strides + BitVec.ofNat 64 (8 * lastJ c i)).toNat =
      h.strides.toNat + 8 * lastJ c i := eltAt_toNat G.b_nw hj
  refine Env.wf_of ⟨⟨cr.frame_mapped C, by unfold NoWrap; rw [hb]; have := G.top; omega⟩,
    ⟨cr.map, C.a_noWrap⟩, ⟨fun j hj' ↦ ?_, ?_⟩, trivial⟩ ?_
  · rw [add_off]; exact hsm _ (by omega)
  · unfold NoWrap; rw [e1]; have := G.b_nw; omega
  · have := G.stk_a; have := G.stk_b; have := G.a_b; have := G.T; have := G.N_ge
    simp only [envH, eltAt, Env.ofMachine_regions, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, Apart,
      hb, IsEmpty.forall_iff, implies_true]
    have hg : gpowBytes = 648 := rfl
    generalize (h.strides + BitVec.ofNat 64 (8 * lastJ c i)).toNat = F1 at e1 ⊢
    omega

theorem envB_wf (C : Ctx c) {σ : RtState} {h : GPowHdr} {i : Nat} {d : MachineData}
    (cr : Carry c σ h (c.ext i) d) (hj : c.len0 + i < h.cap.toNat) (ret : BitVec 64) :
    (envB c h i d ret).WF := by
  have G := cr.geo C
  have hb := C.base_toNat
  have hsb := strides_mem h (c.ext i)
  obtain ⟨-, hsm, -⟩ := cr.live _ hsb
  have e1 : (h.strides + BitVec.ofNat 64 (8 * (c.len0 + i))).toNat =
      h.strides.toNat + 8 * (c.len0 + i) := eltAt_toNat G.b_nw hj
  have hlk := cr.lookup C
  refine Env.wf_of ⟨⟨cr.frame_mapped C, by unfold NoWrap; rw [hb]; have := G.top; omega⟩,
    ⟨cr.map, C.a_noWrap⟩, ⟨fun j hj' ↦ ?_, ?_⟩,
    ⟨fun j hj ↦ by
      show (d.dmem.get? (addrOf lookupLabel + BitVec.ofNat 64 j)).isSome = true
      rw [hlk j (by simpa [Field.Inv.spillBytes] using hj)]; rfl, G.lk_nw⟩, trivial⟩ ?_
  · rw [add_off]; exact hsm _ (by omega)
  · unfold NoWrap; rw [e1]; have := G.b_nw; omega
  · have := G.stk_a; have := G.stk_b; have := G.a_b; have := G.lk_stk; have := G.lk_a
    have := G.lk_b; have := G.T; have := G.N_ge
    simp only [envB, eltAt, Env.ofMachine_regions, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, Apart,
      hb, IsEmpty.forall_iff, implies_true]
    have hg : gpowBytes = 648 := rfl
    generalize (h.strides + BitVec.ofNat 64 (8 * (c.len0 + i))).toNat = F1 at e1 ⊢
    omega

/-- **The walk's writes to the frame below `24`**: memory changes only there. -/
theorem same_of_frame24 (C : Ctx c) {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (hwf : env.WF) (hb0 : env.regions[0]? = some (stackBelow c.m0 extendFrame, 120))
    (hmem : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 24) :
    SameOutside env.mem0 d.dmem (InRange (stackBelow c.m0 extendFrame) 24) := by
  intro q hq
  refine hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hbw, h1, h2⟩ ↦ hq ?_
  obtain ⟨hr, hn⟩ := hmem w hw
  rw [hr, hb0] at hbw
  cases hbw
  have hb := C.base_toNat
  have := C.T; have := C.N_ge; have := C.top
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

end

/-! ## The step -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A stride without room for it**: `b7`, `b8`, `b9`, `grow_one`, `b10`, `b5`, then `insert` and
`b6`. -/
theorem full_step (hp : Placed code k) (C : Ctx c)
    (hins : InsertIn c.run c.Stp c.Si) (hgrow : GrowIn c.run c.Stp c.S)
    (hU : c.U < 2 ^ 24) {i : Nat} {st : MachineState} (H : Head k c i st) {σ : RtState}
    {h : GPowHdr} (cr : Carry c σ h (c.ext i) st.data) (hfull : c.len0 + i = h.cap.toNat) :
    Eventually c.run.tr (fun st' ↦ Fin c st' ∨ Head k c (i + 1) st') st := by
  have hL : 0 < c.len0 := C.inv0.strides_pos
  have hmore := H.more
  have hl0 : c.len0 = c.t0.strides.size := rfl
  obtain ⟨-, hsz⟩ := ext_inv C.inv0 i (by omega)
  change (c.ext i).strides.size = c.len0 + i at hsz
  have hJ : lastJ c i < h.cap.toNat := by rw [lastJ_eq]; omega
  set env := envH c h i st.data (Host.addrOf (k + b9Offset + b9.length)).toBitVec with henv
  have hwf := envH_wf C cr hJ (Host.addrOf (k + b9Offset + b9.length)).toBitVec
  have hcap := lt_of_wordAt8 cr.gp.1.1
  have e_cap : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 h.cap.toNat :=
    load_word (by
      show WordAt st.data.dmem (c.a + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact cr.gp.1.1)
  have e_ptr : (Sym.load 1 8 8).eval env = h.strides := by
    rw [load_word (v := h.strides.toNat) cr.gp.1.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e_len : (Sym.load 1 16 8).eval env = BitVec.ofNat 64 (c.len0 + i) := by
    rw [load_word (v := (c.ext i).strides.size) cr.gp.1.2.2.1, hsz]
  have e_r12 : (Sym.reg .r12).eval env = BitVec.ofNat 64 (lastJ c i) := by
    rw [lastJ_eq]; exact H.regs.r12
  have hm0 : Match env headS st.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨H.rsp.trans (by simp [Sym.eval, Env.base_ofMachine_eq]),
        H.regs.r14.trans (by simp [Sym.eval, Env.base_ofMachine_eq]), trivial⟩
      trivial ?_ ⟨?_, trivial⟩
    · simp only [frameBounds, AllOf]
      exact ⟨alignAt_eval (C.base_align (by decide) (by decide)),
        alignAt_eval (C.base_align (by decide) (by decide)),
        alignAt_eval (C.base_align (by decide) (by decide)), trivial⟩
    · show (eltA (.reg .r12)).eval env = env.base 2 + BitVec.ofInt 64 0
      rw [eltA_eval, e_ptr, e_r12, mul8_ofNat, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      rfl
  have hIn : c.run.HasAll st.data.dmem [] env.regions := .cons C.frIn (.cons C.aIn (.cons (cr.eltIn C hJ) .nil))
  -- `b7`: the bounds check passes.
  refine run_blk C.ok.toOk (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) q7.run hwf hIn
    (fun _ h ↦ by rw [q7_exit] at h; cases h) H.pc hm0 fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q7_exit] at hpc1
  have hc1 : (SBool.cmp .ult .W64 (.reg .r12) (.load 1 16 8)).not.eval env = false := by
    simp only [SBool.eval]
    rw [e_r12, e_len, ult_ofNat (by rw [lastJ_eq]; omega) (by omega)]
    simp only [show lastJ c i < c.len0 + i by rw [lastJ_eq]; omega, decide_true, Bool.not_true]
  simp only [PcOk] at hpc1
  rw [hc1] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b8`: full.
  refine run_blk C.ok.toOk (b8_in_code.trans hp.1 (List.cons_ne_nil _ _)) q8.run hwf (by rw [hm1.dmem_eq hwf q7_mem]; exact hIn)
    (fun _ h ↦ by rw [q8_exit] at h; cases h) (by rw [hpc1, Nat.add_assoc, b7_next]) hm1
    fun st2 hm2 hpc2 hdf2 ↦ ?_
  rw [q8_exit] at hpc2
  have hc2 : (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).not.eval env = false := by
    simp only [SBool.eval]
    rw [e_len, e_cap, eq_ofNat (by omega) hcap]
    simp only [hfull, decide_true, Bool.not_true]
  simp only [PcOk] at hpc2
  rw [hc2] at hpc2
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
  -- `b9`: the spill, `grow_one`'s call.
  refine run_blk C.ok.toOk (b9_in_code.trans hp.1 (List.cons_ne_nil _ _)) q9.run hwf (by rw [hm2.dmem_eq hwf q8_mem]; exact hIn)
    (fun _ _ ↦ rfl) (by rw [hpc2, Nat.add_assoc, b8_next]) hm2 fun st3 hm3 hpc3 hdf3 ↦ ?_
  rw [q9_exit] at hpc3
  obtain ⟨hrsp3, hrdi3, hrbp3, hkr3⟩ := q9_regs
  obtain ⟨-, hr14_8, -, -, -, hkr8⟩ := q8_regs
  have hso3 := same_of_frame24 C hm3 hwf rfl (fun w hw ↦ by
    rw [q9_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩)
  have cr3 := cr.of_frame_writes C (hm3.kept hwf) fun q hq ↦ hso3 q fun h' ↦ hq (inRange_mono h' (by decide))
  have hr3 : rspOf st3.data = stackBelow c.m0 extendFrame :=
    (hm3.regs _ _ hrsp3).trans (by simp [Sym.eval, Env.base_ofMachine_eq])
  have ha3 : reg st3.data .rdi = c.a :=
    (hm3.regs _ _ hrdi3).trans (by simp [Sym.eval, Env.base_ofMachine_eq])
  have hdf3' : st3.data.df = false := hdf3.trans (hdf2.trans (hdf1.trans H.df))
  -- The spilled stride and the frame's constants, at `grow_one`'s call.
  have hspill : WordAt st3.data.dmem (stackBelow c.m0 extendFrame + BitVec.ofNat 64 8) 8
      ((c.ext i).strides[lastJ c i]!).lane.toNat := by
    have := wordAt_write hm3 (r := 0) (o := 8) rfl (by decide) (v := .load 2 0 8) fun j hj ↦ by
      rw [q9_mem]; simp only [findWrite]; split_ifs <;> first | (exfalso; omega) | (simp_all; done) | (simp_all; omega)
    rwa [load_word (by
      show WordAt st.data.dmem (eltAt h (lastJ c i) + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact stride_word cr (by rw [lastJ_eq]; omega)), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_wordAt8 (stride_word cr (by rw [lastJ_eq]; omega)))] at this
  have hc3 : Consts c st3.data.dmem := by
    obtain ⟨h1, h2⟩ := H.consts
    have hw : ∀ o, 24 ≤ o → o + 8 ≤ 120 → ∀ j < 8,
        st3.data.dmem.get? (stackBelow c.m0 extendFrame + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
          st.data.dmem.get? (stackBelow c.m0 extendFrame + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
      fun o ho ho' j hj ↦ hso3 _ (by
        have hb := C.base_toNat
        have := C.T; have := C.N_ge; have := C.top
        rw [add_off, ProverX64V3Clmul.Runtime.inRange_iff (by omega), toNat_add_of_lt (by omega)]
        omega)
    exact ⟨h1.of_agree (hw 24 (by decide) (by decide)), h2.of_agree (hw 40 (by decide) (by decide))⟩
  have ereg3 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg st3.data r = reg st.data r := fun r hr ↦ by
    have h1 := hkr3 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)
    rw [hkr8 r hr] at h1
    exact hm3.regs _ _ h1
  have e14 : reg st3.data .r14 = c.a := by
    have h1 := hkr3 .r14 (by simp)
    rw [hr14_8] at h1
    exact (hm3.regs _ _ h1).trans (by simp [Sym.eval, Env.base_ofMachine_eq])
  have erbp : reg st3.data .rbp = BitVec.ofNat 64 (c.len0 + i) := (hm3.regs _ _ hrbp3).trans e_len
  refine fnS_then hpc3 (hgrow σ ⟨h.cap, h.strides⟩)
    ⟨⟨cr3.growOnePre C hr3 ha3 hdf3', show h.cap.toNat < 2 ^ 58 by omega⟩,
      fun q hq ↦ C.self q (inRange_mono (ha3 ▸ hq) (by decide))⟩ (C.onStk hr3)
    (fun st4 hpc4 hrsp4 hpost ↦ ?_) fun st' hs ↦ .done _ (.inl (.inr hs))
  have hpost' := hpost
  unfold GrowOnePostFor GrownPost at hpost'
  obtain ⟨σ'', vh, hrt, -, -, -, -, -, -, -, -, -, -, -, hdf4⟩ := hpost'
  rw [ha3, cr3.strides_blk] at hrt
  obtain ⟨σ', h', cr4, hcap', -, -⟩ := cr3.grow C hr3 ha3 hpost
  have hroom' : c.len0 + i < h'.cap.toNat := by rw [hcap']; omega
  have hkeep : ∀ q, scratchRet c.m0 c.N q → (stackBelow c.m0 extendFrame).toNat ≤ q.toNat →
      st4.data.dmem.get? q = st3.data.dmem.get? q := fun q hq hq' ↦
    cr3.keep_above C hr3 hrt (fun q hq ↦ hq.elim (fun hq ↦ .inl (inRange_mono hq (by decide)))
      fun ⟨b, hb, hq⟩ ↦ cr3.blk_gg ⟨b, by
        rw [List.mem_singleton] at hb; subst hb; exact strides_mem h _, hq⟩) hq hq'
  have hag : ∀ o, o + 8 ≤ 120 → ∀ j < 8,
      st4.data.dmem.get? (stackBelow c.m0 extendFrame + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        st3.data.dmem.get? (stackBelow c.m0 extendFrame + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun o ho j hj ↦ hkeep _ (frame_word C (show o + j < 120 by omega)).1
      (frame_word C (show o + j < 120 by omega)).2
  have hspill4 := hspill.of_agree (hag 8 (by decide))
  have hc4 : Consts c st4.data.dmem :=
    ⟨hc3.1.of_agree (hag 24 (by decide)), hc3.2.of_agree (hag 40 (by decide))⟩
  have hsv4 : ∀ r, calleeSaved r = true → reg st4.data r = reg st3.data r := hrt.1.1
  have hr4 : rspOf st4.data = stackBelow c.m0 extendFrame + 8#64 := by rw [hrsp4, hr3]
  -- `b10` and `b5`, after `grow_one`.
  set envB' := envB c h' i st4.data (Host.addrOf (k + b5Offset + b5.length)).toBitVec with henvB
  have hwfB := envB_wf C cr4 hroom' (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  have eB_ptr : (Sym.load 1 8 8).eval envB' = h'.strides := by
    rw [load_word (v := h'.strides.toNat) cr4.gp.1.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have eB_rbp : (Sym.reg .rbp).eval envB' = BitVec.ofNat 64 (c.len0 + i) := (hsv4 .rbp rfl).trans erbp
  have hmB : Match envB' grownS st4.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨hr4.trans (by simp [Sym.eval, Env.base_ofMachine_eq]),
        ((hsv4 .r14 rfl).trans e14).trans (by simp [Sym.eval, Env.base_ofMachine_eq]), trivial⟩
      ⟨rfl, trivial⟩ ?_ ⟨?_, trivial⟩
    · simp only [frameBounds, List.cons_append, List.nil_append, AllOf]
      exact ⟨alignAt_eval (C.base_align (by decide) (by decide)),
        alignAt_eval (C.base_align (by decide) (by decide)),
        alignAt_eval (C.base_align (by decide) (by decide)), align_eval C.lookup.2.1, trivial⟩
    · show (eltA (.reg .rbp)).eval envB' = envB'.base 2 + BitVec.ofInt 64 0
      rw [eltA_eval, eB_ptr, eB_rbp, mul8_ofNat, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      rfl
  have hInB : c.run.HasAll st4.data.dmem [3] envB'.regions :=
    .cons C.frIn (.cons C.aIn (.cons (cr4.eltIn C hroom') (.cons (C.lkIn (by decide)) .nil)))
  refine run_blkRo C.ok.toOk [3] (b10_in_code.trans hp.1 (List.cons_ne_nil _ _)) q10_ro hwfB rfl hInB
    (fun _ h ↦ by rw [q10_exit] at h; cases h) (by rw [hpc4, Nat.add_assoc, b9_next]) hmB
    fun st5 hm5 hpc5 hdf5 ↦ ?_
  rw [q10_exit] at hpc5
  refine run_blkRo C.ok.toOk [3] (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) q5_ro hwfB rfl (by rw [hm5.dmem_eq hwfB q10_mem]; exact hInB)
    (fun _ _ ↦ rfl) (by rw [hpc5, hp.label label_6_at, label_6_eq]) hm5
    fun st6 hm6 hpc6 hdf6 ↦ ?_
  rw [q5_exit, Nat.add_assoc, b5_next] at hpc6
  obtain ⟨hrsp6, hrdi6, hrsi6, hrdx6, hr14_6, hkr6⟩ := q5_regs
  have ereg6 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg st6.data r = reg st.data r :=
    fun r hr ↦ (hm6.regs _ _ (hkr6 r hr)).trans ((hsv4 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> rfl)).trans (ereg3 r hr))
  have hstep : (Sym.load 0 24 8).eval envB' = stepV := by
    rw [load_word hc4.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h27 : (Sym.load 0 40 8).eval envB' = BitVec.ofNat 64 27 := load_word hc4.2
  have hx : (Sym.load 0 8 8).eval envB' =
      BitVec.ofNat 64 ((c.ext i).strides[lastJ c i]!).lane.toNat := load_word hspill4
  have hprod : prodB.eval envB' = mul64 ((Sym.load 0 8 8).eval envB') stepV := by
    rw [prodB, eval_mulTG envB' (vecOk_spill envB' (r := 3) (cr4.lookup C)) _ _ _ h27, hstep]
  refine insert_step hp C hins hU hpc6 (atIns_of C hU cr4 hroom' hmore hc4 hwfB rfl rfl rfl
    (r := 2) rfl (by decide) (by decide) hm6 q5_mem
    (by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show envB'.regs .rbp = _ from eB_rbp, ← BitVec.ofNat_add])
    (x := (Sym.load 0 8 8).eval envB') (by rw [hx, kOf_stride]; rfl) hprod
    ((hm6.regs _ _ hrsp6).trans (by simp [Sym.eval, Env.base_ofMachine_eq]))
    ⟨(ereg6 .rbx (by simp)).trans H.regs.rbx, (ereg6 .r12 (by simp)).trans H.regs.r12,
      (ereg6 .r13 (by simp)).trans H.regs.r13,
      (hm6.regs _ _ hr14_6).trans (by simp [Sym.eval, Env.base_ofMachine_eq]),
      (ereg6 .r15 (by simp)).trans H.regs.r15⟩
    ((hm6.regs _ _ hrdi6).trans ((hsv4 .r13 rfl).trans ((ereg3 .r13 (by simp)).trans H.regs.r13)))
    (hm6.regs _ _ hrsi6)
    (by rw [show reg st6.data .rdx = _ from hm6.regs _ _ hrdx6]
        exact trunc32_toNat ((hsv4 .r15 rfl).trans ((ereg3 .r15 (by simp)).trans H.regs.r15))
          (by omega))
    (hdf6.trans (hdf5.trans hdf4)))

end

end ProverX64V3Clmul.Hints.ExtendProof
