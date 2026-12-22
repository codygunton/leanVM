module

public import ProverX64V3Clmul.Hints.Closure.Prod

/-!
# `TABLE`'s closure: the head of a turn

- `bounds_step`: `b11`, `b12`, the bounds checks of `j / 64`, which pass: the table covers `j`.
- `tag_step`: `b14`, the tag test at the home slot of `g^j` (bit `(mix >> log2 n) & 7`, the mix in
  R8, `n` in RDI): a clear tag misses `g^j` (on to `b9`), else on to `b15`.
- `head_step`: `bounds_step`, `prod_step`, `tag_step`.
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.HintsGPowClosure02
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim apart_of_pred run_blk load_word
  alignAt_eval align_eval)
open ProverX64V3Clmul.Hints (wordAt_of_kword apart_symm)

public section

variable [Host] {k : Nat} {c : CCall}

/-- **`b11`, `b12`**: `j / 64` against the strides' count, twice; on to `b13`, `j / 64` in R13. -/
theorem bounds_step (hp : Placed code k) (hdk : DfKept) (C : CCtx c) {j : Nat} (hj : j < 131072)
    {σ : RtState} {h : GPowHdr} {d0 : MachineData} (cr : CCarry c σ (h.blocks (tAt j)) d0)
    (hg : GPowAt d0.dmem c.loc h (tAt j)) {st : MachineState} {R : MachineState → Prop}
    (H : HAt k c j b11Offset d0 st)
    (cont : ∀ st', HAt k c j b13Offset d0 st' → reg st'.data .r13 = BitVec.ofNat 64 (j / 64) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, hcovU⟩ := tAt_inv j (by omega)
  have hcov : j / 64 < (tAt j).strides.size :=
    (GPow.covers_iff _ _).mp (covers_of hcovU (show j ≤ 131071 by omega))
  have w48 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 48) 8 (tAt j).strides.size := by
    rw [H.mem]; exact (gp_words hg).2.1
  have hsz : (tAt j).strides.size < 2 ^ 64 := Nat.lt_of_le_of_lt hg.1.2.2.2 h.cap.isLt
  have cr0 := cr.congr C H.mem
  -- `b11`.
  refine run_fr hdk C cr0 (b11_in_code.trans hp.1 (List.cons_ne_nil _ _)) q11.run
    (fun _ h ↦ by rw [q11_exit] at h; cases h) H.pc H.rsp q11_mem fun st1 hpc1 hr1 hd1 hdf1 ↦ ?_
  obtain ⟨hrsp1, hrax1, hr131, hk1⟩ := q11_regs
  have e13 : reg st1.data .r13 = BitVec.ofNat 64 (j / 64) :=
    (hr1 _ _ hr131).trans (shr6_eval (by omega) H.rdx)
  have eax1 : reg st1.data .rax = BitVec.ofNat 64 (tAt j).strides.size :=
    (hr1 _ _ hrax1).trans (ld0 w48)
  have er1 : rspOf st1.data = c.base + 8#64 := (hr1 _ _ hrsp1).trans (ptr_eval (rs := []) 8)
  have k1 : ∀ r ∈ [Reg64.rbx, .rdx, .rbp, .r12, .r14], reg st1.data r = reg st.data r :=
    fun r hr' ↦ hr1 _ _ (hk1 r hr')
  rw [q11_exit] at hpc1
  have hc11 : (SBool.not (.cmp .ult .W64 (.bin .shr .W64 (.reg .rdx) (.lit 6)) (.load 0 48 8))).eval
      (frEnv c st.data 0) = false := by
    show (!(CmpOp.apply .ult .W64 ((Sym.bin .shr .W64 (.reg .rdx) (.lit 6)).eval (frEnv c st.data 0))
      ((frEnv c st.data 0).load 0 48 8))) = false
    rw [shr6_eval (by omega) H.rdx, ld0 w48, ult_ofNat (by omega) hsz]
    simp [hcov]
  simp only [PcOk, hc11, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b12`.
  refine run_fr hdk C (cr0.congr C hd1) (b12_in_code.trans hp.1 (List.cons_ne_nil _ _)) q12.run
    (fun _ h ↦ by rw [q12_exit] at h; cases h) (by rw [hpc1, Nat.add_assoc, b11_next]) er1 q12_mem
    fun st2 hpc2 hr2 hd2 hdf2 ↦ ?_
  have k2 : ∀ r, reg st2.data r = reg st1.data r := fun r ↦ keep_frS q12_regs er1 hr2 (mem_allRegs r)
  rw [q12_exit] at hpc2
  have hc12 : (SBool.not (.cmp .ult .W64 (.reg .r13) (.reg .rax))).eval (frEnv c st1.data 0) =
      false := by
    show (!(CmpOp.apply .ult .W64 (reg st1.data .r13) (reg st1.data .rax))) = false
    rw [e13, eax1, ult_ofNat (by omega) hsz]
    simp [hcov]
  simp only [PcOk, hc12, Bool.false_eq_true, ↓reduceIte] at hpc2
  exact cont st2 ⟨by rw [hpc2, Nat.add_assoc, b12_next], (k2 .rsp).trans er1,
      hdf2.trans (hdf1.trans H.df), H.regs.keep fun r hr' ↦ (k2 r).trans (k1 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; tauto)),
      hd2.trans (hd1.trans H.mem), (k2 .rdx).trans ((k1 .rdx (by simp)).trans H.rdx)⟩
    ((k2 .r13).trans e13)

/-- **`b14`, the tag test** at the home slot of `y = g^j`: clear, `y` missed, on to `b9`; set, on to
`b15`. -/
theorem tag_step (hp : Placed code k) (hdk : DfKept) (C : CCtx c) {j : Nat} (hj : j < 131072)
    {σ : RtState} {h : GPowHdr} {d0 : MachineData} (cr : CCarry c σ (h.blocks (tAt j)) d0)
    (hg : GPowAt d0.dmem c.loc h (tAt j)) {y : BitVec 64}
    {st : MachineState} {R : MachineState → Prop} (H : HAt k c j b14Offset d0 st)
    (hrsi : reg st.data .rsi = y) (hr8 : reg st.data .r8 = FindProof.mixB y)
    (hr13 : reg st.data .r13 = BitVec.ofNat 64 (FindProof.homeOf (LogMissProof.idxOf h (tAt j)) y))
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 ((LogMissProof.idxOf h (tAt j)).n - 1))
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 (LogMissProof.idxOf h (tAt j)).n)
    (hmiss : ∀ st', QAt k c j b9Offset d0 y st' → (tAt j).index.find (FindProof.kOf y) = none →
      Eventually (step1 Host.exe) R st')
    (htag : ∀ st', QAt k c j b15Offset d0 y st' →
      reg st'.data .rdi = BitVec.ofNat 64 (LogMissProof.idxOf h (tAt j)).n →
      reg st'.data .rcx = BitVec.ofNat 64 ((LogMissProof.idxOf h (tAt j)).n - 1) →
      reg st'.data .r13 = BitVec.ofNat 64 (FindProof.homeOf (LogMissProof.idxOf h (tAt j)) y) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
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
  have hhome := hco.home_lt y
  have htnw := hco.tagsNW
  have htg0 := hco.tag _ hhome
  have htb : (h.index.tags, t.index.slots.size) ∈ h.blocks t := by
    simp [GPowHdr.blocks, IndexHdr.blocks]
  have htnw' := htnw
  unfold NoWrap at htnw'
  have hti : (ci.tags + BitVec.ofNat 64 (FindProof.homeOf ci y)).toNat =
      ci.tags.toNat + FindProof.homeOf ci y := toNat_add_of_lt (by omega)
  set env4 := Env.ofMachine st.data [(c.base, 1384),
    (ci.tags + BitVec.ofNat 64 (FindProof.homeOf ci y), 1)] (fun _ ↦ 0) 0 with henv4
  have hwf4 : env4.WF := by
    refine Env.wf_of ⟨⟨fun o ho ↦ cr0.stk_mapped C (hfrm o ho),
        by show c.base.toNat + 1384 ≤ 2 ^ 64; omega⟩,
      ⟨fun o ho ↦ by
        obtain rfl : o = 0 := by omega
        show (st.data.dmem.get? (ci.tags + BitVec.ofNat 64 _ + BitVec.ofNat 64 0)).isSome
        rw [LogMissProof.add_zero', H.mem, htg0]; rfl,
        by show (ci.tags + BitVec.ofNat 64 _).toNat + 1 ≤ 2 ^ 64; rw [hti]; omega⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he
    subst he
    exact apart_of_pred (P := Fresh0 c) (by simp) (by simp)
      (by show c.base.toNat + 1384 ≤ 2 ^ 64; omega) (fun o ho ↦ hfrF o ho) fun o ho ↦ by
        obtain rfl : o = 0 := by omega
        rw [add_off]; exact cr.fresh _ htb _ (by dsimp only; omega)
  have l88 : env4.load 0 88 8 = h.index.tags := by
    rw [ld0 (by rw [H.mem]; exact w88), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm4 : Match env4 tagS st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨H.rsp.trans rfl, trivial⟩ trivial trivial ⟨?_, trivial⟩
    show BinOp.apply .add .W64 (env4.load 0 88 8) (reg st.data .r13) =
      ci.tags + BitVec.ofNat 64 (FindProof.homeOf ci y) + BitVec.ofInt 64 0
    rw [l88, hr13, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  refine run_blk hdk (b14_in_code.trans hp.1 (List.cons_ne_nil _ _)) q14.run hwf4
    (fun _ h ↦ by rw [q14_exit] at h; cases h) H.pc hm4
    fun st4 hm4' hpc4 hdf4 ↦ ?_
  obtain ⟨hrsp4, hr154, hk4⟩ := q14_regs
  have hd4 : st4.data.dmem = d0.dmem := (hm4'.dmem_eq hwf4 q14_mem).trans H.mem
  have e4 : ∀ r ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r12, .r13, .r14],
      reg st4.data r = reg st.data r := fun r hr' ↦ hm4'.regs _ _ (hk4 r hr')
  have er4 : rspOf st4.data = c.base + 8#64 :=
    (hm4'.regs _ _ hrsp4).trans rfl
  have er154 : reg st4.data .r15 = BitVec.ofNat 64 (j + 1) :=
    (hm4'.regs _ _ hr154).trans (by
      rw [ExtendProof.add1_eval]
      show reg st.data .rdx + 1#64 = _
      rw [H.rdx, BitVec.ofNat_add])
  have hL4 : LRegs c st4.data := H.regs.keep fun r hr' ↦ e4 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢; tauto)
  have mkQ : ∀ o, st4.pc = Host.addrOf (k + o) → QAt k c j o d0 y st4 := fun o hpc ↦
    ⟨hpc, er4, hdf4.trans H.df, hL4, hd4,
      (e4 .rsi (by simp)).trans hrsi, (e4 .rdx (by simp)).trans H.rdx, er154⟩
  have hb4 : env4.load 1 0 1 = BitVec.ofNat 64 (ci.t.tags[FindProof.homeOf ci y]!).toNat := by
    refine FindProof.load1_of_get? ?_
    rw [show env4.base 1 = ci.tags + BitVec.ofNat 64 (FindProof.homeOf ci y) from rfl,
      LogMissProof.add_zero', Env.ofMachine_mem0, H.mem]
    exact htg0
  have hdi4 : env4.regs .rdi = BitVec.ofNat 64 (2 ^ ci.e) := hrdi.trans (by rw [hco.pow])
  have htc := tagC_eval (env := env4) hco.e_lt hdi4 _ hb4
  have hbit : ((env4.regs .r8 >>> ci.e) &&& 7#64).toNat =
      ((FindProof.mixB y).toNat >>> ci.e) &&& 7 := by
    rw [show env4.regs .r8 = reg st.data .r8 from rfl, hr8, BitVec.toNat_and,
      BitVec.toNat_ushiftRight]
    rfl
  rw [hbit] at htc
  have hiff := FindProof.tagBit_iff (ci.t.tags[FindProof.homeOf ci y]!)
    (((FindProof.mixB y).toNat >>> ci.e) &&& 7) (by
      have := Nat.and_le_right (n := (FindProof.mixB y).toNat >>> ci.e) (m := 7); omega)
  rw [q14_exit] at hpc4
  by_cases hset : tagC.eval env4 = true
  · simp only [PcOk, SBool.eval, hset, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc4
    exact htag st4 (mkQ _ (by rw [hpc4, Nat.add_assoc, b14_next]))
      ((e4 .rdi (by simp)).trans hrdi) ((e4 .rcx (by simp)).trans hrcx)
      ((e4 .r13 (by simp)).trans hr13)
  · simp only [Bool.not_eq_true] at hset
    simp only [PcOk, SBool.eval, hset, Bool.not_false, ↓reduceIte] at hpc4
    rw [hp.label label_23_at, label_23_eq] at hpc4
    refine hmiss st4 (mkQ _ hpc4) (FindProof.find_of_tag ?_)
    rw [htc] at hset
    have := mt hiff.mpr (by simpa using hset)
    show ci.t.tags[(home ci.n (FindProof.kOf y)).1]! &&& (home ci.n (FindProof.kOf y)).2 = 0
    rw [hco.tag_eq]
    simpa using this


/-- **The head of `note(j)`**: `b11`, `b12` (the bounds checks), `b13` (`y = g^j`, its home slot),
`b14` (the tag test). A clear tag misses `y`, on to `b9`; else on to `b15`. -/
theorem head_step (hp : Placed code k) (hdk : DfKept) (C : CCtx c) {j : Nat} (hj : j < 131072)
    {σ : RtState} {h : GPowHdr} {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (k + b11Offset)) (hr : rspOf st.data = c.base + 8#64)
    (hdf : st.data.df = false) (L : LRegs c st.data) (hdx : reg st.data .rdx = BitVec.ofNat 64 j)
    (h27 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 8) 8 27)
    (cr : CCarry c σ (h.blocks (tAt j)) st.data) (hg : GPowAt st.data.dmem c.loc h (tAt j))
    (hmiss : ∀ y st', FindProof.kOf y = (tAt j).pow j → QAt k c j b9Offset st.data y st' →
      (tAt j).index.find (FindProof.kOf y) = none → Eventually (step1 Host.exe) R st')
    (htag : ∀ y st', FindProof.kOf y = (tAt j).pow j → QAt k c j b15Offset st.data y st' →
      reg st'.data .rdi = BitVec.ofNat 64 (LogMissProof.idxOf h (tAt j)).n →
      reg st'.data .rcx = BitVec.ofNat 64 ((LogMissProof.idxOf h (tAt j)).n - 1) →
      reg st'.data .r13 = BitVec.ofNat 64 (FindProof.homeOf (LogMissProof.idxOf h (tAt j)) y) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  bounds_step hp hdk C hj cr hg ⟨hpc, hr, hdf, L, rfl, hdx⟩ fun _ H1 h13 ↦
    prod_step hp hdk C hj cr hg h27 H1 h13 fun y _ hky H2 hrsi hr8 hr13 hrcx hrdi ↦
      tag_step hp hdk C hj cr hg H2 hrsi hr8 hr13 hrcx hrdi (fun st' Q hf ↦ hmiss y st' hky Q hf)
        fun st' Q ↦ htag y st' hky Q

end

end ProverX64V3Clmul.Hints.ClosureProof
