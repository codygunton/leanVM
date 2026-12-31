module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Prologue
public import ProverX64V3Clmul.Runtime.Join

/-!
# `quad_sums`' loop over the 25 runs (x86-64)

`AtRun idx`: at `.LRoundAdd_32` (`257`) before run `idx`: `Base`, the counters, the accumulators' polynomials the sums of
the first `idx` runs. `run_step`: one run (`257` to `289`, `inner_loop`, `653` to `257` or `660`); `runs_loop`: to
`660` with all 25 done (`AtCb`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE ProverX64V3Clmul.KeccakGkr.RoundAdd
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.Trace (eval_load lt_of_wordAt)

@[expose] public section

/-- The accumulators in the frame, their polynomials the sums of the first `n` runs. -/
structure Accs (F : PowerField) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (n : ℕ) (acc : ℕ → ℕ → Ymm) (fb : BitVec 64)
    (d : DataMem) : Prop where
  w : ∀ m < 8, ∀ tt < 5, ∀ w : Fin 4, WordAt d (fb + BitVec.ofNat 64 (accOff m tt w)) 8 (acc m tt w).toNat
  p : ∀ m : Fin 8, accPoly (acc m) = wordsAt 6 (qsRuns F a c t n m) x
  ws : ∀ m, Words 6 (qsRuns F a c t n m)

/-- **At `257` before run `idx`.** -/
structure AtRun [Host] (k S : Nat) (A : Args) (F : PowerField) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (m0 : MachineData)
    (idx : ℕ) (acc : ℕ → ℕ → Ymm) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 257)
  base : Base (S + 4816) A F m0 st.data
  lt : idx < 25
  rax : reg st.data .rax = BitVec.ofNat 64 (25 - idx)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (16 * idx)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (64 * idx)
  accs : Accs F a c t idx acc (addBase m0) st.data.dmem

/-- **At `660`**, the 25 runs done. -/
structure AtCb [Host] (k S : Nat) (A : Args) (F : PowerField) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (m0 : MachineData)
    (acc : ℕ → ℕ → Ymm) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 660)
  base : Base (S + 4816) A F m0 st.data
  accs : Accs F a c t 25 acc (addBase m0) st.data.dmem

end

public section
variable [Host] {k S : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {A : Args}
  {F : PowerField} {tb : ℕ → ℕ → Limbs} {a c : ℕ → ℕ} {t : Fin 4 → ℕ → ℕ} {sums : Fin 8 → ℕ → ℕ} {eq : F192}
  {m0 : MachineData}

omit [Host] in
/-- Zero accumulators. -/
theorem Accs.zero {fb : BitVec 64} {d : DataMem} (h : ∀ j < 1280, d.get? (fb + BitVec.ofNat 64 (1216 + j)) = some 0) :
    Accs F a c t 0 (fun _ _ _ ↦ 0#64) fb d := by
  refine ⟨fun m hm tt htt w ↦ ?_, fun m ↦ ?_, fun m q _ ↦ by rw [qsRuns_zero]; exact Nat.two_pow_pos 64⟩
  · refine ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi ↦ ?_
    have := h (160 * m + 32 * tt + 8 * w + i) (by have := w.isLt; omega)
    rw [addr_add]
    rwa [show accOff m tt w + i = 1216 + (160 * m + 32 * tt + 8 * w + i) by unfold accOff; omega]
  · rw [qsRuns_zero, wordsAt_zero_words, accPoly]
    refine Finset.sum_eq_zero fun tt _ ↦ ?_
    rw [toPoly_ymmSum]
    simp [toPoly_zero']

/-- The confinement of the inner loop. -/
theorem AP.inner (P : AP Rd Wr S A F tb a c t sums eq m0) {d : MachineData} (hs : Since (S + 4816) m0 d) :
    InnerConf Rd Wr A (addBase m0) := by
  have hr : ∀ {b : BitVec 64} {n : ℕ}, (b, n) ∈ A.reads → ∀ i < n, Rd (b + BitVec.ofNat 64 i) := fun hr i hi ↦
    P.hRd _ (List.mem_cons_of_mem _ hr) _ (NativeRustcX64.Sym.Cfg.inRange_base_add hi)
  refine ⟨(P.frame hs).2.2, fun i hi ↦ hr (b := A.wp) (n := 8 * 9 * width) (by simp [Args.reads]) i (by omega),
    fun i hi ↦ hr (b := A.cp) (n := 8 * 3 * width) (by simp [Args.reads]) i (by omega), fun tt i hi ↦ ?_⟩
  fin_cases tt <;> exact hr (n := 8 * 3 * width) (by simp [Args.reads]) i (by omega)

theorem AP.regW (P : AP Rd Wr S A F tb a c t sums eq m0) {d : MachineData} (hs : Since (S + 4816) m0 d) :
    WordsAt d.dmem A.wp (9 * width) a ∧ WordsAt d.dmem A.cp (3 * width) c ∧ (∀ i, WordsAt d.dmem (A.tp i) (3 * width) (t i)) ∧
      Apart (addBase m0) frameLocals A.wp (8 * (9 * width)) ∧ Apart (addBase m0) frameLocals A.cp (8 * (3 * width)) ∧
      ∀ i, Apart (addBase m0) frameLocals (A.tp i) (8 * (3 * width)) := by
  have g := P.geo
  have h1 : (A.wp, 8 * (9 * width)) ∈ A.reads := by simp [Args.reads, width_eq]
  have h2 : (A.cp, 8 * (3 * width)) ∈ A.reads := by simp [Args.reads, width_eq]
  have h3 : ∀ i, (A.tp i, 8 * (3 * width)) ∈ A.reads := fun i ↦ by fin_cases i <;> simp [Args.reads, width_eq]
  have hap : ∀ {r : BitVec 64 × Nat}, r ∈ A.reads → Apart (addBase m0) frameLocals r.1 r.2 := fun hr ↦
    (P.rreg hs (f := (addBase m0, frameLocals)) hr (by simp only; omega) (by simp only [frameLocals]; omega)).ap
  exact ⟨P.words hs h1 P.wa, P.words hs h2 P.wc, fun i ↦ P.words hs (h3 i) (P.rows i).2.2, hap h1, hap h2, fun i ↦ hap (h3 i)⟩

omit [Host] in
theorem scratch_fix {fb p : BitVec 64} (h : innerScratch fb p) : ∃ o < 4736, p = fb + BitVec.ofNat 64 o ∧ ¬ Fix o := by
  obtain ⟨o, h1, h2, h3, h4, he⟩ := h
  exact ⟨o, h2, he, by unfold Fix; omega⟩

/-- **One run**, `257` to `653`. -/
theorem run_inner (hp : Placed code k) (hl : Lift tr Rd Wr) (P : AP Rd Wr S A F tb a c t sums eq m0) {idx : ℕ}
    {acc : ℕ → ℕ → Ymm} {st : MachineState} (h : AtRun k S A F a c t m0 idx acc st) {R : MachineState → Prop}
    (cont : ∀ st' acc', st'.pc = Host.addrOf (k + 653) → Base (S + 4816) A F m0 st'.data →
      Accs F a c t (idx + 1) acc' (addBase m0) st'.data.dmem →
      WordAt st'.data.dmem (addBase m0 + BitVec.ofNat 64 120) 8 (25 - idx) →
      WordAt st'.data.dmem (addBase m0 + BitVec.ofNat 64 112) 8 (16 * idx) →
      WordAt st'.data.dmem (addBase m0 + BitVec.ofNat 64 128) 8 (64 * idx) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := P.geo
  have hB := h.base
  have hs := hB.toSince
  have hi25 := h.lt
  obtain ⟨f1, f2, f3⟩ := P.frame hs
  have b1 : ∀ i < 4736, (addBase m0 + BitVec.ofNat 64 i).toNat = (addBase m0).toNat + i := fun i hi ↦
    toNat_add_ofNat _ _ (by omega)
  let env : Env := fE st.data (addBase m0, 4736) [] []
  have hwf : env.WFRo := fE_wf (Rd := Rd) f1 f2 (by simp) (by simp)
  have hin : EnvIn Rd Wr env := fE_in f3 (by simp) (by simp)
  have hm : Match env ohS st.data := by
    refine match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨hs.rsp.trans (BitVec.add_zero _).symm, trivial⟩ trivial ⟨?_, trivial⟩ trivial
    show (reg st.data .rcx).toNat < 385
    rw [h.rcx, BitVec.toNat_ofNat]; omega
  refine walkR hp hl okOh_run hwf hin (fun lf h ↦ ?_) h.pc hm fun lf st1 hok hm' _ hstop ↦ ?_
  · simp only [okOh, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1.1.1]; trivial
  simp only [okOh, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := hok
  rw [o1] at hstop
  have hr0 : env.regions[0]? = some (addBase m0, 4736) := rfl
  have hreg := fun {r v} (hl : List.lookup r _ = some v) ↦ reg_at hm' o4 hl
  have hpu := fun p hp hN ↦ put_word hm' hr0 o5 (p := p) hp hN
  have hsame := fE_same hm' hwf o2 o6
  have hB1 : Base (S + 4816) A F m0 st1.data := P.step hB (hm'.kept_ro hwf)
    (fun p hp ↦ hsame p fun ⟨o, ho, he, ab, hab, h1⟩ ↦ hp ⟨o, ho, he, by
      rw [List.mem_singleton] at hab; subst hab; unfold Fix; simp only at h1; omega⟩)
    ((hreg (r := .rsp) rfl).trans ((BitVec.add_zero _).trans hs.rsp.symm)) (keep_get hm' o3 (by simp)) hm'.df
  have hs1 := hB1.toSince
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := P.regW hs1
  have hax : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun hv ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  -- the frame's words at the run's head
  have hfw : ∀ p ∈ fwords A, env.load 0 p.1 8 = p.2 := fun p hp ↦ load64 (r := 0) (hB.fw p hp)
  have hr12 : (Sym.reg .r12).eval env = BitVec.ofNat 64 (64 * idx) := h.r12
  have hrcx : ((Sym.reg .rcx).eval env).toNat = 16 * idx := by
    show (reg st.data .rcx).toNat = _
    rw [h.rcx, hax (by omega)]
  have hsrc := srcStack_eq idx hi25
  have hT1 : ohT1.eval env = BitVec.ofNat 64 (roundSources idx).1 := by
    show env.load 0 (656 + ((Sym.reg .rcx).eval env).toNat) 8 = _
    rw [hrcx, show 656 + 16 * idx = 656 + 8 * (2 * idx) by omega, ← hsrc]
    exact eval_load (r := 0) (hB.srcs (2 * idx) (by omega))
  have hT2 : ohT2.eval env = BitVec.ofNat 64 (roundSources idx).2 := by
    show env.load 0 (664 + ((Sym.reg .rcx).eval env).toNat) 8 = _
    rw [hrcx, show 664 + 16 * idx = 656 + 8 * (2 * idx + 1) by omega, ← hsrc]
    exact eval_load (r := 0) (hB.srcs (2 * idx + 1) (by omega))
  have hw := width_eq
  have hrow : ∀ {r : Reg64} {o : Nat} {b : BitVec 64} {T : Sym} {n : Nat}, (o, b) ∈ fwords A →
      reg st1.data r = (ixW (.load 0 o 8) T).eval env → T.eval env = BitVec.ofNat 64 n →
      reg st1.data r = b + BitVec.ofNat 64 (8 * n) := fun {r o b T n} hb hr hT ↦ by
    rw [hr, ixW_eval, hT, show (Sym.load 0 o 8).eval env = b from hfw (o, b) hb, addr1 _ _ (8 * n) (by omega)]
  have hslot : ∀ {o o' : Nat} {x : BitVec 64}, (o, ixW (.load 0 o' 8) (.reg .r12)) ∈
      [(120, .reg .rax), (112, .reg .rcx), (128, .reg .r12), (152, ixW (.load 0 104 8) (.reg .r12)),
      (144, ixW (.load 0 88 8) (.reg .r12)), (136, ixW (.load 0 80 8) (.reg .r12))] → o + 8 ≤ 4736 → (o', x) ∈ fwords A →
      slotV st1.data o = x + BitVec.ofNat 64 (64 * idx) * BitVec.ofNat 64 8 := fun {o o' x} hm ho hx ↦ by
    refine slotV_of hs1.rsp ?_
    have := hpu (o, _) hm ho
    rwa [ixW_eval, hr12, show (Sym.load 0 o' 8).eval env = x from hfw (o', x) hx] at this
  have hc0 : cur F a c t idx 0 = qsRuns F a c t idx := by unfold cur qsRun; rw [Nat.mul_zero]; simp only [List.range_zero, List.foldl_nil]
  have hI : InnerInv A F a c t (addBase m0) idx 0 acc st1.data := by
    refine ⟨hi25, by omega, hs1.rsp, g3, (P.frame hs1).1, f2, (hreg (r := .rax) rfl).trans (by simp [Sym.eval]), (hreg (r := .r11) rfl).trans (by simp [Sym.eval]), fun kk hk ↦ ?_, ?_,
      fun i ↦ ?_, fun i ↦ ?_, w1, w2, w3, w4, w5, w6, hB1.b2, hB1.md, P.lb2, P.lmd, fun m hm tt htt w ↦ ?_,
      fun m ↦ by rw [hc0]; exact h.accs.p m, fun m ↦ by rw [hc0]; exact h.accs.ws m⟩
    · interval_cases kk
      · refine (hslot (o := 152) (o' := 104) (x := A.wp) (by simp) (by decide) (by simp [fwords])).trans (addr1 _ _ _ (by omega))
      · refine (hslot (o := 144) (o' := 88) (x := A.wp + 38400#64) (by simp) (by decide) (by simp [fwords])).trans
          (addr2 _ 38400 _ _ (by rw [hw]; omega))
      · refine (hslot (o := 136) (o' := 80) (x := A.wp + 76800#64) (by simp) (by decide) (by simp [fwords])).trans
          (addr2 _ 76800 _ _ (by rw [hw]; omega))
    · exact hrow (r := .rsi) (o := 96) (by simp [fwords]) ((hreg (r := .rsi) rfl)) hr12
    · fin_cases i
      · exact hrow (r := .rdi) (o := 72) (by simp [fwords]) ((hreg (r := .rdi) rfl)) hT1
      · exact hrow (r := .r8) (o := 64) (by simp [fwords]) ((hreg (r := .r8) rfl)) hT1
      · exact hrow (r := .rbx) (o := 56) (by simp [fwords]) ((hreg (r := .rbx) rfl)) hT1
      · exact hrow (r := .r15) (o := 48) (by simp [fwords]) ((hreg (r := .r15) rfl)) hT1
    · fin_cases i
      · exact hrow (r := .rcx) (o := 72) (by simp [fwords]) ((hreg (r := .rcx) rfl)) hT2
      · exact hrow (r := .r12) (o := 64) (by simp [fwords]) ((hreg (r := .r12) rfl)) hT2
      · exact hrow (r := .r9) (o := 56) (by simp [fwords]) ((hreg (r := .r9) rfl)) hT2
      · exact hrow (r := .r10) (o := 48) (by simp [fwords]) ((hreg (r := .r10) rfl)) hT2
    · refine (h.accs.w m hm tt htt w).of_agree fun i hi ↦ hsame _ fun ⟨o, ho, he, ab, hab, h1⟩ ↦ ?_
      rw [List.mem_singleton] at hab; subst hab
      have hw4 := w.isLt
      have := congrArg BitVec.toNat he
      rw [addr_add, b1 _ (by unfold accOff; omega), b1 o ho] at this
      unfold accOff at this
      simp only at h1
      omega
  refine inner_loop hp hl (P.inner hs1) hstop hI (by decide) fun st2 acc2 hpc2 I2 hs2 hr2 hdf2 hk2 ↦ ?_
  have hB2 : Base (S + 4816) A F m0 st2.data := P.step hB1 hk2 (fun p hp ↦ hs2 p fun h ↦ hp (scratch_fix h))
    (hr2 .rsp (by decide) (by decide) (by decide) (by decide) (by decide))
    (hr2 .rbp (by decide) (by decide) (by decide) (by decide) (by decide)) hdf2
  have hcur : ∀ m, cur F a c t idx 16 m = qsRuns F a c t (idx + 1) m := fun m ↦ by rw [qsRuns_succ]; rfl
  have hlow : ∀ {o : Nat} {v : Sym} {x : Nat}, (o, v) ∈
      [(120, .reg .rax), (112, .reg .rcx), (128, .reg .r12), (152, ixW (.load 0 104 8) (.reg .r12)),
      (144, ixW (.load 0 88 8) (.reg .r12)), (136, ixW (.load 0 80 8) (.reg .r12))] → o + 8 ≤ 160 → (v.eval env).toNat = x →
      WordAt st2.data.dmem (addBase m0 + BitVec.ofNat 64 o) 8 x := fun {o v x} hv ho hx ↦ by
    subst hx
    refine wordAt_keepF f2 (hpu (o, v) hv (by simp only; omega)) hs2 (by unfold frameLocals; omega) (.inl ho)
  refine cont st2 acc2 hpc2 hB2 ⟨I2.accW, fun m ↦ by rw [← hcur]; exact I2.accP m, fun m ↦ by rw [← hcur]; exact I2.wcur m⟩ ?_ ?_ ?_
  · exact hlow (o := 120) (v := .reg .rax) (by simp) (by decide) ((congrArg BitVec.toNat h.rax).trans (hax (by omega)))
  · exact hlow (o := 112) (v := .reg .rcx) (by simp) (by decide) hrcx
  · exact hlow (o := 128) (v := .reg .r12) (by simp) (by decide) ((congrArg BitVec.toNat h.r12).trans (hax (by omega)))

/-- **The latch**, `653` to `257` or `660`. -/
theorem run_step (hp : Placed code k) (hl : Lift tr Rd Wr) (P : AP Rd Wr S A F tb a c t sums eq m0) {idx : ℕ}
    {acc : ℕ → ℕ → Ymm} {st : MachineState} (h : AtRun k S A F a c t m0 idx acc st) {R : MachineState → Prop}
    (cont : ∀ st' acc', AtRun k S A F a c t m0 (idx + 1) acc' st' → Eventually tr R st')
    (done : ∀ st' acc', AtCb k S A F a c t m0 acc' st' → Eventually tr R st') : Eventually tr R st := by
  have hi25 := h.lt
  refine run_inner hp hl P h fun st1 acc1 hpc1 hB hacc h120 h112 h128 ↦ ?_
  have hs := hB.toSince
  obtain ⟨f1, f2, f3⟩ := P.frame hs
  let env : Env := fE st1.data (addBase m0, 4736) [] []
  have hwf : env.WFRo := fE_wf (Rd := Rd) f1 f2 (by simp) (by simp)
  have hin : EnvIn Rd Wr env := fE_in f3 (by simp) (by simp)
  have hm : Match env olS st1.data :=
    match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨hs.rsp.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine walkR hp hl okOl_run hwf hin (fun lf h ↦ ?_) hpc1 hm fun lf st2 hok hm' hcs hstop ↦ ?_
  · simp only [okOl, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.2 with h | h <;> rw [h.1] <;> trivial
  simp only [okOl, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hok
  have hreg := fun {r v} (hl : List.lookup r _ = some v) ↦ reg_at hm' o3 hl
  have hd : st2.data.dmem = st1.data.dmem := by
    have h' : ∀ p, st2.data.dmem.get? p = st1.data.dmem.get? p := fun p ↦ hm'.get?_mem0_ro hwf fun ⟨w, hw, _⟩ ↦ by rw [o1] at hw; cases hw
    exact Std.ExtHashMap.ext_getElem? h'
  have hB2 : Base (S + 4816) A F m0 st2.data := P.step hB (fun p hp ↦ hd ▸ hp) (fun p _ ↦ by rw [hd])
    ((hreg (r := .rsp) rfl).trans ((BitVec.add_zero _).trans hs.rsp.symm)) (keep_get hm' o2 (by simp)) hm'.df
  have hax : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun hv ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have l120 : env.load 0 120 8 = BitVec.ofNat 64 (25 - idx) := eval_load (r := 0) h120
  have l112 : env.load 0 112 8 = BitVec.ofNat 64 (16 * idx) := eval_load (r := 0) h112
  have l128 : env.load 0 128 8 = BitVec.ofNat 64 (64 * idx) := eval_load (r := 0) h128
  have hdec : BitVec.ofNat 64 (25 - idx) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (25 - (idx + 1)) := by
    rw [show 25 - idx = (25 - (idx + 1)) + 1 by omega, ← BitVec.ofNat_add_ofNat, BitVec.add_sub_cancel]
  have hgo : olGo.eval env = !decide (25 - (idx + 1) = 0) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (env.load 0 120 8) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
    rw [l120, sub64, hdec, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
  rcases o4 with ⟨hs1, hc⟩ | ⟨hs1, hc⟩ <;> rw [hs1] at hstop <;> have hg := hgo.symm.trans (mem_of_allOf hcs hc)
  · rw [Bool.not_eq_true', decide_eq_false_iff_not] at hg
    refine cont st2 acc1 ⟨hstop, hB2, by omega, ?_, ?_, ?_, hd ▸ hacc⟩
    · refine (hreg (r := .rax) rfl).trans ?_
      show BinOp.apply .sub .W64 (env.load 0 120 8) (BitVec.ofNat 64 1) = _
      rw [l120, sub64, hdec]
    · refine (hreg (r := .rcx) rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (env.load 0 112 8) = _
      rw [l112, add64, BitVec.ofNat_add_ofNat]; congr 1; omega
    · refine (hreg (r := .r12) rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (env.load 0 128 8) = _
      rw [l128, add64, BitVec.ofNat_add_ofNat]; congr 1; omega
  · rw [Bool.not_eq_false', decide_eq_true_eq] at hg
    obtain rfl : idx = 24 := by omega
    exact done st2 acc1 ⟨hstop, hB2, hd ▸ hacc⟩

/-- **The 25 runs.** -/
theorem runs_loop (hp : Placed code k) (hl : Lift tr Rd Wr) (P : AP Rd Wr S A F tb a c t sums eq m0) {R : MachineState → Prop}
    (done : ∀ st' acc', AtCb k S A F a c t m0 acc' st' → Eventually tr R st') :
    ∀ (n idx : ℕ) (acc : ℕ → ℕ → Ymm) (st : MachineState), 25 - idx = n → AtRun k S A F a c t m0 idx acc st → Eventually tr R st := by
  intro n
  induction n with
  | zero => intro idx acc st hn h; have := h.lt; omega
  | succ n ih => exact fun idx acc st hn h ↦ run_step hp hl P h (fun st' acc' h' ↦ ih (idx + 1) acc' st' (by omega) h') done

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
