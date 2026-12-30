module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.AbortContract
public import ProverX64V3Clmul.Hints.LogMiss.Ends

/-!
# `GPow::log_miss`: `grow_to(k)`

From `b2` with `k` in EDX: `b2` reads the strides' count; covered, through `b3` to `b4`; not
covered, `b16` calls `GPow::extend(self, k)` (by `ExtendAbort`) and `b17` goes on to `b4`. At `b4`
the table is `growTo k` (`grow`), `k / 64` in R14, `k` in R15 and EDX.
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.GPowLogMiss ProverX64V3Clmul.Calib ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.LibcWitness (load_of_wordAt)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {k : Nat} {c : Call}

omit [Host] in
/-- A register of `regs16` but those of `l`. -/
theorem mem_rm {r : Reg64} {l : List Reg64} (h1 : r ∈ regs16) (h2 : l.elem r = false) :
    r ∈ regs16.removeAll l :=
  List.mem_filter.mpr ⟨h1, by simp [h2]⟩

/-- **A block that writes no memory** and keeps RSP, RBX, R12 and R13: the state at its next
offset. -/
theorem At.keep (C : Ctx c) {σ : RtState} {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {o o' : Nat}
    {st st' : MachineState} (hst : At k c σ h t tb o st) (hpc : st'.pc = Host.addrOf (k + o'))
    (hk : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13], reg st'.data r = reg st.data r)
    (hdf : st'.data.df = st.data.df) (hd : st'.data.dmem = st.data.dmem) :
    At k c σ h t tb o' st' :=
  ⟨hpc, (hk .rsp (by simp)).trans hst.rsp, (hk .rbx (by simp)).trans hst.rbx,
    (hk .r12 (by simp)).trans hst.r12, (hk .r13 (by simp)).trans hst.r13, hdf.trans hst.df,
    hst.cr.frameWrite C (W := fun _ ↦ False) (fun _ h ↦ by rw [hd]; exact h) (fun q _ ↦ by rw [hd])
      (fun _ h ↦ h.elim) (hd ▸ hst.cr.pu)⟩

/-- The `GPow`'s first `n` bytes as region 0. -/
theorem gp_wf (C : Ctx c) {σ : RtState} {h : GPowHdr} {t : GPow} {tb : Option GPowHdr}
    {d : MachineData} (cr : Carry c σ h t tb d) {n : Nat} (hn : n ≤ gpowBytes)
    {vs : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d [(c.a, n)] vs ret).WF := by
  have hnw := C.a_noWrap
  unfold NoWrap at hnw
  exact Env.wf_of ⟨⟨fun i hi ↦ cr.a_mapped C i (by omega), by show c.a.toNat + n ≤ 2 ^ 64; omega⟩, trivial⟩
    (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)

/-- The strides' count, at `16` in the `GPow`. -/
theorem load_len {d : DataMem} {h : GPowHdr} {t : GPow} (hg : GPowAt d c.a h t) {env : Env}
    (hb : env.base 0 = c.a) (hm : env.mem0 = d) :
    env.load 0 16 8 = BitVec.ofNat 64 t.strides.size := by
  refine load_of_wordAt ?_
  rw [hb, hm]
  exact hg.1.2.2.1

/-- **`b16`, the call of `GPow::extend(self, k)`**: from `b16`, at `b17` with the table
`t.extend k`. -/
theorem callExtend (hp : Placed code k) (hdk : DfKept) (C : Ctx c) (hext : ExtendAbort c.rt c.S)
    {σ : RtState} {tb : Option GPowHdr} {R : MachineState → Prop} (hstop : ∀ st, AllocAbort st → R st)
    {kk : Nat} {st : MachineState} (hst : At k c σ c.h0 c.t0 tb b16Offset st)
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 (kk / 64)) (hr15 : reg st.data .r15 = BitVec.ofNat 64 kk)
    (hdx : (reg st.data .rdx).setWidth 32 = BitVec.ofNat 32 kk) (hkk : kk < maxIndex)
    (hinv : (c.t0.extend kk).Inv)
    (cont : ∀ st' σ' h', At k c σ' h' (c.t0.extend kk) tb b17Offset st' →
      reg st'.data .r14 = BitVec.ofNat 64 (kk / 64) → reg st'.data .r15 = BitVec.ofNat 64 kk →
      reg st'.data .rbp = BitVec.ofNat 64 kk → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hT := C.T48
  have htop := C.top
  have hF := C.F_toNat
  have hk32 : kk < 2 ^ 32 := by rw [maxIndex] at hkk; omega
  set ret := (Host.addrOf (k + b16Offset + b16.length)).toBitVec with hret
  set env := Env.ofMachine st.data [(c.F, 56), (c.a, 136)] (fun _ ↦ 0) ret with henv
  have hfrS : ∀ i < 56, scratchRet c.m0 c.N (c.F + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [C.stk_iff, F_add c i hi hT htop]
    have := C.T; simp only [Call.N, extendFrame, logMissFrame] at this ⊢; omega
  have hwf : env.WF := by
    have hnw := C.a_noWrap
    have h648 : gpowBytes = 648 := rfl
    unfold NoWrap at hnw
    refine Env.wf_of ⟨⟨fun i hi ↦ (hst.cr.stk C (hfrS i hi)).2.2,
        by show c.F.toNat + 56 ≤ 2 ^ 64; rw [hF]; omega⟩,
      ⟨fun i hi ↦ hst.cr.a_mapped C i (by omega), by show c.a.toNat + 136 ≤ 2 ^ 64; omega⟩,
      trivial⟩ (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    exact apart_of_notIn (by show 0 < 56; decide) (by show 0 < 136; decide)
      (by show c.F.toNat + 56 ≤ 2 ^ 64; rw [hF]; omega) fun i hi hin ↦ by
        obtain ⟨j, hj, he⟩ := inRange_elim hin
        exact (C.stk (he ▸ hfrS j hj)).2.2.1 (inRange_sub (o := 0) (N := 136) (M := gpowBytes) (by decide)
          (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact inRange_off0 hi))
  have hm : Match env call12S st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = c.F + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = 8#64 from rfl]
      exact hst.rsp
    · show reg st.data .rbx = c.a + BitVec.ofInt 64 0
      rw [hst.rbx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine FindProof.run_block hdk (b16_in_code.trans hp.1 (List.cons_ne_nil _ _)) p16.run hwf
    (fun _ _ ↦ rfl) hst.pc hm fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [p16_exit] at hpc1
  obtain ⟨hpc1, hret1⟩ := hpc1
  obtain ⟨hrsi1, hrdi1, hrsp1, hrbp1, hk1⟩ := p16_regs
  have hb0 : env.regions[0]? = some (c.F, 56) := rfl
  have hk01 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hs01 : SameOutside st.data.dmem st1.data.dmem (InRange c.F 8) := by
    intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [p16_mem, List.mem_singleton] at hw'
    subst hw'
    rw [hb0] at hbs
    cases hbs
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF]; omega)]
    simp only at h1 h2
    omega
  have cr1 := hst.cr.write C hk01 hs01
  have hk1' : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs _ _ (hk1 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact mem_rm (by simp [regs16]) rfl))
  have e_rsp : rspOf st1.data = c.F := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp1]
    show c.F + BitVec.ofInt 64 0 = c.F
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have e_rdi : reg st1.data .rdi = c.a := (hm1.regs _ _ hrdi1).trans hst.rbx
  have e_rsi : reg st1.data .rsi = BitVec.ofNat 64 kk := (hm1.regs _ _ hrsi1).trans hr15
  have e_rbp : reg st1.data .rbp = BitVec.ofNat 64 kk :=
    (hm1.regs _ _ hrbp1).trans (trunc_eval hk32 hdx)
  have ekk : (reg st1.data .rsi).toNat = kk := by
    rw [e_rsi, BitVec.toNat_ofNat]; omega
  have hlab : Kraken.label! extendL = Kraken.label! gpowExtendLabel := rfl
  rw [hlab] at hpc1
  refine Init.eventually_at hpc1 (Eventually.bind (hext σ c.h0 c.t0 st1.data
    ⟨cr1.gpowPre C e_rsp (hdf1.trans hst.df) e_rdi, by rw [ekk]; exact hkk⟩) fun st2 h2 ↦ ?_)
  rcases h2 with ⟨hpc2, hrsp2, σ', h', hpost⟩ | hs
  swap
  · exact .done _ (hstop _ hs)
  rw [e_rdi, ekk] at hpost
  obtain ⟨hdf2, hrp, hown, hgp, hswap, hmv, -, hco, hdj, hhk⟩ := hpost
  have hsv := hrp.1
  have cr2 := cr1.callBlocks (P := []) (O := c.h0.blocks c.t0) (N := h'.blocks (c.t0.extend kk))
    (Q := []) C e_rsp hrp (fun q hq ↦ .inr (.inl hq)) (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inl hq
      · exact .inr hq
      · exact hq.elim) hown (by simp) (by simp) hgp hinv
    (by simpa [tableNew] using hswap) hmv hdj hco hhk
  refine cont st2 σ' h' ⟨by rw [hpc2, hret1, Nat.add_assoc, b16_next], by rw [hrsp2, e_rsp],
    (hsv.1 .rbx rfl).trans ((hk1' .rbx (by simp)).trans hst.rbx),
    (hsv.1 .r12 rfl).trans ((hk1' .r12 (by simp)).trans hst.r12),
    (hsv.1 .r13 rfl).trans ((hk1' .r13 (by simp)).trans hst.r13), hdf2, cr2⟩
    ((hsv.1 .r14 rfl).trans ((hk1' .r14 (by simp)).trans hr14))
    ((hsv.1 .r15 rfl).trans ((hk1' .r15 (by simp)).trans hr15))
    ((hsv.1 .rbp rfl).trans e_rbp)

/-- **`grow_to(k)`**: from `b2` with `k` in EDX, at `b4` with the table `growTo k`, `k / 64` in R14
and `k` in R15 and EDX. -/
theorem grow (hp : Placed code k) (hdk : DfKept) (C : Ctx c) (hext : ExtendAbort c.rt c.S)
    {σ : RtState} {tb : Option GPowHdr} {R : MachineState → Prop} (hstop : ∀ st, AllocAbort st → R st)
    {kk : Nat} (hkk : kk < maxIndex) {st : MachineState} (hst : At k c σ c.h0 c.t0 tb b2Offset st)
    (hdx : (reg st.data .rdx).setWidth 32 = BitVec.ofNat 32 kk)
    (cont : ∀ st' σ' h', At k c σ' h' (c.t0.growTo kk) tb b4Offset st' →
      reg st'.data .r14 = BitVec.ofNat 64 (kk / 64) → reg st'.data .r15 = BitVec.ofNat 64 kk →
      (reg st'.data .rdx).setWidth 32 = BitVec.ofNat 32 kk → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk32 : kk < 2 ^ 32 := by rw [maxIndex] at hkk; omega
  have hinv := C.inv0
  have hle := hinv.strides_le
  -- `b2`.
  have hwf2 := gp_wf (vs := fun _ ↦ 0) (ret := 0) C hst.cr (n := 136) (by decide)
  have hm2 : Match (Env.ofMachine st.data [(c.a, 136)]) gpS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show reg st.data .rbx = c.a + BitVec.ofInt 64 0
    rw [hst.rbx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine FindProof.run_block hdk (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) p2.run hwf2
    (fun _ h ↦ by rw [p2_exit] at h; cases h) hst.pc hm2 fun st2 hm2' hpc2 hdf2 ↦ ?_
  obtain ⟨hrsi2, hr142, hr152, hk2⟩ := p2_regs
  have hd2 : st2.data.dmem = st.data.dmem := hm2'.dmem_eq hwf2 p2_mem
  have hlen : (Env.ofMachine st.data [(c.a, 136)]).load 0 16 8 =
      BitVec.ofNat 64 c.t0.strides.size :=
    load_len hst.cr.gp rfl rfl
  have hkHi : kHi.eval (Env.ofMachine st.data [(c.a, 136)]) = BitVec.ofNat 64 (kk / 64) :=
    kHi_eval hk32 hdx
  have htr : (Sym.un .trunc .W32 (.reg .rdx)).eval (Env.ofMachine st.data [(c.a, 136)]) =
      BitVec.ofNat 64 kk := trunc_eval hk32 hdx
  have r14 : reg st2.data .r14 = BitVec.ofNat 64 (kk / 64) := (hm2'.regs _ _ hr142).trans hkHi
  have r15 : reg st2.data .r15 = BitVec.ofNat 64 kk := (hm2'.regs _ _ hr152).trans htr
  have rsi : reg st2.data .rsi = BitVec.ofNat 64 c.t0.strides.size := (hm2'.regs _ _ hrsi2).trans hlen
  have hk2' : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .rdx, .rbp], reg st2.data r = reg st.data r :=
    fun r hr ↦ hm2'.regs _ _ (hk2 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact mem_rm (by simp [regs16]) rfl))
  have hult : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 →
      (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := fun a b ha hb ↦ by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hc : (SBool.not (.cmp .ult .W64 kHi (.load 0 16 8))).eval
      (Env.ofMachine st.data [(c.a, 136)]) = !decide (kk / 64 < c.t0.strides.size) := by
    show (!(CmpOp.apply .ult .W64 (kHi.eval (Env.ofMachine st.data [(c.a, 136)]))
      ((Env.ofMachine st.data [(c.a, 136)]).load 0 16 8))) = _
    rw [hkHi, hlen]
    simp only [CmpOp.apply, low_W64]
    rw [hult _ _ (by omega) (by omega)]
  rw [p2_exit] at hpc2
  simp only [PcOk, hc] at hpc2
  have hst2 : ∀ o, st2.pc = Host.addrOf (k + o) → At k c σ c.h0 c.t0 tb o st2 := fun o hpc ↦
    At.keep C hst hpc (fun r hr ↦ hk2' r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hdf2 hd2
  by_cases hcov : kk / 64 < c.t0.strides.size
  · -- Covered: `b3`, on to `b4`.
    have hg : c.t0.growTo kk = c.t0 := by
      unfold GPow.growTo
      rw [stride_eq]
      split_ifs with h
      · omega
      · rfl
    simp only [hcov, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
    have hwf3 : (Env.ofMachine st2.data []).WF := Env.wf_of trivial .nil
    refine FindProof.run_block hdk (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) p3.run hwf3
      (fun _ h ↦ by rw [p3_exit] at h; cases h) (by rw [hpc2, Nat.add_assoc, b2_next])
      (match_ofMachine trivial trivial trivial trivial trivial) fun st3 hm3 hpc3 hdf3 ↦ ?_
    have hk3 : ∀ r ∈ regs16, reg st3.data r = reg st2.data r := fun r hr ↦ hm3.regs _ _ (p3_regs r hr)
    rw [p3_exit] at hpc3
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Env.ofMachine_regs] at hpc3
    rw [show st2.data.regs.get64 .r14 = reg st2.data .r14 from rfl, r14,
      show st2.data.regs.get64 .rsi = reg st2.data .rsi from rfl, rsi,
      hult _ _ (by omega) (by omega)] at hpc3
    simp only [hcov, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    refine cont st3 σ c.h0 ?_ ((hk3 .r14 (by simp [regs16])).trans r14)
      ((hk3 .r15 (by simp [regs16])).trans r15)
      (by rw [hk3 .rdx (by simp [regs16]), hk2' .rdx (by simp)]; exact hdx)
    rw [hg]
    exact At.keep C (hst2 b3Offset (by rw [hpc2, Nat.add_assoc, b2_next]))
      (by rw [hpc3, Nat.add_assoc, b3_next]) (fun r hr ↦ hk3 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp [regs16])) hdf3 (hm3.dmem_eq hwf3 p3_mem)
  · -- Not covered: `b16` calls `GPow::extend(self, k)`, `b17` on to `b4`.
    have hg : c.t0.growTo kk = c.t0.extend kk := by
      unfold GPow.growTo
      rw [stride_eq]
      split_ifs with h
      · rfl
      · omega
    obtain ⟨hinv1, hcov1, -, -⟩ := hinv.growTo hkk
    rw [hg] at hinv1 hcov1
    rw [GPow.covers_iff] at hcov1
    simp only [hcov, decide_false, Bool.not_false, ↓reduceIte] at hpc2
    rw [hp.label label_4_at, label_4_eq] at hpc2
    have hat2 := hst2 b16Offset hpc2
    refine callExtend hp hdk C hext hstop hat2 r14 r15 (by rw [hk2' .rdx (by simp)]; exact hdx) hkk hinv1
      fun st' σ' h' hat' h14 h15 hbp ↦ ?_
    -- `b17`: EDX back from EBP, the strides' count, on to `b4`.
    have hwf7 := gp_wf (vs := fun _ ↦ 0) (ret := 0) C hat'.cr (n := 136) (by decide)
    have hm7 : Match (Env.ofMachine st'.data [(c.a, 136)]) gpS st'.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
      show reg st'.data .rbx = c.a + BitVec.ofInt 64 0
      rw [hat'.rbx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine FindProof.run_block hdk (b17_in_code.trans hp.1 (List.cons_ne_nil _ _)) p17.run hwf7
      (fun _ h ↦ by rw [p17_exit] at h; cases h) hat'.pc hm7 fun st7 hm7' hpc7 hdf7 ↦ ?_
    obtain ⟨hrdx7, hrsi7, hk7⟩ := p17_regs
    have hd7 : st7.data.dmem = st'.data.dmem := hm7'.dmem_eq hwf7 p17_mem
    have hlen7 : (Env.ofMachine st'.data [(c.a, 136)]).load 0 16 8 =
        BitVec.ofNat 64 (c.t0.extend kk).strides.size := load_len hat'.cr.gp rfl rfl
    have hle7 := hinv1.strides_le
    have hc7 : (SBool.cmp .ult .W64 (.reg .r14) (.load 0 16 8)).eval
        (Env.ofMachine st'.data [(c.a, 136)]) = true := by
      show CmpOp.apply .ult .W64 (reg st'.data .r14) ((Env.ofMachine st'.data [(c.a, 136)]).load 0 16 8) = _
      rw [h14, hlen7]
      simp only [CmpOp.apply, low_W64]
      rw [hult _ _ (by omega) (by omega)]
      exact decide_eq_true hcov1
    rw [p17_exit] at hpc7
    simp only [PcOk, hc7, ↓reduceIte] at hpc7
    rw [hp.label label_6_at, label_6_eq] at hpc7
    have hk7' : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15], reg st7.data r = reg st'.data r :=
      fun r hr ↦ hm7'.regs _ _ (hk7 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact mem_rm (by simp [regs16]) rfl))
    refine cont st7 σ' h' ?_ ((hk7' .r14 (by simp)).trans h14) ((hk7' .r15 (by simp)).trans h15) ?_
    · rw [hg]
      exact At.keep C hat' hpc7 (fun r hr ↦ hk7' r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hdf7 hd7
    · rw [show reg st7.data .rdx = st7.data.regs.get64 .rdx from rfl, hm7'.regs _ _ hrdx7]
      show (UnOp.apply .trunc .W32 (reg st'.data .rbp)).setWidth 32 = _
      rw [hbp]
      apply BitVec.eq_of_toNat_eq
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega

end

end ProverX64V3Clmul.Hints.LogMissProof
