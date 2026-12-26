module

public import ProverX64V3Clmul.Ntt.HandOver.Loop
public import ProverAsm.Runtime.LocalJob

/-!
# `hand_over`'s task loop with the sink's sequential contract

The loop that `transform` runs itself, with one thread or one task: each task's call of the sink meets the sink's
sequential contract (`SinkSpecR`). The C library may give its own pages back to the system along a call
(`Acc.kept`).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

public section

section
variable [Host] {x : Ctx} {code : List Directive} {k : Nat}

/-- A thread's word is none the runtime could change at the loop's start. -/
theorem Ctx.Ok.word_rt (h : x.Ok) {i : Nat} (hi : i < x.T) {q : BitVec 64} (hq : ThreadWord x.tbs i q) :
    ¬ RtMem x.σ0 x.T x.lines x.m0.dmem q := by
  have hw := (h.tls i hi).2.2.2.2.2.1 q hq
  rintro (h1 | h1 | ⟨j, hj, h1⟩)
  · exact hw.2.1 h1
  · exact some_none hw.1 h1
  · have hpos : 0 < (x.lines j).2 := by
      rcases Nat.eq_zero_or_pos (x.lines j).2 with h0 | h0
      · exfalso; unfold InRange lineBlock at h1; simp [h0] at h1
      · exact h0
    exact (h.tls i hi).2.2.2.2.2.2 q (.inr hq) _ ((h.tls j hj).2.1 hpos) h1

/-- **After the sink's call**: back at `ret`, the walk to the next task's head or, after the last
task, to the loop's exit. -/
theorem ret_step (h : x.Ok) (C : HoCode code x.L) (hp : Placed code k) {G G' : BitVec 64 → Prop}
    {σ σ' : RtState} {t : Nat} {d mc : MachineData} (hd : Head x G σ t d) (ersp : rspOf mc = x.F)
    (ereg : ∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR], reg mc r = reg d r)
    (ec : reg mc x.L.cR = BitVec.ofNat 64 (t + x.L.inc.toNat)) (ee : reg mc x.L.eR = x.e)
    (hsame : SameOutside d.dmem mc.dmem (InRange x.F 8))
    (keepc : ∀ p, x.Keep p → mc.dmem.get? p = x.m0.dmem.get? p)
    (acc : Acc x.rt x.Stk x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G' σ mc.dmem (x.E t))
    {st2 : MachineState} (hpost : SinkPost x.rt x.H σ σ' mc.dmem st2.data.dmem)
    (hpre : x.j.Pre (x.first t) (x.rows (x.E t) t) mc.dmem)
    (hrel : SinkRel x.j (RtFrame x.Ss σ σ' 0 noLines noLines mc) st2.data.dmem
      (x.j.eff (x.first t) (x.rows (x.E t) t) mc.dmem))
    (hfr : SameOutside mc.dmem st2.data.dmem fun p ↦ x.J p ∨ HeapAt x.H mc.dmem p ∨
      HeapAt x.H st2.data.dmem p ∨ RtFrame x.Ss σ σ' 0 noLines noLines mc p)
    (hsaved : SavedOff (RtMem σ 0 noLines mc.dmem) mc st2.data) (hdf2 : st2.data.df = false) (hhole : HoleKept mc st2.data)
    (hpc2 : st2.pc = retOf mc)
    (hrsp2 : rspOf st2.data = rspOf mc + 8#64) (hret : retOf mc = Host.addrOf (k + x.L.ret)) :
    Eventually (step1 Host.exe) (Out x k t) st2 := by
  have hFn := h.frNw; have h8 := h.fsz8
  have hJ : ∀ p, x.J p → ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := fun p hp' ↦ h.j_rtMem hp'
  have acc2 := acc_call h.seq acc hpost hpre hrel hsaved.2
    (fun p hp' ↦ ⟨h.sink_scratch ersp hp', h.stkSafe _ (h.sink_scratch ersp hp')⟩) hJ hhole
  rw [show x.j.eff (x.first t) (x.rows (x.E t) t) (x.E t) = x.E (t + 1) from (E_succ hd.lo).symm] at acc2
  have hsafe2 : ∀ p, Safe x.σ0 x.T x.lines x.m0 x.J x.H p → ¬ scratch mc x.Ss p →
      st2.data.dmem.get? p = mc.dmem.get? p := fun p hs hns ↦ safe_call acc hpost hfr hs hns
  have keep2 : ∀ p, x.Keep p → st2.data.dmem.get? p = x.m0.dmem.get? p := fun p hp' ↦
    (hsafe2 p (h.keep_safe hp') fun hsc ↦ h.keep_not_stk hp' (h.sink_scratch ersp hsc)).trans (keepc p hp')
  have wr2 : SameOutside x.m0.dmem st2.data.dmem x.Wr := fun p hp' ↦ by
    obtain ⟨hs, hn⟩ := Ctx.Ok.safe_of_not_wr hp'
    exact (hsafe2 p hs fun hsc ↦ hn (h.sink_scratch ersp hsc)).trans
      ((hsame p fun hin ↦ hn (h.slot_stk hin)).trans (hd.wr p hp'))
  have frame2 : x.FrameAt st2.data.dmem := fun i h8i hi ↦ by
    have hti := h.frame_toNat hi
    rw [hsafe2 _ (h.frSafe i hi) fun hsc ↦ by have := h.sink_scratch_lt ersp hsc; omega]
    rw [hsame _ fun hin ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hti] at hin
      omega]
    exact hd.frame i h8i hi
  have hcs := C.saved'
  have hreg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg mc r := fun r hr ↦ hsaved.1 r hr
  have hwf3 : (x.retEnv st2.data).WF :=
    Env.wf_of ⟨⟨fun i hi ↦ acc2.safe_kept (h.frSafe i hi), by unfold NoWrap; omega⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm3 : Match (x.retEnv st2.data) x.L.retS st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st2.data = x.F + BitVec.ofInt 64 8
      rw [hrsp2, ersp]; rfl, trivial⟩ trivial trivial trivial
  have ebx : reg st2.data x.L.bR = BitVec.ofNat 64 x.c.stop := by
    rw [hreg2 _ hcs.2.1, ereg _ (by simp), hd.rb]
  have ec2 : reg st2.data x.L.cR = BitVec.ofNat 64 (t + x.L.inc.toNat) := (hreg2 _ hcs.1).trans ec
  have hca : x.L.cAfter.eval (x.retEnv st2.data) = BitVec.ofNat 64 (t + 1) := by
    unfold HoSite.cAfter
    revert ec2
    cases x.L.inc
    · intro ec2
      show BinOp.apply .add .W64 (reg st2.data x.L.cR) (BitVec.ofNat 64 1) = _
      rw [ec2, Bool.toNat_false, Nat.add_zero, add_ofNat]
    · intro ec2
      rw [Bool.toNat_true] at ec2
      exact ec2
  have hstop : x.c.stop < 2 ^ 64 := by
    have := h.stop_le; have := Nat.div_le_self x.held (2 ^ x.lr); have := h.fh; omega
  have hcond : x.L.lastC.eval (x.retEnv st2.data) = decide (x.c.stop = t + 1) := by
    show CmpOp.apply .eq .W64 (reg st2.data x.L.bR) (x.L.cAfter.eval (x.retEnv st2.data)) = _
    rw [ebx, hca, ProverX64V3Clmul.Calib.eq_ofNat hstop (by have := hd.hi; omega)]
  have hok : ∀ lf ∈ C.lvR, lf.S.mem = [] ∧ lf.S.reg .rsp = some (.ptr 0 8) ∧
      (∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR, x.L.eR], lf.S.reg r = some (.reg r)) ∧
      lf.S.reg x.L.cR = some x.L.cAfter ∧
      ((((lf.conds == [(x.L.lastC, true)]) = true ∨ (lf.conds == [(x.L.lastC.not, false)]) = true) ∧
          lf.stop = .at x.L.exit) ∨
        (((lf.conds == [(x.L.lastC, false)]) = true ∨ (lf.conds == [(x.L.lastC.not, true)]) = true) ∧
          lf.stop = .at x.L.head)) := fun lf hlf ↦ by
    have := List.all_eq_true.mp C.okR lf hlf
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    obtain ⟨⟨⟨⟨hmem, hrsp⟩, hregs⟩, hcR⟩, hcase⟩ := this
    refine ⟨beq_iff_eq.mp hmem, beq_iff_eq.mp hrsp, fun r hr ↦ beq_iff_eq.mp (List.all_eq_true.mp hregs r hr),
      beq_iff_eq.mp hcR, ?_⟩
    rcases hcase with ⟨hc, hs⟩ | ⟨hc, hs⟩
    · exact .inl ⟨hc, beq_iff_eq.mp hs⟩
    · exact .inr ⟨hc, beq_iff_eq.mp hs⟩
  refine walk_cases hp C.wR hwf3.toWFRo (fun lf hlf ↦ ?_) (hpc2.trans hret) hm3
    fun lf hlf st4 ⟨hm4, hc4, hpc4⟩ ↦ ?_
  · rcases (hok lf hlf).2.2.2.2 with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs] <;> trivial
  obtain ⟨hmem, hrsp, hk, hcR, hcase⟩ := hok lf hlf
  have hd4 : st4.data.dmem = st2.data.dmem := hm4.dmem_eq hwf3 hmem
  have hsv : x.Saved3 st4.data := by
    intro r hr
    have hr5 : r ∈ [Reg64.rbp, .r12, .r13, x.L.bR, x.L.eR] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp
    have hcs' : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    refine (hm4.regs _ _ (hk r hr5)).trans ?_
    show reg st2.data r = _
    rw [hreg2 r hcs', ereg r (by simp only [List.mem_cons] at hr ⊢; tauto)]
    exact hd.saved r hr
  have hrsp4 : reg st4.data .rsp = x.F + 8#64 := (hm4.regs _ _ hrsp).trans rfl
  rcases hcase with ⟨hc, hs⟩ | ⟨hc, hs⟩
  · -- The last task: the loop's exit.
    have hlast : x.c.stop = t + 1 := by
      have h1 := cond_true hc4 hc
      rw [hcond] at h1
      simpa using h1
    rw [hs] at hpc4
    exact .done _ (.inr (.inr ⟨hpc4, ⟨_, _, by rw [hd4, hlast]; exact acc2⟩, hrsp4, hsv,
      fun i h1 h2 ↦ by rw [hd4]; exact frame2 i h1 h2, fun p hp' ↦ by rw [hd4]; exact keep2 p hp',
      fun p hp' ↦ by rw [hd4]; exact wr2 p hp', hm4.df.trans hdf2⟩))
  · -- The next task's head.
    have hnext : x.c.stop ≠ t + 1 := by
      have h1 := cond_false hc4 hc
      rw [hcond] at h1
      simpa using h1
    rw [hs] at hpc4
    refine .done _ (.inr (.inl ⟨hpc4, _, _, ⟨by have := hd.lo; omega, by have := hd.hi; omega, ?_, ?_, ?_,
      hrsp4, hsv, fun i h1 h2 ↦ by rw [hd4]; exact frame2 i h1 h2, fun p hp' ↦ by rw [hd4]; exact keep2 p hp',
      fun p hp' ↦ by rw [hd4]; exact wr2 p hp', by rw [hd4]; exact acc2, hm4.df.trans hdf2⟩⟩))
    · exact (hm4.regs _ _ hcR).trans hca
    · exact (hm4.regs _ _ (hk _ (by simp))).trans ebx
    · refine (hm4.regs _ _ (hk x.L.eR (by simp))).trans ?_
      show reg st2.data x.L.eR = _
      rw [hreg2 _ hcs.2.2]
      exact ee

/-- **A task's call of the sink**, from the call through the vtable to the next task's head, the
loop's exit or a stop entry. -/
theorem call_step (h : x.Ok) (C : HoCode code x.L) (hp : Placed code k) {G : BitVec 64 → Prop}
    {σ : RtState} {t : Nat} {d : MachineData} (hd : Head x G σ t d) (hR : x.ReadyE t) (hc0 : x.chunk ≠ 0)
    {S : SState} (hS : x.L.callOk S = true) {st : MachineState} (hm : Match (x.headEnv k d) S st.data)
    (hpc : Stop.Ok (x.headEnv k d) k st (.callAt (.load 7 0 8) x.L.ret)) :
    Eventually (step1 Host.exe) (Out x k t) st := by
  have hwf := h.headEnv_wf (k := k) hd.acc.kept
  obtain ⟨-, -, lw, lc, ll, -, ldata, -, -, -, lfr, llr, lent⟩ := h.head_loads (k := k) hd.keep
  simp only [HoSite.callOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrdi, hrsi⟩, hrdx⟩, hrcx⟩, hrsp⟩, hrbp⟩, hr12⟩, hr13⟩, hrb⟩, hre⟩, hrc⟩, hmem⟩ := hS
  obtain ⟨mc, pc⟩ := st
  change Match (x.headEnv k d) S mc at hm
  -- The task's numbers.
  have hstop := h.stop_le
  have hcount : t < x.held / 2 ^ x.lr := by have := hd.hi; omega
  have hlr := h.lr
  have hfh := h.fh
  have hth := h.mul_lt_held hcount
  have hcl := h.chunk_le hcount
  have hlen := h.len_lt
  have hch := h.chunk_lt
  have hcpos : 0 < x.chunk := Nat.pos_of_ne_zero hc0
  have hchunk : x.chunk = x.numNtts * 2 ^ x.lr := rfl
  have hrcd : (x.headEnv k d).regs x.L.cR = BitVec.ofNat 64 t := hd.rc
  -- The call's registers.
  have ersi : reg mc .rsi = BitVec.ofNat 64 (x.first t) := (hm.regs _ _ hrsi).trans (by
    show BinOp.apply .add .W64 ((x.headEnv k d).load 5 0 8) (BinOp.apply .shl .W64 ((x.headEnv k d).regs x.L.cR)
      ((Sym.un (.zext .W8) .W32 (.load 6 0 1)).eval (x.headEnv k d))) = _
    rw [lfr, eval_zext8' llr (by omega), hrcd, shl_ofNat _ hlr, add_ofNat]
    rfl)
  have erdx : reg mc .rdx = x.w + BitVec.ofNat 64 (8 * (t * (x.numNtts * 2 ^ x.lr))) := (hm.regs _ _ hrdx).trans (by
    show BinOp.apply .add .W64 ((x.headEnv k d).load 2 0 8) (BinOp.apply .shl .W64
      (BinOp.apply .mul .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).regs x.L.cR)) (BitVec.ofNat 64 3)) = _
    rw [lw, lc, hrcd, mul_ofNat, shl_ofNat _ (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    rw [← hchunk]
    ring)
  have ercx : reg mc .rcx = BitVec.ofNat 64 x.chunk := (hm.regs _ _ hrcx).trans (by
    show (if (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR)))
      (.load 2 8 8)).not.eval (x.headEnv k d) then (Sym.load 2 8 8).eval (x.headEnv k d)
      else (Sym.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR))).eval
        (x.headEnv k d)) = _
    have hsub : (Sym.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR))).eval
        (x.headEnv k d) = BitVec.ofNat 64 (x.len - x.chunk * t) := by
      show BinOp.apply .sub .W64 ((x.headEnv k d).load 2 16 8)
        (BinOp.apply .mul .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).regs x.L.cR)) = _
      rw [ll, lc, hrcd, mul_ofNat, sub_ofNat (by rw [Nat.mul_comm]; omega) hlen]
    have hc : (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR)))
        (.load 2 8 8)).not.eval (x.headEnv k d) = true := by
      show (!CmpOp.apply .ult .W64 ((Sym.bin .sub .W64 (.load 2 16 8)
        (.bin .mul .W64 (.load 2 8 8) (.reg x.L.cR))).eval (x.headEnv k d)) ((x.headEnv k d).load 2 8 8)) = true
      have hle : x.chunk ≤ x.len - x.chunk * t := by rw [Nat.mul_comm]; omega
      rw [hsub, lc, ProverX64V3Clmul.Calib.ult_ofNat (by omega) hch]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
      exact hle
    simp only [hc, ↓reduceIte]
    exact lc)
  have ersp : rspOf mc = x.F := (hm.regs _ _ hrsp).trans (BitVec.add_zero _)
  have erdi : reg mc .rdi = x.s.data := (hm.regs _ _ hrdi).trans ldata
  have ereg' : ∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR], reg mc r = reg d r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hm.regs _ _ hrbp
    · exact hm.regs _ _ hr12
    · exact hm.regs _ _ hr13
    · exact hm.regs _ _ hrb
  have ec : reg mc x.L.cR = BitVec.ofNat 64 (t + x.L.inc.toNat) := (hm.regs _ _ hrc).trans (by
    unfold HoSite.cCall
    cases x.L.inc
    · rw [Bool.toNat_false, Nat.add_zero]
      exact hrcd
    · show BinOp.apply .add .W64 ((x.headEnv k d).regs x.L.cR) (BitVec.ofNat 64 1) = _
      rw [hrcd, add_ofNat, Bool.toNat_true])
  have ee : reg mc x.L.eR = x.e := (hm.regs _ _ hre).trans (BitVec.add_zero _)
  have hFn := h.frNw; have h8 := h.fsz8; have hSs := h.ssF; have h16 := h.f16
  -- The call's block writes only the return address's slot, at the frame's base.
  have hsame : SameOutside d.dmem mc.dmem (InRange x.F 8) := fun p hp' ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp' (by
      rw [hmem, List.mem_singleton] at hw
      subst hw
      change x.regionsH[0]? = some (b, sz) at hb
      simp only [Ctx.regionsH, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      simp only at h1 h2
      omega)
  have hkept : Kept d.dmem mc.dmem := hm.kept_ro hwf
  obtain ⟨acc, hH⟩ := acc_stack hd.acc h.heapReads h.stkSafe h.stkGot
    (fun p hp' ↦ hsame p fun hin ↦ hp' (h.slot_stk hin)) hkept
  have keepc : ∀ p, x.Keep p → mc.dmem.get? p = x.m0.dmem.get? p := fun p hp' ↦
    (hsame p fun hin ↦ h.keep_not_stk hp' (h.slot_stk hin)).trans (hd.keep p hp')
  -- The rows.
  have hwin : x.WinEq mc.dmem x.m0.dmem := fun i hi ↦
    keepc _ (.inl ⟨winRegion x.w x.numNtts x.held, by simp [HoArgs.rs], inRange_add' hi⟩)
  have hxs : x.rows (x.E t) t = x.rows x.m0.dmem t := h.rows_congr (h.E_win t) hcount
  have hks := h.ksAt_rows hwin hcount
  have hxl := length_rows (x := x) (x.E t) t
  -- The sink's invariant and the block's readiness, from the calls' effects.
  obtain ⟨hinv, hdone, hfits, hpre⟩ := h.seq.transfer _ mc.dmem (x.E t)
    (fun p hp' ↦ ⟨acc.offJ p hp', fun ⟨b, hb, hin⟩ ↦ acc.offH p hp' b hb hin⟩) acc.rel
  obtain ⟨hd0, hf0, hp0⟩ := hR.2 t (Nat.le_refl _) hd.hi
  have hJ : ∀ p, x.J p → ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := fun p hp' ↦ h.j_rtMem hp'
  have hstk : ∀ p, scratchRet mc x.Ss p → x.Stk p := fun p hp' ↦ h.sink_stk ersp hp'
  have hrow : ∀ i < 8 * (x.rows (x.E t) t).length, InRegions x.rs (reg mc .rdx + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [erdx]; exact h.row_rs hcount (by rw [hxl] at hi; exact hi)
  have hrowpos : 0 < 8 * (x.rows (x.E t) t).length := by
    rw [hxl]; have : 0 < 2 ^ x.lr * x.numNtts := by rw [Nat.mul_comm]; exact hcpos
    omega
  have hpc' : pc = x.s.entry := by
    have h1 : pc = Int64.ofBitVec ((x.headEnv k d).load 7 0 8) := hpc.1
    rw [h1, lent, Int64.ofBitVec_toBitVec]
  subst hpc'
  have hstackOk : StackOk mc x.Ss := by
    refine ⟨by rw [ersp]; omega, by rw [ersp]; omega, fun i hi ↦ ?_⟩
    have hsr : scratchRet mc x.Ss (rspOf mc - BitVec.ofNat 64 x.Ss + BitVec.ofNat 64 i) := by
      rw [scratchRet_iff' (by rw [ersp]; omega) (by rw [ersp]; omega), ersp,
        toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    exact acc.safe_kept (h.stkSafe _ (hstk _ hsr))
  have hrtpre : RtPre x.rt x.Ss σ mc :=
    ⟨hstackOk, acc.rtAt.1, acc.rtAt.2.1, fun p hp' ↦ acc.safe_not_own (h.stkSafe _ (hstk p hp')),
      acc.rtAt.2.2, fun l hl i hi hp' ↦ GotApart.ne (h.stkGot _ (hstk _ hp')) l hl i hi rfl⟩
  have hnw : NoWrap (reg mc .rdx) (8 * (x.rows (x.E t) t).length) := by rw [erdx, hxs]; exact hks.1
  have hoff : OffStack mc x.Ss (reg mc .rdx) (8 * (x.rows (x.E t) t).length) := by
    refine ⟨hnw, apart_of_ne hnw hrowpos (by omega) fun i hi j hj he ↦ ?_⟩
    have hsr : scratchRet mc x.Ss (rspOf mc - BitVec.ofNat 64 x.Ss + BitVec.ofNat 64 j) := by
      rw [scratchRet_iff' (by rw [ersp]; omega) (by rw [ersp]; omega), ersp,
        toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    exact h.stkRs _ (hstk _ hsr) (he ▸ hrow i hi)
  have hgot : GotApart (reg mc .rdx) (8 * (x.rows (x.E t) t).length) := fun l hl i hi hin ↦ by
    obtain ⟨e, hj⟩ := inRange_base hin
    exact GotApart.ne (h.offRt _ (.inl (hrow _ hj))).2.1 l hl i hi (by rw [e])
  have hPre : x.j.Pre (x.first t) (x.rows (x.E t) t) mc.dmem := hpre _ _ (by rw [hxs]; exact hp0)
  have hoffH : ∀ b ∈ x.H mc.dmem, ∀ p, InRange b.1 b.2 p → ¬ scratchRet mc x.Ss p :=
    fun b hb p hin hsr ↦ acc.safe_not_heap (h.stkSafe _ (hstk p hsr)) b hb hin
  have hpreS := h.sink σ x.lr (x.first t) (x.rows (x.E t) t) mc ⟨hrtpre,
    erdi, by rw [ersi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold HoArgs.first; omega)],
    by rw [ercx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hch, hxl, hchunk, Nat.mul_comm],
    by rw [erdx, hxs]; exact hks,
    hinv hR.1, hPre, hdone _ hd0, by rw [hxl]; exact hfits _ _ _ hf0,
    hm.df.trans hd.df, by rw [ersp]; exact h16,
    fun p hp' hj ↦ (h.stkSafe _ (hstk p hp')).1 hj,
    fun p hj ↦ ⟨(acc.j_ok hJ hj).1, (h.offRt p (.inr hj)).2.1⟩,
    by rw [hH]; exact hd.acc.heapLive, hoff,
    fun i hi ↦ acc.safe_not_own (h.rs_safe (hrow i hi)), hgot,
    fun i hi hj ↦ h.rsJ _ (hrow i hi) hj, fun i hi b hb ↦ acc.safe_not_heap (h.rs_safe (hrow i hi)) b hb,
    fun p hp' ↦ h.fresh p (acc.rtMem_back hp'), hoffH⟩
  refine (hpreS.bind fun st2 hst2 ↦ ?_)
  rcases hst2 with ⟨hpc2, hrsp2, ⟨⟨σ', hrel, hpost, hfr⟩, hsaved, hdf2, hhole⟩⟩ | hstop
  · exact ret_step h C hp hd ersp ereg' ec ee hsame keepc acc hpost hPre hrel hfr hsaved hdf2 hhole hpc2 hrsp2
      hpc.2
  · exact .done _ (.inl hstop)

/-- **From the division on**: the walk to the sink's call (`divOk`), then the call. -/
theorem after_div (h : x.Ok) (C : HoCode code x.L) (hp : Placed code k) {G : BitVec 64 → Prop}
    {σ : RtState} {t : Nat} {d : MachineData} (hd : Head x G σ t d) (hR : x.ReadyE t) (hc0 : x.chunk ≠ 0)
    {i : Nat} {lv : List Leaf} {S0 : SState} (hw : run code C.jt C.cuts i S0 = some lv)
    (hok : x.L.divOk lv = true)
    {st : MachineState} (hm : Match (x.headEnv k d) S0 st.data) (hpc : st.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) (Out x k t) st := by
  have hwf := h.headEnv_wf (k := k) hd.acc.kept
  have hlv : ∀ lf ∈ lv, lf.stop = .callAt (.load 7 0 8) x.L.ret ∧
      ((x.L.inLeaf lf.conds = true ∧ x.L.callOk lf.S = true) ∨ x.L.outLeaf lf.conds = true) := fun lf hlf ↦ by
    have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact this
  refine walk_cases hp hw hwf (fun lf hlf ↦ by rw [(hlv lf hlf).1]; rfl) hpc hm fun lf hlf st' ⟨hm', hc', hpc'⟩ ↦ ?_
  obtain ⟨hs, hk | hk⟩ := hlv lf hlf
  · rw [hs] at hpc'
    exact call_step h C hp hd hR hc0 hk.2 hm' hpc'
  · have h1 : x.L.inC.eval (x.headEnv k d) = false := by
      unfold HoSite.outLeaf at hk
      simp only [Bool.or_eq_true] at hk
      exact cond_false hc' hk
    rw [h.inC_eval hd hc0] at h1
    cases h1

/-- **A task**, from its head. -/
theorem task_step (h : x.Ok) (C : HoCode code x.L) (hp : Placed code k) {G : BitVec 64 → Prop}
    {σ : RtState} {t : Nat} {st : MachineState} (hd : Head x G σ t st.data)
    (hpc : st.pc = Host.addrOf (k + x.L.head)) (hR : x.ReadyE t) :
    Eventually (step1 Host.exe) (Out x k t) st := by
  have hwf := h.headEnv_wf (k := k) hd.acc.kept
  have hm := h.match_head (k := k) hd
  obtain ⟨-, -, -, lc, ll, -⟩ := h.head_loads (k := k) hd.keep
  have hz := h.zeroC_eval (k := k) hd.keep
  have hokH := C.okH
  simp only [headOk, Bool.and_eq_true, beq_iff_eq] at hokH
  obtain ⟨⟨⟨⟨⟨⟨hrspP, hax32⟩, hr832⟩, hdx32⟩, hax64⟩, hr864⟩, hdx64⟩ := hokH
  have hFn := h.frNw; have h8 := h.fsz8
  refine walk_then hp C.wH hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, ?_, trivial⟩
  · -- The chunk `0`: the panic.
    intro st1 ⟨hm1, hc1, hpc1⟩
    have hwf4 : (x.stEnv k st1.data).WF :=
      Env.wf_of ⟨⟨fun i hi ↦ hm1.kept_ro hwf _ (hd.acc.safe_kept (h.frSafe i hi)), by unfold NoWrap; omega⟩, trivial⟩
        (List.pairwise_singleton _ _)
    have hm4 : Match (x.stEnv k st1.data) x.L.retS st1.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hm1.regs _ _ hrspP).trans rfl, trivial⟩ trivial trivial trivial
    refine walk_cases hp C.wP hwf4.toWFRo (fun lf hlf ↦ ?_) hpc1 hm4 fun lf hlf st' ⟨_, _, hpc'⟩ ↦ ?_
    · have := List.all_eq_true.mp C.okP lf hlf
      revert this
      cases lf.stop with
      | call l i =>
        intro this
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        show (x.stEnv k st1.data).ret = _
        rw [this.2]
        rfl
      | _ => intro this; cases this
    · have := List.all_eq_true.mp C.okP lf hlf
      revert this hpc'
      cases lf.stop with
      | call l i =>
        intro hpc' this
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        exact .done _ (.inl ⟨l, this.1, hpc'.1⟩)
      | _ => intro _ this; cases this
  · -- The 32-bit division.
    intro ⟨m1, pc1⟩ ⟨hm1, hc1, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hs := h.smallC_eval (k := k) hd.keep hc1.1
    have hc0 : x.chunk ≠ 0 := by
      have h1 : zeroC.eval (x.headEnv k st.data) = false := hc1.2.1
      rw [hz] at h1; simpa using h1
    have hl32 := hs.1
    have hc32 := hs.2
    have hr8 : m1.regs.get64 .r8 = BitVec.ofNat 64 x.chunk := (hm1.regs _ _ hr832).trans lc
    have hax : m1.regs.get64 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.len) :=
      (hm1.regs _ _ hax32).trans (by show UnOp.apply .trunc .W32 ((x.headEnv k st.data).load 2 16 8) = _; rw [ll])
    have hlow : ∀ v, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv ↦ by
      rw [toNat_low, BitVec.toNat_ofNat]; simp only [Width.bits]; omega
    have hlowt : (low .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x.len))).toNat = x.len := by
      simp only [UnOp.apply]; rw [toNat_low, toNat_ext, toNat_low, BitVec.toNat_ofNat]; simp only [Width.bits]; omega
    refine Eventually.bind (step_div (i := 0) (j := 1) (Or.inl rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix hp C.c32) hm1
      (by rw [hm1.regs _ _ hdx32]; rfl) (by
        rw [hr8]; intro h0; have := congrArg BitVec.toNat h0; rw [hlow _ hc32] at this; exact hc0 this)
      (by
        show x.divVars 0 = _
        simp only [Ctx.divVars, ↓reduceIte]
        rw [udivW, hax, hr8, hlowt, hlow _ hc32])
      (by
        show x.divVars 1 = _
        simp only [Ctx.divVars, Nat.one_ne_zero, ↓reduceIte]
        rw [umodW, hax, hr8, hlowt, hlow _ hc32])) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
    exact after_div h C hp hd hR hc0 C.w32 C.ok32 hm2 hpc2
  · -- The 64-bit division.
    intro ⟨m1, pc1⟩ ⟨hm1, hc1, hpc1⟩
    change pc1 = _ at hpc1
    subst hpc1
    have hc0 : x.chunk ≠ 0 := by
      have h1 : zeroC.eval (x.headEnv k st.data) = false := hc1.2.1
      rw [hz] at h1; simpa using h1
    have hr8 : m1.regs.get64 .r8 = BitVec.ofNat 64 x.chunk := (hm1.regs _ _ hr864).trans lc
    have hax : m1.regs.get64 .rax = BitVec.ofNat 64 x.len := (hm1.regs _ _ hax64).trans ll
    have hl := h.len_lt
    have hc := h.chunk_lt
    refine Eventually.bind (step_div (i := 0) (j := 1) (Or.inr rfl)
      (NativeRustcX64.Sym.Cfg.placed_infix hp C.c64) hm1
      (by rw [hm1.regs _ _ hdx64]; rfl) (by
        rw [hr8, low_W64]; intro h0; have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this; exact hc0 this)
      (by
        show x.divVars 0 = _
        simp only [Ctx.divVars, ↓reduceIte]
        rw [udivW, hax, hr8, low_W64, low_W64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hc])
      (by
        show x.divVars 1 = _
        simp only [Ctx.divVars, Nat.one_ne_zero, ↓reduceIte]
        rw [umodW, hax, hr8, low_W64, low_W64, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hc])) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
    exact after_div h C hp hd hR hc0 C.w64 C.ok64 hm2 hpc2

/-- **The task loop**, by the tasks left: from the head of task `t` to the loop's exit or a stop
entry. -/
theorem loop (h : x.Ok) (C : HoCode code x.L) (hp : Placed code k) :
    ∀ n t (G : BitVec 64 → Prop) (σ : RtState) (st : MachineState), x.c.stop - t ≤ n → Head x G σ t st.data →
      st.pc = Host.addrOf (k + x.L.head) → x.ReadyE t →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        (st'.pc = Host.addrOf (k + x.L.exit) ∧ Exit x st'.data)) st
  | 0, _, _, _, _, hn, hd, _, _ => absurd hd.hi (by omega)
  | n + 1, t, _, _, st, hn, hd, hpc, hR =>
    (task_step h C hp hd hpc hR).bind fun st' h' ↦ by
      rcases h' with hs | ⟨hpc', G', σ', hd'⟩ | hf
      · exact .done _ (.inl hs)
      · exact loop h C hp n (t + 1) G' σ' st' (by omega) hd' hpc' (h.readyE_succ hd.lo hd.hi hR)
      · exact .done _ (.inr hf)


/-- **What the loop did**, from what its exit keeps (`Exit.acc`, `Exit.keep`): memory the calls'
effects up to `Same` but for `Stk` and the memory the runtime could change outside the blocks it
handed out and still live; the runtime stepped (`RtStep`, the workers' scratches kept); the job's
heap in place (`JobHeap`); its blocks the start's or new (`HeapOld`'s shape); each block live and new since the
start in the heap or a line (`NewLiveIn` with the heap as `extra`), and the start's heap kept. -/
theorem Ctx.Ok.exit_post (h : x.Ok) {G : BitVec 64 → Prop} {σ : RtState} {mm : MachineData}
    (acc : Acc x.rt x.Stk x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G σ mm.dmem (x.E x.c.stop))
    (hkeep : ∀ p, x.Keep p → mm.dmem.get? p = x.m0.dmem.get? p) :
    (∃ d, x.j.Same d (x.E x.c.stop) ∧ SameOutside d mm.dmem (fun p ↦ x.Stk p ∨
      (RtMem x.σ0 x.T x.lines x.m0.dmem p ∧ ¬ NewLive x.σ0 σ x.T x.lines x.lines p))) ∧
    RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ x.lines x.m0 mm ∧
    JobHeap σ x.T x.tbs x.off x.lines x.H mm.dmem ∧
    (∀ b ∈ x.H mm.dmem, b ∈ x.H x.m0.dmem ∨ b ∉ x.σ0.live) ∧
    NewLiveIn x.σ0 σ x.T x.lines x.lines (x.H mm.dmem) ∧ ∀ b ∈ x.H x.m0.dmem, b ∈ x.H mm.dmem := by
  obtain ⟨d, hd, ho⟩ := acc.rel
  have hso : SameOutside x.m0.dmem mm.dmem (fun p ↦ ¬ x.Keep p) := fun p hp' ↦ hkeep p (not_not.mp hp')
  refine ⟨⟨d, hd, fun p hp' ↦ ho p fun hg ↦ hp' (acc.sub p hg)⟩,
    ⟨acc.rtAt, fun i hi ↦ ⟨?_, fun hpos ↦ acc.linesLive i hi hpos, (h.tls i hi).2.2.1,
      fun p hp' ↦ ⟨acc.safe_not_own (h.cell_safe hi hp'), ((h.tls i hi).2.2.2.1 p hp').2⟩,
      by rw [acc.threads.1]; exact (h.tls i hi).2.2.2.2.1, ?_, ?_⟩,
      fun i hi _ hp' ↦ .inr (.inr ⟨i, hi, hp'⟩), acc.keeps, acc.own, acc.newMem, acc.threads⟩,
    fun b hb ↦ ⟨acc.heapLive b hb, fun p hin ↦ ⟨(live_not_rtMem acc.rtAt (acc.heapLive b hb) hin).1,
      gotApart_live acc.rtAt (acc.heapLive b hb) hin, fun i hi hsc ↦ ?_⟩⟩,
    fun b hb ↦ (acc.heapOld b hb).elim .inl fun h' ↦ h'.elim .inr fun ⟨i, hi, he, hne⟩ ↦ absurd he (hne i hi),
    fun b hb hn ↦ hn.elim (acc.newInH b hb) .inr, acc.heapMono⟩
  · refine ProverAsm.Runtime.LocalJob.scratchAt_congr (h.tls i hi).1 (fun q hq ↦ hso q fun hn ↦ hn (.inr ⟨i, hi, hq⟩)) ?_
    rcases Nat.eq_zero_or_pos (x.lines i).2 with h0 | h0
    · intro j hj; rw [h0] at hj; omega
    · exact (acc.rtAt.2.1.2.2 _ (acc.linesLive i hi h0)).1
  · exact fun q hq ↦ ⟨acc.kept q (h.word_rt hi hq) ((h.tls i hi).2.2.2.2.2.1 q hq).1,
      fun ho ↦ h.word_rt hi hq (acc.own q ho), ((h.tls i hi).2.2.2.2.2.1 q hq).2.2⟩
  · intro q hq b hb hin
    by_cases hb0 : b ∈ x.σ0.live
    · exact (h.tls i hi).2.2.2.2.2.2 q hq b hb0 hin
    · exact (hq.elim (fun hc ↦ (h.cell_safe hi hc).not_rtMem) (h.word_rt hi)) (acc.newMem b hb hb0 q hin)
  · rcases acc.heapOld b hb with hbm | hbs | ⟨j, hj, he, hne⟩
    · exact ((h.heap b hbm).2 p hin).2.2 i hi hsc
    · rcases hsc with hc | hl'
      · exact acc.safe_not_heap (h.cell_safe hi hc) b hb hin
      · have hpos : 0 < (x.lines i).2 := by
          rcases Nat.eq_zero_or_pos (x.lines i).2 with h0 | h0
          · exfalso; unfold InRange lineBlock at hl'; simp [h0] at hl'
          · exact h0
        have hli := acc.linesLive i hi hpos
        have hl0 := (h.tls i hi).2.1 hpos
        have hla := acc.rtAt.2.1
        have hbl := acc.heapLive b hb
        have hne : b ≠ lineBlock (x.lines i) := fun he ↦ hbs (he ▸ hl0)
        exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (hla.2.2 _ hbl).2.1 (hla.2.2 _ hli).2.1
          (ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hla.2.1 hbl hli hne) hin hl'
    · exact absurd he (hne j hj)


end

end

end ProverX64V3Clmul.Ntt.HandOver
