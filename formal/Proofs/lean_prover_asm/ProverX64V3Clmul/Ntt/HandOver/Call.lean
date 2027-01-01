module

public import ProverX64V3Clmul.Ntt.HandOver.Own

/-!
# `hand_over`'s task loop: a task's call of the sink

`call_step`: from the sink's call through its vtable (a division's walk's leaf, `HoCode.divOk`), the
sink's call on block `t` (`SinkSpecR`), then the walk after it (`HoCode.retOk`) to the next task's
head or, after the last, the loop's exit (`Exit`). The call's precondition: the rows are the
window's (`ksAt_rows`), the sink's invariant, the block's readiness from the calls' effects
(`ReadyE`) moved to memory (`SinkSeq.transfer`), the stack and the regions apart; its return gives
one more call to the claim's run (`acc_call`) and keeps what the loop keeps (`safe_call`).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

/-- **After the claim's last task**: the calls' effects up to `Same` but for the bytes `Acc` leaves
unstated, RSP the frame's `8`, RBP, R12, R13 and the frame's bytes from `8` kept, the kept bytes the
start's, memory changed only in `Wr`, the direction flag clear. -/
structure Exit [Kraken.Labels] (x : Ctx) (m : MachineData) : Prop where
  acc : ∃ G σ, Acc x.rt x.Stk x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G σ m.dmem (x.E x.c.stop)
  rsp : reg m .rsp = x.F + 8#64
  saved : x.Saved3 m
  frame : x.FrameAt m.dmem
  keep : ∀ p, x.Keep p → m.dmem.get? p = x.m0.dmem.get? p
  wr : SameOutside x.m0.dmem m.dmem x.Wr
  df : m.df = false

/-- What task `t` leads to: a stop entry, the next task's head, or the loop's exit. -/
def Out [Host] (Stp : MachineState → Prop) (x : Ctx) (k t : Nat) (st : MachineState) : Prop :=
  Stp st ∨ (st.pc = Host.addrOf (k + x.L.head) ∧ ∃ G σ, Head x G σ (t + 1) st.data) ∨
    (st.pc = Host.addrOf (k + x.L.exit) ∧ Exit x st.data)

end

public section

/-- The `n` bytes below RSP and the return address, as an interval. -/
theorem scratchRet_iff' {m : MachineData} {n : Nat} (h1 : n ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    {p : BitVec 64} : scratchRet m n p ↔ (rspOf m).toNat - n ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := by
  have hb : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; omega
  unfold scratchRet
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb]
  omega

theorem scratch_iff' {m : MachineData} {n : Nat} (h1 : n ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    {p : BitVec 64} : scratch m n p ↔ (rspOf m).toNat - n ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := by
  have hb : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; omega
  unfold scratch
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb]
  omega

end

public section
variable [Host] {x : Ctx}

namespace Ctx.Ok
variable (h : x.Ok)
include h

/-- The sink's stack and its return address's slot, from the frame's base, are `Stk`'s. -/
theorem sink_stk {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratchRet m x.Ss p) :
    x.Stk p := by
  have := h.frNw; have := h.fsz8; have := h.ssF
  rw [scratchRet_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  by_cases hlt : p.toNat < x.F.toNat
  · exact h.sinkStk p (by omega) hlt
  · have hs := h.slotStk (p.toNat - x.F.toNat) (by omega)
    rwa [show x.F + BitVec.ofNat 64 (p.toNat - x.F.toNat) = p by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at hs

/-- The sink's scratch stack is below the frame. -/
theorem sink_scratch_lt {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratch m x.Ss p) :
    p.toNat < x.F.toNat := by
  have := h.frNw; have := h.fsz8; have := h.ssF
  rw [scratch_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  exact hp.2

theorem sink_scratch {m : MachineData} (hr : rspOf m = x.F) {p : BitVec 64} (hp : scratch m x.Ss p) :
    x.Stk p := by
  have := h.frNw; have := h.fsz8; have := h.ssF
  rw [scratch_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hp
  exact h.sinkStk p hp.1 hp.2

/-- The return address's slot of the sink's call, at the frame's base, is `Stk`'s. -/
theorem slot_stk {p : BitVec 64} (hp : InRange x.F 8 p) : x.Stk p := by
  obtain ⟨e, hi⟩ := inRange_base hp
  rw [← e]
  exact h.slotStk _ hi

omit [Host] h in
/-- **A byte the loop may not change** (off `Wr`) is `Safe` and off `Stk`. -/
theorem safe_of_not_wr {p : BitVec 64} (hp : ¬ x.Wr p) : Safe x.σ0 x.T x.lines x.m0 x.J x.H p ∧ ¬ x.Stk p := by
  refine ⟨⟨fun h1 ↦ hp (.inr (.inl h1)), fun h1 ↦ hp (.inr (.inr (.inr (.inl h1)))), ?_,
    fun b hb hin ↦ hp (.inr (.inr (.inl ⟨b, hb, hin⟩))),
    fun i hi hin ↦ hp (.inr (.inr (.inr (.inr (.inr ⟨i, hi, hin⟩)))))⟩, fun h1 ↦ hp (.inl h1)⟩
  cases hg : x.m0.dmem.get? p
  · exact absurd (by rw [hg]; rfl) fun h1 ↦ hp (.inr (.inr (.inr (.inr (.inl h1)))))
  · rfl

/-- The sink's bytes are not the runtime's and are data memory, at the claim's start. -/
theorem j_ok {p : BitVec 64} (hp : x.J p) : ¬ x.σ0.own p ∧ (x.m0.dmem.get? p).isSome :=
  ⟨(h.offRt p (.inr hp)).1, h.seq.mapped _ p h.inv.2.2.2.2.2.2.1 hp⟩

/-- The sink's bytes are none of the memory the runtime could change at the claim's start. -/
theorem j_rtMem {p : BitVec 64} (hp : x.J p) : ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := by
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact (h.j_ok hp).1 h1
  · exact some_none (h.j_ok hp).2 h1
  · exact (h.offRt p (.inr hp)).2.2 i hi (.inr h1)

/-- Block `t`'s rows' bytes are the window's. -/
theorem row_rs {t : Nat} (ht : t < x.held / 2 ^ x.lr) {i : Nat} (hi : i < 8 * (2 ^ x.lr * x.numNtts)) :
    InRegions x.rs (x.w + BitVec.ofNat 64 (8 * (t * (x.numNtts * 2 ^ x.lr))) + BitVec.ofNat 64 i) := by
  refine ⟨winRegion x.w x.numNtts x.held, by simp [HoArgs.rs], ?_⟩
  rw [Sym.addr_add]
  have := h.rowIdx_lt ht (y := 2 ^ x.lr * x.numNtts - 1)
  have hc : 0 < 2 ^ x.lr * x.numNtts := by omega
  have := this (by omega)
  exact inRange_add' (by show _ < 8 * (x.held * x.numNtts); omega)

end Ctx.Ok

end

public section
variable [Host] {Stp : MachineState → Prop} {x : Ctx} {code : List Directive} {k : Nat}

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
    Eventually (step1 Host.exe) (Out Stp x k t) st2 := by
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
  have ebx : reg st2.data x.L.bR = BitVec.ofNat 64 x.c.stop := by
    rw [hreg2 _ hcs.2.1, ereg _ (by simp), hd.rb]
  have ec2 : reg st2.data x.L.cR = BitVec.ofNat 64 (t + x.L.inc.toNat) := (hreg2 _ hcs.1).trans ec
  have hstop : x.c.stop < 2 ^ 64 := by
    have := h.stop_le; have := Nat.div_le_self x.held (2 ^ x.lr); have := h.fh; omega
  refine (ret_walk (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (fun _ _ h ↦ Kraken.Effects.AllAcc.step1 h) C hp
    ⟨fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩ h.frNw
    (fun i hi ↦ acc2.kept _ (h.frSafe i hi).not_rtMem (h.frSafe i hi).2.2.1) (hpc2.trans hret) (by rw [hrsp2, ersp])
    ebx ec2 hstop (by have := hd.hi; omega)).bind fun st4 ⟨hd4, hrsp4, hk, hcR, hdf4, hcase⟩ ↦ ?_
  have hsv : x.Saved3 st4.data := by
    intro r hr
    have hr5 : r ∈ [Reg64.rbp, .r12, .r13, x.L.bR, x.L.eR] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp
    have hcs' : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    rw [hk r hr5, hreg2 r hcs', ereg r (by simp only [List.mem_cons] at hr ⊢; tauto)]
    exact hd.saved r hr
  rcases hcase with ⟨hlast, hpc4⟩ | ⟨hnext, hpc4⟩
  · -- The last task: the loop's exit.
    exact .done _ (.inr (.inr ⟨hpc4, ⟨_, _, by rw [hd4, hlast]; exact acc2⟩, hrsp4, hsv,
      fun i h1 h2 ↦ by rw [hd4]; exact frame2 i h1 h2, fun p hp' ↦ by rw [hd4]; exact keep2 p hp',
      fun p hp' ↦ by rw [hd4]; exact wr2 p hp', hdf4.trans hdf2⟩))
  · -- The next task's head.
    refine .done _ (.inr (.inl ⟨hpc4, _, _, ⟨by have := hd.lo; omega, by have := hd.hi; omega, hcR, ?_, ?_,
      hrsp4, hsv, fun i h1 h2 ↦ by rw [hd4]; exact frame2 i h1 h2, fun p hp' ↦ by rw [hd4]; exact keep2 p hp',
      fun p hp' ↦ by rw [hd4]; exact wr2 p hp', by rw [hd4]; exact acc2, hdf4.trans hdf2⟩⟩))
    · exact (hk _ (by simp)).trans ebx
    · rw [hk x.L.eR (by simp), hreg2 _ hcs.2.2]
      exact ee

/-- **A task's call of the sink**, from the call through the vtable to the next task's head, the
loop's exit or a stop entry. -/
theorem call_step (h : x.Ok) (hsink : SinkSpecR Stp x.rt x.Ss x.s x.j x.J x.H) (C : HoCode code x.L) (hp : Placed code k) {G : BitVec 64 → Prop}
    {σ : RtState} {t : Nat} {d : MachineData} (hd : Head x G σ t d) (hR : x.ReadyE t) (hc0 : x.chunk ≠ 0)
    {st : MachineState} (hst : AtCall x k d st) : Eventually (step1 Host.exe) (Out Stp x k t) st := by
  have hstop := h.stop_le
  have hcount : t < x.held / 2 ^ x.lr := by have := hd.hi; omega
  have hlr := h.lr
  have hfh := h.fh
  have hth := h.num.mul_lt_held hcount
  have hch := h.num.chunk
  have hcpos : 0 < x.chunk := Nat.pos_of_ne_zero hc0
  have hchunk : x.chunk = x.numNtts * 2 ^ x.lr := rfl
  have hFn := h.frNw; have h8 := h.fsz8; have hSs := h.ssF; have h16 := h.f16
  obtain ⟨hpc', hret, erdi, ersi, erdx, ercx, ersp, ereg', ec, ee, hsame, hkept, hdf⟩ := hst.regs h.num h8 hFn
    (h.words hd.keep) (h.headEnv_wf hd.acc.kept) hcount hd.rc
  obtain ⟨mc, pc⟩ := st
  change reg mc .rdi = _ at erdi
  change reg mc .rsi = _ at ersi
  change reg mc .rdx = _ at erdx
  change reg mc .rcx = _ at ercx
  change rspOf mc = _ at ersp
  change ∀ r ∈ [Reg64.rbp, .r12, .r13, x.L.bR], reg mc r = reg d r at ereg'
  change reg mc _ = _ at ec
  change reg mc _ = _ at ee
  change SameOutside d.dmem mc.dmem _ at hsame
  change Kept d.dmem mc.dmem at hkept
  change mc.df = _ at hdf
  change retOf mc = _ at hret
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
  change pc = x.s.entry at hpc'
  subst hpc'
  have hstackOk : StackOk mc x.Ss := by
    refine ⟨by rw [ersp]; omega, by rw [ersp]; omega, fun i hi ↦ ?_⟩
    have hsr : scratchRet mc x.Ss (rspOf mc - BitVec.ofNat 64 x.Ss + BitVec.ofNat 64 i) := by
      rw [scratchRet_iff' (by rw [ersp]; omega) (by rw [ersp]; omega), ersp,
        toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    exact acc.kept _ (h.stkSafe _ (hstk _ hsr)).not_rtMem (h.stkSafe _ (hstk _ hsr)).2.2.1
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
  have hpreS := hsink σ x.lr (x.first t) (x.rows (x.E t) t) mc ⟨hrtpre,
    erdi, by rw [ersi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold HoArgs.first; omega)],
    by rw [ercx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hch, hxl, hchunk, Nat.mul_comm],
    by rw [erdx, hxs]; exact hks,
    hinv hR.1, hPre, hdone _ hd0, by rw [hxl]; exact hfits _ _ _ hf0,
    hdf.trans hd.df, by rw [ersp]; exact h16,
    fun p hp' hj ↦ (h.stkSafe _ (hstk p hp')).1 hj,
    fun p hj ↦ ⟨(acc.j_ok hJ hj).1, (h.offRt p (.inr hj)).2.1⟩,
    by rw [hH]; exact hd.acc.heapLive, hoff,
    fun i hi ↦ acc.safe_not_own (h.rs_safe (hrow i hi)), hgot,
    fun i hi hj ↦ h.rsJ _ (hrow i hi) hj, fun i hi b hb ↦ acc.safe_not_heap (h.rs_safe (hrow i hi)) b hb,
    fun p hp' ↦ h.fresh p (acc.rtMem_back hp'), hoffH⟩
  refine (hpreS.bind fun st2 hst2 ↦ ?_)
  rcases hst2 with ⟨hpc2, hrsp2, ⟨⟨σ', hrel, hpost, hfr⟩, hsaved, hdf2, hhole⟩⟩ | hstop
  · exact ret_step h C hp hd ersp ereg' ec ee hsame keepc acc hpost hPre hrel hfr hsaved hdf2 hhole hpc2 hrsp2
      hret
  · exact .done _ (.inl hstop)

end

end ProverX64V3Clmul.Ntt.HandOver
