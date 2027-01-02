module

public import ProverX64V3Clmul.Ntt.GatheredRun.GrowStates
public import ProverX64V3Clmul.Ntt.GatheredRun.Seg0
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job, segment 2: from the borrow of `SCRATCH` to `posix_memalign`

`seg2` is `LocalJob.walk` at boundary `2`. The closure's code takes the borrow (`borrow_run`).

- The lines hold what the claim needs, or have the capacity: boundary `3` (`Rest3`, `Ready`), with no call.
- Else the code calls `do_reserve_and_handle`, whose `finish_grow` calls `posix_memalign`
  (`ReservePcsSeg.to_memalign`). Each return is boundary `3` (`Rest3`, `Asked`).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)

set_option Elab.async false

public section

/-- `do_reserve_and_handle` starts with its label. -/
theorem reserve_at : ProverX64V3Clmul.Std.AllocGlobal2.code[0]? = some (.label reserveSym) := by decide +kernel

section
variable [Host] {k ka kf : Nat} {D : Disp} {κ : SrcKind} {y : GJob κ} {c : Claim} {m0 : MachineData} {γ : Ghost}

/-- **What the footprint of a claim needs of the job.** -/
theorem Site.footOk (h : Site D y) (hG : GrowOk D y)
    (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) : FootOk D y.W c γ where
  rows q hq := by
    obtain ⟨u1, u2, u3, -⟩ := h.use (.inr hq)
    refine ⟨u1, u2, u3, Classical.byContradiction fun hn => (h.winOff q hq.win).2 ?_⟩
    exact .inr (.inr (.inr (.inr (.inr (.inl hn)))))
  cells := hG.cells
  hands := hh

omit [Host] in
/-- `len` and the lines to add, as registers. -/
theorem reg_small {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

/-- **From the call of `do_reserve_and_handle` to `posix_memalign`.** The layout does not overflow, for a need of at most
`2 ^ 58` words. -/
theorem reserve_run (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hN : 640 ≤ D.S)
    (hg : y.need ≤ 2 ^ 58) (h0 : StackOk m0 D.S) (h16 : (rspOf m0).toNat % 16 = 8) {line : BitVec 64 × Nat} {len : Nat} {st : MachineState}
    (A : AtReserve k y m0 (cellOf D c) line len st)
    (hR : ReservePcsSeg.Room (resOf k m0 (cellOf D c) line (reg st.data)) st.data.dmem) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun s => ∃ nc, Nums y line len (reg st.data) nc ∧ 4 ≤ nc.toNat ∧
        ((line.2 = 0 ∧ ReservePcsSeg.AtMemalign (resOf k m0 (cellOf D c) line (reg st.data)) ka kf 98 nc
            (reg st.data .r12) st.data.dmem s) ∨
          (line.2 ≠ 0 ∧ ReservePcsSeg.AtMemalign (resOf k m0 (cellOf D c) line (reg st.data)) ka kf 66 nc 64#64
              st.data.dmem s ∧
            ReservePcsSeg.W8 s.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2)))) st := by
  have hshort := A.short
  have hfew := A.few
  have hle : len ≤ line.2 := A.scr.2.2.2.1.2
  have e1 : (BitVec.ofNat 64 len).toNat = len := reg_small (by omega)
  have e2 : (BitVec.ofNat 64 ((y.need + 7) / 8 - len)).toNat = (y.need + 7) / 8 - len := reg_small (by omega)
  have e3 : (BitVec.ofNat 64 line.2).toNat = line.2 := reg_small (by omega)
  have hptr := ReservePcsSeg.W8.of_wordAt A.scr.2.2.1
  rw [ProverX64V3Clmul.Trace.ofNat_toNat'] at hptr
  have hbase : gbase m0 + 128#64 = fr m0 0 := gbase_fr m0 0
  have hret : ReservePcsSeg.W8 st.data.dmem (gbase m0 + 128#64) (Host.addrOf (k + 1608)).toBitVec := by
    have hm : Mapped st.data.dmem (rspOf st.data) 8 := fun i hi => by
      rw [A.rsp, ← hbase, ProverAsm.Runtime.add_ofNat_add]
      exact hR.map _ (by omega)
    have e := ReservePcsSeg.W8.of_ret hm
    rwa [A.rsp, A.ret, ← hbase] at e
  have hS : ReservePcsSeg.Start (resOf k m0 (cellOf D c) line (reg st.data)) (BitVec.ofNat 64 len)
      (BitVec.ofNat 64 ((y.need + 7) / 8 - len)) st.data :=
    ⟨A.rsp.trans hbase.symm, A.rdi, A.rsi, A.rdx, A.rcx, A.r8, fun _ _ => rfl, A.df,
      ReservePcsSeg.W8.of_wordAt A.scr.2.1, by
        show ReservePcsSeg.W8 st.data.dmem (cellOf D c + 8#64 + 8#64) line.1
        rw [BitVec.add_assoc]
        exact hptr, hret⟩
  have hrun := ReservePcsSeg.to_memalign
    (C := X64.Conf.claim D.rt (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ)) hka hkf (A.pc.trans
    (hka.label reserve_at)) hS (by rw [e1, e2]; omega) (by
      show (BitVec.ofNat 64 line.2).toNat < 2 ^ 63
      rw [e3]
      omega) hR (acc_of (γ := γ) h0 hN h16)
  refine Eventually.monoR hrun fun s h => ?_
  rcases h with ⟨-, hb⟩ | ⟨nc, h1, _, h3, h4, -, h5⟩
  · -- the overflow would need `2 ^ 57` lines
    exfalso
    have hb : 2 ^ 57 ≤ X64.Reserve.newCap (BitVec.ofNat 64 len).toNat (BitVec.ofNat 64 ((y.need + 7) / 8 - len)).toNat
      (BitVec.ofNat 64 line.2).toNat 64 := hb
    rw [e1, e2, e3] at hb
    unfold X64.Reserve.newCap at hb
    simp only [show ¬ (64 : Nat) = 1 by decide, ite_false] at hb
    omega
  refine ⟨nc, ⟨hshort, hfew, hle, ?_, h4, A.rbx, A.r13, A.r14, A.r15⟩, h3, ?_⟩
  · rw [e1, e2] at h1
    omega
  · rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6, h7⟩
    · refine .inl ⟨?_, h6⟩
      have e := congrArg BitVec.toNat (show BitVec.ofNat 64 line.2 = 0#64 from h5)
      rw [e3] at e
      exact e
    · refine .inr ⟨fun hz => h5 ?_, h6, h7⟩
      show BitVec.ofNat 64 line.2 = 0#64
      rw [hz]

/-- **The end of segment 2 at `posix_memalign`**: `RtCallIn`, with boundary 3 at each return. -/
theorem asked_call (h : Site D y) (hG : GrowOk D y) {A : Prop} (hA : ¬ A)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} (hn : 3 ≠ n c)
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    (hB : ∀ tk st, Rest3 k ka kf D y c m0 tk st → B c m0 3 tk st) (hco : ClaimOf D.T D.job.tasks c)
    {line : BitVec 64 × Nat} (htok : γ.tok c.worker = lineTok line) {len : Nat} {sv : Reg64 → BitVec 64}
    {nc v : BitVec 64} {i : Nat} {d : DataMem} {st s : MachineState} (hpl : Solid D γ st.data.dmem)
    (hN : Nums y line len sv nc) (h4 : 4 ≤ nc.toNat)
    (hM : ReservePcsSeg.AtMemalign (resOf k m0 (cellOf D c) line sv) ka kf i nc v d s)
    (hv : (line.2 = 0 ∧ i = 98 ∧ v = sv .r12) ∨ (line.2 ≠ 0 ∧ i = 66 ∧ v = 64#64 ∧
      ReservePcsSeg.W8 s.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2)))
    (hS : Still D y c m0 s.data.dmem) (hF : ScratchF s.data.dmem (cellOf D c) line (2 ^ 64 - 1) len)
    (hc : SegCall D True y.W c m0 γ st.data.dmem D.rt.budget s.data) :
    RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ) D.stop s
      (SegPost D True A y.W Q n B c m0 2 γ st fun _ => False) := by
  have hroom := hG.room
  have h0 : StackOk m0 D.S := hS.pre.2.2.2.1
  have hb := gbase_toNat h0 (by omega)
  have hr : rspOf s.data = gbase m0 := hM.rsp
  have hdi : reg s.data .rdi = gbase m0 + 16#64 := hM.rdi
  have hsmall := hN.small
  -- the out word is in the frames of the growth
  have hout : ∀ q, InRange (gbase m0 + 16#64) 8 q → ∃ o, 16 ≤ o ∧ o < 24 ∧ q = gbase m0 + BitVec.ofNat 64 o :=
    fun q hq => ⟨16 + (q - (gbase m0 + 16#64)).toNat, by omega, by
      have : (q - (gbase m0 + 16#64)).toNat < 8 := hq
      omega, by
      rw [← ProverAsm.Runtime.add_ofNat_add]
      exact (BarFix.at_off _ q).symm⟩
  -- the lines stay in place across the call
  have hlines : ∀ (σ' : RtState) (G : BitVec 64 → Prop) (st' : MachineState),
      RtPost D.rt D.rt.budget γ.rt σ' G s.data st'.data → Mapped st'.data.dmem line.1 (lineBytes * line.2) := by
    intro σ' G st' hp i hi
    have hpos : 0 < line.2 := Nat.pos_of_ne_zero fun h' => by
      rw [h'] at hi
      exact Nat.not_lt_zero _ hi
    have hj : jWr D True y.W c m0 γ (line.1 + BitVec.ofNat 64 i) := by
      refine .inr (.inr (.inr ⟨lineBlock line, ?_, .inl trivial, ProverAsm.Runtime.inRange_ofLt hi⟩))
      rw [htok]
      unfold lineTok
      rw [ite_eq_left hpos]
      exact List.mem_singleton_self _
    have hf := hc.foot _ hj
    exact hp.1.2 _ (fun h' => h'.elim hf.2.2.1 False.elim) (hc.kept _ hf.2.1)
  -- the facts of boundary 3 that both returns share
  have asked : ∀ (σ' : RtState) (G : BitVec 64 → Prop) (st' : MachineState),
      RtPost D.rt D.rt.budget γ.rt σ' G s.data st'.data → (∀ q, G q → InRange (gbase m0 + 16#64) 8 q) →
      st'.pc = retOf s.data → rspOf st'.data = rspOf s.data + 8#64 → st'.data.df = false →
      Still D y c m0 st'.data.dmem ∧ Asked k ka kf y m0 (cellOf D c) line len sv nc st' := by
    intro σ' G st' hp hG' hpc hsp hdf
    have hG2 : ∀ q, G q → InRange (gbase m0 + 16#64) 8 q ∨ RtMem D.σ D.T D.lines D.mem q := fun q hq => .inl (hG' q hq)
    have hframe : ∀ o, 32 ≤ o → o < 136 → st'.data.dmem.get? (gbase m0 + BitVec.ofNat 64 o) =
        s.data.dmem.get? (gbase m0 + BitVec.ofNat 64 o) := fun o h1 h2 =>
      base_call h hco hS.stk h0 hroom hc hp hr hG2 (by omega) (by omega) (by omega)
    have hmid : ReservePcsSeg.Mid (resOf k m0 (cellOf D c) line sv) ka nc 64#64 v st'.data :=
      hM.mid.move hp.1.1 hdf hframe
    refine ⟨hS.call h hco hroom hpl hc hp hr hG2, ⟨by rw [hsp, hr], scratchF_congr hF
      (fun q hq => cell_call h hco hS.stk h0 hroom hc hp hG2 hq) (hlines σ' G st' hp), hN, ?_⟩⟩
    rw [hM.ret] at hpc
    rcases hv with ⟨v1, rfl, rfl⟩ | ⟨v1, rfl, rfl, v4⟩
    · exact .inl ⟨v1, hpc, hmid⟩
    · refine .inr ⟨v1, hpc, hmid, v4.move fun i hi => ?_⟩
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact base_call h hco hS.stk h0 hroom hc hp hr hG2 (by omega) (by omega) (by omega)
  have hrdx : (reg s.data .rdx).toNat = 64 * nc.toNat := hM.rdx
  refine hc.posix trivial hA hn (Nat.le_refl _)
    (.of_sub hS.pre.2.2.2.2.1 (hr.trans (gbase_sub m0)) (by decide) hM.mid.df) hM.pc ⟨6, by decide, ?_⟩ (by omega) ?_ (fun q hq => ?_)
    (fun q hq => ?_) (fun σ' q st' hp _ hax hw _ hal hpc hsp hdf => ?_) fun σ' st' hp hlr hax hpc hsp hdf => ?_
  · rw [hM.rsi]
    rfl
  · rw [hdi]
    show (gbase m0 + BitVec.ofNat 64 16).toNat + 8 ≤ 2 ^ 64
    have := h0.1
    have := h0.2.1
    rw [toNat_add_ofNat _ 16 (by omega)]
    omega
  · rw [hdi] at hq
    obtain ⟨o, -, h2, rfl⟩ := hout q hq
    exact .inr (.inl (gbase_stk h0 (by omega) (by omega)))
  · rw [hdi] at hq
    obtain ⟨o, h1, h2, rfl⟩ := hout q hq
    exact gbase_off_ret h0 hroom hr (by omega) (by omega)
  · rw [hdi] at hp hw
    obtain ⟨a1, a2⟩ := asked σ' _ st' hp (fun _ h' => h') hpc hsp hdf
    have hw8 := ReservePcsSeg.W8.of_wordAt hw
    rw [ProverX64V3Clmul.Trace.ofNat_toNat'] at hw8
    rw [hM.rsi] at hal
    rw [htok, hrdx]
    exact hB _ _ ⟨a1, line, len, .inr ⟨sv, nc, a2, .inr ⟨q, rfl, hax, hw8, hal⟩⟩⟩
  · obtain ⟨a1, a2⟩ := asked σ' _ st' hp (fun _ h' => h'.elim) hpc hsp hdf
    exact hB _ _ ⟨a1, line, len, .inr ⟨sv, nc, a2, .inl ⟨htok, hax, hlr.2⟩⟩⟩

/-- **Segment 2**: `LocalJob.walk` from the return of `register`, or from the borrow. -/
theorem seg2 (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D y) (hG : GrowOk D y)
    {A : Prop} (hA : ¬ A) {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} (hn : 3 ≠ n c)
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    (hB : ∀ tk st, Rest3 k ka kf D y c m0 tk st → B c m0 3 tk st) {st : MachineState}
    (hco : ClaimOf D.T D.job.tasks c) (r : Rests D y c m0 (γ.tok c.worker) st) (a : AtAlive k D y c m0 st)
    (hg : GhostOk D.rt D.T γ st.data.dmem) (hpl : Solid D γ st.data.dmem)
    (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun s => D.stop s ∨ SegPost D True A y.W Q n B c m0 2 γ st (fun _ => False) s ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ) D.stop s
          (SegPost D True A y.W Q n B c m0 2 γ st fun _ => False)) st := by
  have hO := h.ok
  have hroom := hG.room
  have hF := h.footOk hG hh
  have hs0 : StackOk m0 D.S := r.pre.2.2.2.1
  have hloc : ∀ q, scratchRet m0 D.S q → D.Local q := fun q hq => LocalJob.scratch_local r.stk hco hq
  have hff : ∀ q, jWr D True y.W c m0 γ q → ¬ D.Id q ∧ (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 :=
    fun q hq => foot_facts hO hF hco r.stk hg hpl hq
  have hfr : ∀ q, InRange (fr m0 0) 520 q → scratchRet m0 D.S q := fun q hq => by
    rw [← BarFix.at_off (fr m0 0) q, fr_add]
    exact fr_stk hs0 (by omega) (by
      have : (q - fr m0 0).toNat < 520 := hq
      omega)
  -- the walk's bytes are the footprint's
  have hW : ∀ q, InRange (fr m0 0) 520 q ∨ InRange (cellOf D c) scratchCellBytes q → jWr D True y.W c m0 γ q :=
    fun q hq => hq.elim (fun hq => .inr (.inl (hfr q hq))) fun hq => .inr (.inr (.inl ⟨trivial, hq⟩))
  have hap : ∀ q, InRange (cellOf D c) scratchCellBytes q → ¬ scratchRet m0 D.S q := fun q hq hq' =>
    hO.cell_loc hco.2.2 hq (hloc q hq')
  obtain ⟨line, hline, htok⟩ := r.line
  have hcn : NoWrap (cellOf D c) scratchCellBytes := hline.2.2.2.2.2.2.2.2.2
  refine (toRun (borrow_run hk hG.fits a.pc a.rsp a.rbx a.df a.body h.inv a.cell (by omega) hs0
    (fun q hq => (hff q (.inr (.inl hq))).2.1) hap hline (fun q hq => .inr (.inr (hW q hq))) hW)).bindR ?_
  rintro s ⟨hkept, hsame, len, hs⟩
  have hmem : ∀ q, y.R q ∨ y.W c q → s.data.dmem.get? q = D.mem.get? q := fun q hq => by
    obtain ⟨u1, -, -, -, u5⟩ := h.use hq
    exact (hsame q fun h' => h'.elim (fun h' => u1 (hloc q (hfr q h'))) (u5 _ hco.2.2)).trans (r.mem q hq)
  rcases hs with R | R
  · -- no call
    refine .done _ (.inr (.inl ?_))
    have hc : SegCall D True y.W c m0 γ st.data.dmem D.rt.budget s.data := by
      refine SegCall.of hO hF hco r.stk hs0 hg hpl hkept (hsame.mono hW) R.df (j := 504) ?_ (by omega)
      rw [R.rsp]
      unfold fr
      bv_omega
    exact hc.here trivial hA hn (hB _ _ ⟨⟨r.pre, r.stk, hmem, R.frame⟩, line, len, .inl ⟨htok, R⟩⟩)
  · -- `do_reserve_and_handle`
    have hj : ∀ q, scratchRet m0 D.S q → (s.data.dmem.get? q).isSome ∧ GotApart q 1 := fun q hq =>
      ⟨hkept q (hff q (.inr (.inl hq))).2.1, (hff q (.inr (.inl hq))).2.2.2⟩
    have hgs : GhostOk D.rt D.T γ s.data.dmem :=
      LocalJob.ghostOk_congr hg (fun q hq => hsame q fun h' => (hff q (hW q h')).2.2.1 hq) hkept
        fun l hl i hi => hsame _ fun h' => (hff _ (hW _ h')).2.2.2 l hl i hi (BarFix.self _)
    have hR := room_of (k := k) (line := line) (sv := reg s.data) hgs.1.2.2 hs0 (by omega) hj
      (fun i hi => hkept _ (hline.2.2.2.2.2.2.2.2.1 i hi)) hcn hap
    refine Eventually.monoR (reserve_run hka hkf (by omega) hG.fits hs0 r.pre.2.2.2.2.1 R hR) fun s1 hrun => ?_
    obtain ⟨nc, hN, h4, hs1⟩ := hrun
    refine .inr (.inr ?_)
    have go : ∀ (i : Nat) (v : BitVec 64),
        ReservePcsSeg.AtMemalign (resOf k m0 (cellOf D c) line (reg s.data)) ka kf i nc v s.data.dmem s1 →
        ((line.2 = 0 ∧ i = 98 ∧ v = reg s.data .r12) ∨ (line.2 ≠ 0 ∧ i = 66 ∧ v = 64#64 ∧
          ReservePcsSeg.W8 s1.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2))) →
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ) D.stop s1
          (SegPost D True A y.W Q n B c m0 2 γ st fun _ => False) := by
      intro i v hM hv
      -- the growth wrote its own frames only
      have hspan : ∀ q, ReservePcsSeg.Span (gbase m0) 0 128 q → scratchRet m0 D.S q := by
        rintro q ⟨o, -, h2, rfl⟩
        exact gbase_stk hs0 (by omega) (by omega)
      have hsame1 : SameOutside s.data.dmem s1.data.dmem (ReservePcsSeg.Span (gbase m0) 0 128) := hM.same
      have hc : SegCall D True y.W c m0 γ st.data.dmem D.rt.budget s1.data := by
        refine SegCall.of hO hF hco r.stk hs0 hg hpl (fun q hq => hM.kept q (hkept q hq)) (fun q hq => ?_) hM.mid.df
          (j := 640) (hM.rsp.trans (gbase_sub m0)) (by omega)
        exact (hsame1 q fun h' => hq (.inr (.inl (hspan q h')))).trans (hsame q fun h' => hq (hW q h'))
      refine asked_call h hG hA hn hB hco htok hpl hN h4 hM hv ⟨r.pre, r.stk, fun q hq => ?_, R.frame.move
        fun o _ ho => ?_⟩ (scratchF_congr R.scr (fun q hq => hsame1 q fun h' => hap q hq (hspan q h')) fun i hi =>
        hM.kept _ (R.scr.2.2.2.2.2.2.2.1 i hi)) hc
      · exact (hsame1 q fun h' => (h.use hq).1 (hloc q (hspan q h'))).trans (hmem q hq)
      · refine hsame1 _ ?_
        rw [← gbase_fr]
        exact ReservePcsSeg.not_span (.inr (by omega)) (by omega) (by decide)
    rcases hs1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact go 98 _ h2 (.inl ⟨h1, rfl, rfl⟩)
    · exact go 66 _ h2 (.inr ⟨h1, rfl, rfl, h3⟩)

end

end

#guard_axioms seg2

end ProverX64V3Clmul.Ntt.GatheredRun
