module

public import ProverX64V3Clmul.Ntt.BuiltRows.Grow
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `built_rows`' two closures: the borrow's segment

`borrow_seg`: from the borrow, or from `register`'s return, to the lines ready or to the call of `posix_memalign` in
`do_reserve_and_handle`. If the lines do not fit in memory, the code goes to `handle_error`, a stop entry.
-/

namespace ProverX64V3Clmul.Ntt.BuiltRows

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep

set_option Elab.async false

public section

section
variable [Host] {D : Disp} {x : BrArgs} {k ka kf kr N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {i e : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}

/-- **From the call of `do_reserve_and_handle` to `posix_memalign`**: the lines fit (`small`). -/
theorem reserve_run (C : Cx D x k ka kf kr N0 c m0 γ s.data.dmem)
    (A : AtReserve k x m0 i (cellOf D c) line len s) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s1 => ∃ nc, Nums x i line len (reg s.data) nc ∧ 4 ≤ nc.toNat ∧
        ((line.2 = 0 ∧ ReservePcsSeg.AtMemalign (resOf k x m0 (cellOf D c) line (reg s.data)) ka kf 98 nc
            (reg s.data .r12) s.data.dmem s1) ∨
          (line.2 ≠ 0 ∧ ReservePcsSeg.AtMemalign (resOf k x m0 (cellOf D c) line (reg s.data)) ka kf 66 nc 64#64
              s.data.dmem s1 ∧
            ReservePcsSeg.W8 s1.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2)))) s := by
  have hshort := A.short
  have hfew := A.few
  have hle : len ≤ line.2 := A.scr.2.2.2.1.2
  have hfit := Shape.words_le C.at_.shape
  have hneed : x.need = (x.words + 7) / 8 := rfl
  have e1 : (BitVec.ofNat 64 len).toNat = len := toNat_ofNat_lt (by omega)
  have e2 : (BitVec.ofNat 64 (x.need - len)).toNat = x.need - len := toNat_ofNat_lt (by omega)
  have e3 : (BitVec.ofNat 64 line.2).toNat = line.2 := toNat_ofNat_lt (by omega)
  have hR := C.rroom (line := line) (sv := reg s.data)
  have hptr := ReservePcsSeg.W8.of_wordAt A.scr.2.2.1
  rw [ProverX64V3Clmul.Trace.ofNat_toNat'] at hptr
  have hbase : gbase m0 + 128#64 = fr m0 0 := gbase_fr m0 0
  have hret : ReservePcsSeg.W8 s.data.dmem (gbase m0 + 128#64) (Host.addrOf (k + x.v.n 268 247)).toBitVec := by
    have hm : Mapped s.data.dmem (rspOf s.data) 8 := fun j hj => by
      rw [A.rsp, ← hbase, ProverAsm.Runtime.add_ofNat_add]
      exact hR.map _ (by omega)
    have e := ReservePcsSeg.W8.of_ret hm
    rwa [A.rsp, A.ret, ← hbase] at e
  have hS : ReservePcsSeg.Start (resOf k x m0 (cellOf D c) line (reg s.data)) (BitVec.ofNat 64 len)
      (BitVec.ofNat 64 (x.need - len)) s.data :=
    ⟨A.rsp.trans hbase.symm, A.rdi, A.rsi, A.rdx, A.rcx, A.r8, fun _ _ => rfl, A.df,
      ReservePcsSeg.W8.of_wordAt A.scr.2.1, by
        show ReservePcsSeg.W8 s.data.dmem (cellOf D c + 8#64 + 8#64) line.1
        rw [BitVec.add_assoc]
        exact hptr, hret⟩
  have hrun := ReservePcsSeg.to_memalign (C := X64.Conf.claim D.rt (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) C.at_.reserve
    C.at_.grow (A.pc.trans (C.at_.reserve.label reserve_at)) hS (by rw [e1, e2]; omega) (by
      show (BitVec.ofNat 64 line.2).toNat < 2 ^ 63
      rw [e3]
      omega) hR C.racc
  refine Eventually.monoR hrun fun s1 h => ?_
  rcases h with ⟨-, h⟩ | ⟨nc, h1, _, h3, h4, -, h5⟩
  · -- the lines of a task fit
    exfalso
    have hsmall := C.at_.small
    have h : 2 ^ 57 ≤ X64.Reserve.newCap (BitVec.ofNat 64 len).toNat (BitVec.ofNat 64 (x.need - len)).toNat
      (BitVec.ofNat 64 line.2).toNat 64 := h
    rw [e1, e2, e3] at h
    unfold X64.Reserve.newCap at h
    simp only [show ¬ (64 : Nat) = 1 by decide, ite_false] at h
    omega
  refine ⟨nc, ⟨hshort, hfew, hle, ?_, h4, A.rbx, A.rbp, A.r13, A.task⟩, h3, ?_⟩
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

/-- **What a call of the allocator leaves of the claim's frame and cell**, for a call that takes the out word of the
growth's frame, or memory that the runtime could hand out. -/
theorem alloc_keep (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) {m m' : MachineData} {σ' : RtState}
    {G Rel : BitVec 64 → Prop} (hc : SegCall D True (fun _ _ => False) c m0 γ st.data.dmem D.rt.budget m)
    (hp : RtPostRel D.rt D.rt.budget γ.rt σ' G Rel m m') (hr : rspOf m = gbase m0)
    (hG : ∀ q, G q → InRange (gbase m0 + 16#64) 8 q ∨ RtMem D.σ D.T D.lines D.mem q) :
    (∀ o, 8 ≤ o → (o < 16 ∨ 24 ≤ o) → o < 296 →
      m'.dmem.get? (gbase m0 + BitVec.ofNat 64 o) = m.dmem.get? (gbase m0 + BitVec.ofNat 64 o)) ∧
      ∀ q, InRange (cellOf D c) scratchCellBytes q → m'.dmem.get? q = m.dmem.get? q := by
  have h0 := C.pre.stack
  have hroom := C.at_.roomRt
  have hN := C.room
  have hO := C.at_.entryOk
  have out : ∀ q, InRange (gbase m0 + 16#64) 8 q → scratchRet m0 D.S q := fun q hq => by
    rw [← BarFix.at_off (gbase m0 + 16#64) q, ProverAsm.Runtime.add_ofNat_add]
    exact gbase_stk h0 hN (by
      have : (q - (gbase m0 + BitVec.ofNat 64 16)).toNat < 8 := hq
      omega)
  refine ⟨fun o h8 hx ho => ?_, fun q hq => ?_⟩
  · have hs := gbase_stk h0 hN ho
    refine keep_call hc hp (jWr_stk hs) (gbase_above h0 hroom hr ho) fun hg => ?_
    rcases hG _ hg with h' | h'
    · unfold InRange at h'
      bv_omega
    · exact hO.loc_src (C.loc hs) (src_iff.2 h')
  · refine keep_call hc hp (jWr_cell hq) (fun hs => C.cell_stk hq (hc.sub q (BarFix.toRet hs))) fun hg => ?_
    rcases hG q hg with h' | h'
    · exact C.cell_stk hq (out q h')
    · exact hO.cell_src C.co.2.2 hq (src_iff.2 h')

/-- **The end of the segment at `posix_memalign`**: `RtCallIn`, with the next boundary at each return. -/
theorem asked_call (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hi : i < c.stop)
    (htok : γ.tok c.worker = lineTok line) {sv : Reg64 → BitVec 64} {nc v : BitVec 64} {j : Nat} {d : DataMem}
    (hN : Nums x i line len sv nc) (h4 : 4 ≤ nc.toNat)
    (hM : ReservePcsSeg.AtMemalign (resOf k x m0 (cellOf D c) line sv) ka kf j nc v d s)
    (hv : (line.2 = 0 ∧ j = 98 ∧ v = sv .r12) ∨ (line.2 ≠ 0 ∧ j = 66 ∧ v = 64#64 ∧
      ReservePcsSeg.W8 s.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2)))
    (hS : Frame (bodyW x m0 i (cellOf D c)) m0 s.data.dmem)
    (hF : ScratchF s.data.dmem (cellOf D c) line (2 ^ 64 - 1) len)
    (hc : SegCall D True (fun _ _ => False) c m0 γ st.data.dmem D.rt.budget s.data) :
    RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) D.stop s
      (Post0 D (Loc D x i (At3 k ka kf D x)) c m0 e γ st fun _ => False) := by
  have hroom := C.at_.roomRt
  have h0 := C.pre.stack
  have hr : rspOf s.data = gbase m0 := hM.rsp
  have hdi : reg s.data .rdi = gbase m0 + 16#64 := hM.rdi
  have hsmall := hN.small
  have hb : (gbase m0).toNat = (rspOf m0).toNat - 288 := by rw [gbase_sub]; exact dn_toNat h0 C.room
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
    intro σ' G st' hp a ha
    have hw : Wr0 D c m0 γ (line.1 + BitVec.ofNat 64 a) :=
      jWr_tok (ProverX64V3Clmul.Ntt.GatheredRun.lines_words htok (ProverAsm.Runtime.inRange_ofLt ha))
    have hf := hc.foot _ hw
    exact hp.1.2 _ (fun h' => h'.elim hf.2.2.1 False.elim) (hc.kept _ hf.2.1)
  -- the facts that both returns share
  have asked : ∀ (σ' : RtState) (G : BitVec 64 → Prop) (st' : MachineState),
      RtPost D.rt D.rt.budget γ.rt σ' G s.data st'.data → (∀ q, G q → InRange (gbase m0 + 16#64) 8 q) →
      st'.pc = retOf s.data → rspOf st'.data = rspOf s.data + 8#64 → st'.data.df = false →
      Asked k ka kf x m0 i (cellOf D c) line len sv nc st' ∧ Frame (bodyW x m0 i (cellOf D c)) m0 st'.data.dmem := by
    intro σ' G st' hp hG' hpc hsp hdf
    obtain ⟨hfr, hcell⟩ := alloc_keep C hc hp hr fun q hq => .inl (hG' q hq)
    have hmid : ReservePcsSeg.Mid (resOf k x m0 (cellOf D c) line sv) ka nc 64#64 v st'.data :=
      hM.mid.move hp.1.1 hdf fun o h1 h2 => hfr o (by omega) (by omega) (by omega)
    refine ⟨⟨by rw [hsp, hr], scratchF_congr hF hcell (hlines σ' G st' hp), hN, ?_⟩, Frame.body hS fun o _ ho => ?_⟩
    · rw [hM.ret] at hpc
      rcases hv with ⟨v1, rfl, rfl⟩ | ⟨v1, rfl, rfl, v4⟩
      · exact .inl ⟨v1, hpc, hmid⟩
      · refine .inr ⟨v1, hpc, hmid, v4.move fun a ha => ?_⟩
        rw [ProverAsm.Runtime.add_ofNat_add]
        exact hfr _ (by omega) (by omega) (by omega)
    · rw [← gbase_fr]
      exact hfr _ (by omega) (by omega) (by omega)
  have hrdx : (reg s.data .rdx).toNat = 64 * nc.toNat := hM.rdx
  refine hc.posix trivial (fun h => h) (Nat.succ_ne_zero e) (Nat.le_refl _)
    (.of_sub C.pre.align (hr.trans (gbase_sub m0)) (by decide) hM.mid.df) hM.pc ⟨6, by decide, ?_⟩ (by omega) ?_
    (fun q hq => ?_) (fun q hq => ?_) (fun σ' q st' hp _ hax hw _ hal hpc hsp hdf => ?_)
    fun σ' st' hp hfl hax hpc hsp hdf => ?_
  · rw [hM.rsi]
    rfl
  · rw [hdi]
    show (gbase m0 + BitVec.ofNat 64 16).toNat + 8 ≤ 2 ^ 64
    have := h0.1
    have := h0.2.1
    have := C.room
    rw [toNat_add_ofNat _ 16 (by omega)]
    omega
  · rw [hdi] at hq
    obtain ⟨o, -, h2, rfl⟩ := hout q hq
    exact jWr_stk (gbase_stk h0 C.room (by omega))
  · rw [hdi] at hq
    obtain ⟨o, h1, h2, rfl⟩ := hout q hq
    exact gbase_off_ret h0 hroom hr (by omega) (by omega)
  · rw [hdi] at hp hw
    obtain ⟨a1, a2⟩ := asked σ' _ st' hp (fun _ h' => h') hpc hsp hdf
    have hw8 := ReservePcsSeg.W8.of_wordAt hw
    rw [ProverX64V3Clmul.Trace.ofNat_toNat'] at hw8
    rw [hM.rsi] at hal
    rw [htok, hrdx]
    exact ⟨C.pre, hdf, hi, line, len, .inr ⟨sv, nc, a1, a2, .inr ⟨q, rfl, hax, hw8, hal⟩⟩⟩
  · obtain ⟨a1, a2⟩ := asked σ' _ st' hp (fun _ h' => h'.elim) hpc hsp hdf
    exact ⟨C.pre, hdf, hi, line, len, .inr ⟨sv, nc, a1, a2, .inl ⟨htok, hax, hfl.2⟩⟩⟩

/-- **From the borrow to the lines ready, or to the call of `do_reserve_and_handle`.** -/
theorem borrow_run (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hdf : st.data.df = false)
    (hsp : rspOf st.data = fr m0 8)
    (hpc : st.pc = Host.addrOf (k + x.v.n 257 236) ∨ st.pc = Host.addrOf (k + x.v.n 90 89))
    (h15 : reg st.data .r15 = cellOf D c) (hbx : reg st.data .rbx = BitVec.ofNat 64 i) (hT : Task x i (reg st.data))
    (hF : Frame (capW x m0 i (cellOf D c)) m0 st.data.dmem)
    (hblk : x.v.n (Frame [blkW x i] m0 st.data.dmem) (reg st.data .rbp = BitVec.ofNat 64 (x.part i).blk))
    (hline : ScratchAt st.data.dmem (cellOf D c) line) :
    Eventually (step1Acc (Rd0 D x c m0 γ) (Wr0 D c m0 γ) Host.exe) (fun s => Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧
      ∃ len, Ready k x m0 i (cellOf D c) line len s ∨ AtReserve k x m0 i (cellOf D c) line len s) st := by
  have wr : ∀ q, InRange (fr m0 0) 168 q ∨ InRange (cellOf D c) scratchCellBytes q → Wr0 D c m0 γ q := fun q hq =>
    hq.elim (fun hq => jWr_stk (C.frame_stk hq)) jWr_cell
  rcases hpc with hpc | hpc
  · refine (alive_run C hpc hsp h15 hline).bindR ?_
    rintro s ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩
    have C1 := C.move s6 (s7.mono fun q hq => jWr_cell hq)
    have fk : ∀ o, 8 ≤ o → o < 168 → s.data.dmem.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o _ ho =>
      s7 _ fun h => C.cell_stk h (C.fr_stk ho)
    have hblk1 : x.v.n (Frame [blkW x i] m0 s.data.dmem) (reg s.data .rbp = BitVec.ofNat 64 (x.part i).blk) := by
      have hin : ∀ w ∈ [blkW x i], 8 ≤ w.1 ∧ w.1 + 8 ≤ 160 := fun w hw => bodyW_at (x := x) (m0 := m0) (i := i)
        (cell := cellOf D c) (by rw [List.mem_singleton.mp hw]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      generalize x.v = v at hblk
      cases v
      · exact Frame.keep hblk hin fk
      · exact (s5 .rbp (by simp)).trans hblk
    refine (take_run C1 s1 s2 s3 (s4.trans hdf) ((s5 .rbx (by simp)).trans hbx)
      ⟨(s5 .r12 (by simp)).trans hT.r12, (s5 .r14 (by simp)).trans hT.r14⟩
      (Frame.keep hF (fun w hw => bodyW_at (capW_sub hw)) fk) hblk1
      s8).monoR fun s' ⟨h1, h2, h3⟩ => ⟨fun q hq => h1 q (s6 q hq), fun q hq =>
        (h2 q fun h => hq (wr q h)).trans (s7 q fun h => hq (jWr_cell h)), h3⟩
  · exact (take_run C hpc hsp h15 hdf hbx hT hF hblk hline).monoR fun s' ⟨h1, h2, h3⟩ => ⟨h1, h2.mono wr, h3⟩

/-- **The borrow**: from boundary `2 + 4 t` to `3 + 4 t`. -/
theorem borrow_seg (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hi : i < c.stop)
    (hdf : st.data.df = false) (h : At2 k D x c m0 i (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => D.stop s ∨ Post0 D (Loc D x i (At3 k ka kf D x)) c m0 e γ st (fun _ => False) s ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) D.stop s
          (Post0 D (Loc D x i (At3 k ka kf D x)) c m0 e γ st fun _ => False)) st := by
  obtain ⟨⟨line, hline, htok⟩, hsp, hpc, h15, hbx, hT, hF, hblk⟩ := h
  have h0 := C.pre.stack
  refine (toRun (borrow_run C hdf hsp hpc h15 hbx hT hF hblk hline)).bindR ?_
  rintro s ⟨hkept, hsame, len, R | R⟩
  · -- no call
    exact .done _ (.inr (.inl (C.here rfl hkept hsame ⟨C.pre, R.df, hi, line, len, .inl ⟨htok, R⟩⟩)))
  · -- `do_reserve_and_handle`
    have C1 := C.move hkept hsame
    refine Eventually.monoR (reserve_run C1 R) fun s1 hrun => ?_
    obtain ⟨nc, hN, h4, hs1⟩ := hrun
    refine .inr (.inr ?_)
    have go : ∀ (j : Nat) (v : BitVec 64),
        ReservePcsSeg.AtMemalign (resOf k x m0 (cellOf D c) line (reg s.data)) ka kf j nc v s.data.dmem s1 →
        ((line.2 = 0 ∧ j = 98 ∧ v = reg s.data .r12) ∨ (line.2 ≠ 0 ∧ j = 66 ∧ v = 64#64 ∧
          ReservePcsSeg.W8 s1.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2))) →
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) D.stop s1
          (Post0 D (Loc D x i (At3 k ka kf D x)) c m0 e γ st fun _ => False) := by
      intro j v hM hv
      -- the growth wrote its own frames only
      have hspan : ∀ q, ReservePcsSeg.Span (gbase m0) 0 128 q → scratchRet m0 D.S q := by
        rintro q ⟨o, -, h2, rfl⟩
        exact gbase_stk h0 C.room (by omega)
      have hsame1 : SameOutside s.data.dmem s1.data.dmem (ReservePcsSeg.Span (gbase m0) 0 128) := hM.same
      have hc : SegCall D True (fun _ _ => False) c m0 γ st.data.dmem D.rt.budget s1.data := by
        refine SegCall.of C.at_.entryOk C.foot C.co C.pre.stk h0 C.ghost C.solid (fun q hq => hM.kept q (hkept q hq))
          (fun q hq => ?_) hM.mid.df (j := 288) (hM.rsp.trans (gbase_sub m0)) C.at_.roomRt
        exact (hsame1 q fun h' => hq (jWr_stk (hspan q h'))).trans (hsame q hq)
      refine asked_call C hi htok hN h4 hM hv (Frame.body R.frame fun o _ ho => hsame1 _ ?_)
        (scratchF_congr R.scr (fun q hq => hsame1 q fun h' => C.cell_stk hq (hspan q h')) fun a ha =>
          hM.kept _ (R.scr.2.2.2.2.2.2.2.1 a ha)) hc
      rw [← gbase_fr]
      exact ReservePcsSeg.not_span (.inr (by omega)) (by omega) (by decide)
    rcases hs1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact go 98 _ h2 (.inl ⟨h1, rfl, rfl⟩)
    · exact go 66 _ h2 (.inr ⟨h1, rfl, rfl, h3⟩)

end

end

#guard_axioms borrow_seg

end ProverX64V3Clmul.Ntt.BuiltRows
