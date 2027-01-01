module

public import ProverX64V3Clmul.Ntt.Deep.IpSeg2
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool, segment 3: from `posix_memalign`'s return to `free`

- The lines are ready: boundary 4, with no call.
- No block: the code goes to `handle_error`, a stop entry.
- A block, and the old capacity is 0: `do_reserve_and_handle` returns, and the lines are ready.
- A block, and there are old lines: the code copies them and calls `free`. Its return is boundary 4 (`Freed`).

`ready_run`: from boundary 4 the lines are ready, after the rest of `do_reserve_and_handle`.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (Bare lineTok_pos lineTok_zero live_apart)

set_option Elab.async false

public section

/-- The stack of a function entered at the RSP of the allocator's functions. -/
theorem gbase_low {m0 : MachineData} {N S i : Nat} (h0 : StackOk m0 N) (hS : S + 288 ≤ N) (hi : i < S + 296) :
    scratchRet m0 N (gbase m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := by
  have hb : (gbase m0).toNat = (rspOf m0).toNat - 288 := by rw [gbase_sub]; exact dn_toNat h0 (by omega)
  obtain ⟨h1, h2, -⟩ := h0
  have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := gbase m0) (n := S) (by omega)
  have e2 : (gbase m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 288 - S + i := by
    rw [BitVec.toNat_add, e1, hb, BitVec.toNat_ofNat]
    omega
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0, e2]
  omega

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {γ : Ghost} {d : DataMem} {st s : MachineState} {i : Nat} {line : BitVec 64 × Nat}
  {len : Nat} {sv : Reg64 → BitVec 64} {nc q : BitVec 64}

/-- **`do_reserve_and_handle` returned** with the new lines at `q`: the lines are ready. -/
theorem done_ready (C : Cx D x k ka kf kr N0 P Bad c m0 γ d) (hG : Grows x m0 (cellOf D c) len d)
    (hb : Bare d (cellOf D c) len) (hN : Nums x i line len sv nc) (hm : Mapped d q (64 * nc.toNat))
    (hnw : NoWrap q (64 * nc.toNat)) (hal : q.toNat % 64 = 0)
    (R : ReservePcsSeg.Done (resOf k m0 (cellOf D c) line sv) nc q d s) :
    Kept d s.data.dmem ∧ SameOutside d s.data.dmem (Wr0 D c m0 γ) ∧
      Ready k x m0 i (cellOf D c) (q, nc.toNat) len s := by
  have h0 := C.pre.stack
  have hroom := C.room
  have hap : ∀ q, InRange (cellOf D c) scratchCellBytes q → ¬ scratchRet m0 D.S q := fun _ => C.cell_stk
  have hsame : SameOutside d s.data.dmem fun a =>
      ReservePcsSeg.Span (gbase m0) 88 112 a ∨ ReservePcsSeg.Span (cellOf D c + 8#64) 0 16 a := R.same
  have s1 : ∀ q, ReservePcsSeg.Span (gbase m0) 88 112 q → scratchRet m0 D.S q := by
    rintro q ⟨o, -, h2, rfl⟩
    exact gbase_stk h0 hroom (by omega)
  have s2 : ∀ q, ReservePcsSeg.Span (cellOf D c + 8#64) 0 16 q → InRange (cellOf D c) scratchCellBytes q := by
    rintro q ⟨o, -, h2, rfl⟩
    exact LocalJob.inRange_add (k := 8) (by unfold scratchCellBytes; omega) (by decide)
  have hG' : Grows x m0 (cellOf D c) len s.data.dmem := hG.move fun o _ ho => hsame _ fun h' => by
    rw [← gbase_fr] at h'
    exact h'.elim (ReservePcsSeg.not_span (.inr (by omega)) (by omega) (by decide)) fun h' =>
      hap _ (s2 _ h') (gbase_stk h0 hroom (by omega))
  have hle := hN.le
  have hfew := hN.few
  have hen := hN.enough
  have hsv : ∀ g, calleeSaved g = true → reg s.data g = sv g := R.sv
  have hrsp : rspOf s.data = fr m0 8 := R.rsp.trans (gbase_fr m0 8)
  have hscr : ScratchF s.data.dmem (cellOf D c) (q, nc.toNat) (2 ^ 64 - 1) len := by
    refine hb.fill R.kept (fun o ho h' => hsame _ fun h2 => ?_) R.cap.wordAt ?_ (by simp only; omega) hal hnw
      fun i hi => R.kept _ (hm i hi)
    · rcases h2 with h2 | h2
      · exact hap _ (LocalJob.inRange_add0 ho (by decide)) (s1 _ h2)
      · obtain ⟨o', -, h3, e⟩ := h2
        rw [ProverAsm.Runtime.add_ofNat_add] at e
        have := ReservePcsSeg.off_inj (by unfold scratchCellBytes at ho; omega) (by omega) e
        omega
    · have e := R.ptr.wordAt
      have e8 : (resOf k m0 (cellOf D c) line sv).cell + 8#64 = cellOf D c + 16#64 := by
        show cellOf D c + 8#64 + 8#64 = _
        rw [BitVec.add_assoc]
        rfl
      rwa [e8] at e
  have hT := hN.task
  refine ⟨R.kept, hsame.mono fun q hq => hq.elim (fun h' => jWr_stk (s1 q h')) fun h' => jWr_cell (s2 q h'), hrsp, R.df,
    hG'.frame, hscr, ⟨(hsv .r13 rfl).trans hT.r13, (hsv .rbp rfl).trans hT.rbp, (hsv .r14 rfl).trans hT.r14,
      (hsv .r15 rfl).trans hT.r15⟩, .inr ⟨.inl ⟨?_, hG'.add⟩, hN.short, hen, (hsv .rbx rfl).trans hN.rbx,
      (hsv .r12 rfl).trans hN.r12⟩⟩
  rw [R.pc]
  exact Int64.ofBitVec_toBitVec _

/-- **From boundary 4 the lines are ready**, after the rest of `do_reserve_and_handle`. -/
theorem ready_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem)
    (r : At4 k ka kf D x c m0 i (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) ∧
        ∃ line len, γ.tok c.worker = lineTok line ∧ Ready k x m0 i (cellOf D c) line len s) st := by
  rcases r with ⟨line, len, ht, R⟩ | ⟨line, len, sv, nc, q, ht, F, hG⟩
  · exact .done _ ⟨fun _ h' => h', fun _ _ => rfl, line, len, ht, R⟩
  · have hb : (q, 64 * nc.toNat) ∈ γ.tok c.worker := by
      rw [ht]
      exact List.mem_singleton_self _
    obtain ⟨b1, b2, -, -, b5, -⟩ := C.ghost.1.2.1.2.2 _ (C.ghost.2.1 _ C.co.2.2 _ hb)
    have hrun := ReservePcsSeg.finish_old (C := X64.Conf.claim D.rt (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) C.at_.reserve
      C.at_.grow F.pc F.rsp F.mid (C.rroom (line := line) (sv := sv)) C.racc
    refine Eventually.monoR hrun fun s R => ?_
    obtain ⟨p1, p2, p3⟩ := done_ready C hG F.bare F.nums b1 b2 F.align R
    exact ⟨p1, p2, (q, nc.toNat), len, ht.trans (lineTok_pos (by
      have : 0 < 64 * nc.toNat := b5
      omega)).symm, p3⟩

/-- **The copy of the old lines and the call of `free`**, for an old capacity that is not 0. -/
theorem copy_run (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hlo : c.start ≤ i) (hi : i < c.stop)
    (hG : Grows x m0 (cellOf D c) len st.data.dmem) (hrsp : rspOf st.data = gbase m0 + 8#64)
    (hF : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len) (hN : Nums x i line len sv nc) (hne : line.2 ≠ 0)
    (hpc : st.pc = Host.addrOf (kf + 66))
    (hM : ReservePcsSeg.Mid (resOf k m0 (cellOf D c) line sv) ka nc 64#64 64#64 st.data)
    (hcap : ReservePcsSeg.W8 st.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2))
    (ht : γ.tok c.worker = (q, 64 * nc.toNat) :: lineTok line) (hax : (reg st.data .rax).setWidth 32 = 0#32)
    (htmp : ReservePcsSeg.W8 st.data.dmem (gbase m0 + 16#64) q) (hal : q.toNat % 64 = 0) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => FreeIn (D.rt.at γ.rt) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) s
        (Post0 D (IpBd k ka kf D x i) c m0 3 γ st)) st := by
  have hroom := C.at_.roomRt
  have hhand := fun a => C.glob.hands (q := a) C.co
  have h0 := C.pre.stack
  have hbase : (gbase m0).toNat = (rspOf m0).toNat - 288 := by rw [gbase_sub]; exact dn_toNat h0 C.room
  have h01 := h0.1
  have hfew := hN.few
  have hen := hN.enough
  have hsm := hN.small
  -- the two blocks in the worker's hands
  have ht2 : γ.tok c.worker = [(q, 64 * nc.toNat), (line.1, 64 * line.2)] := by
    rw [ht]
    exact congrArg (List.cons _) (lineTok_pos (q := line.1) (Nat.pos_of_ne_zero hne))
  have hbq : (q, 64 * nc.toNat) ∈ γ.tok c.worker := by rw [ht2]; exact List.mem_cons_self
  have hbl : (line.1, 64 * line.2) ∈ γ.tok c.worker := by
    rw [ht2]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have lq := C.ghost.2.1 _ C.co.2.2 _ hbq
  have ll := C.ghost.2.1 _ C.co.2.2 _ hbl
  obtain ⟨q1, q2, q3, -⟩ := C.ghost.1.2.1.2.2 _ lq
  obtain ⟨l1, l2, -⟩ := C.ghost.1.2.1.2.2 _ ll
  have q2 : q.toNat + 64 * nc.toNat ≤ 2 ^ 64 := q2
  have l2 : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := l2
  have hdiff : (q, 64 * nc.toNat) ≠ (line.1, 64 * line.2) := fun e => by
    have e2 := congrArg Prod.snd e
    simp only at e2
    omega
  have hapart : Apart q (64 * nc.toNat) line.1 (64 * line.2) := live_apart C.ghost.1.2.1.2.1 lq ll hdiff
  -- the blocks' bytes: the footprint, off the claims' stacks and cells
  have wq : ∀ a, InRange q (64 * line.2) a → InWords (γ.tok c.worker) a := fun a ha =>
    ⟨_, hbq, show (a - q).toNat < 64 * nc.toNat by
      have : (a - q).toNat < 64 * line.2 := ha
      omega⟩
  have wl : ∀ a, InRange line.1 (64 * line.2) a → InWords (γ.tok c.worker) a := fun a ha => ⟨_, hbl, ha⟩
  have hjw : ∀ a, InWords (γ.tok c.worker) a → Wr0 D c m0 γ a := fun a ha => jWr_tok ha
  have woff : ∀ a, InWords (γ.tok c.worker) a → ¬ scratchRet m0 D.S a := fun a ha => C.tok_stk ha
  have old : (resOf k m0 (cellOf D c) line sv).old = 64 * line.2 := by
    show 64 * (BitVec.ofNat 64 line.2).toNat = _
    rw [toNat_ofNat_lt (by omega)]
  -- the callee's stack
  have hlow : ∀ (m : Nat) (a : BitVec 64), m ≤ D.rt.budget + 296 →
      InRange (gbase m0 - BitVec.ofNat 64 D.rt.budget) m a → scratchRet m0 D.S a := fun m a hm ha => by
    rw [← BarFix.at_off (gbase m0 - BitVec.ofNat 64 D.rt.budget) a]
    exact gbase_low h0 hroom (Nat.lt_of_lt_of_le ha hm)
  have hcopy : ReservePcsSeg.Copy (X64.Conf.claim D.rt (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (resOf k m0 (cellOf D c) line sv) D.rt.budget q st.data.dmem := by
    refine ⟨?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩ <;>
      try rw [old]
    · show D.rt.budget ≤ (gbase m0).toNat
      omega
    · exact C.stk_map (hlow _ _ (by omega) (ProverAsm.Runtime.inRange_ofLt hi))
    · omega
    · exact fun i hi => q1 i (show i < 64 * nc.toNat by omega)
    · show q.toNat + 64 * line.2 ≤ 2 ^ 64
      omega
    · exact l1
    · exact l2
    · show Apart q (64 * line.2) line.1 (64 * line.2)
      unfold Apart at hapart ⊢
      omega
    · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by omega) fun i hi hin => ?_
      exact woff _ (wq _ hin) (gbase_low h0 hroom (by omega))
    · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by decide) fun i hi hin => ?_
      exact woff _ (wl _ hin) (gbase_stk h0 C.room (by omega))
    · rw [old] at ha
      exact (C.facts (ha.elim (fun ha => hjw a (wq a ha)) fun ha => jWr_stk (hlow _ _ (by omega) ha))).2.2.2
    · rw [old] at ha
      exact rd_wr (ha.elim (fun ha => hjw a (wl a ha)) fun ha => jWr_stk (hlow _ _ (by omega) ha))
    · rw [old] at ha
      exact ha.elim (fun ha => hjw a (wq a ha)) fun ha => jWr_stk (hlow _ _ (by omega) ha)
  have hrun := ReservePcsSeg.regrow C.at_.grow (X64.memcpyR_claim (Nat.le_refl _)) hpc hrsp hM hcap htmp hax q3 hcopy
    (C.rroom (line := line) (sv := sv)) C.racc
  refine Eventually.monoR hrun fun s F => ?_
  have hsame : SameOutside st.data.dmem s.data.dmem fun a =>
      InRange (gbase m0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8) a ∨ InRange q (64 * line.2) a := by
    have e := F.same
    rw [old] at e
    exact e
  have hr : rspOf s.data = gbase m0 := F.rsp
  have hc : SegCall D True (fun _ _ => False) c m0 γ st.data.dmem D.rt.budget s.data :=
    SegCall.of C.at_.entryOk C.foot C.co C.pre.stk h0 C.ghost C.solid F.kept (hsame.mono fun a ha =>
      ha.elim (fun ha => jWr_stk (hlow _ _ (by omega) ha)) fun ha => hjw a (wq a ha)) F.mid.df (j := 288)
      (hr.trans (gbase_sub m0)) hroom
  have hdi : reg s.data .rdi = line.1 := F.rdi
  have hG1 : Grows x m0 (cellOf D c) len s.data.dmem := hG.move fun o _ ho => hsame _ fun h' => by
    rcases h' with h' | h'
    · rw [← gbase_fr] at h'
      refine gbase_off_ret h0 hroom hr (o := 128 + o) (by omega) (by omega) ?_
      unfold scratchRet
      rw [hr]
      exact h'
    · exact woff _ (wq _ h') (C.fr_stk ho)
  have hcellk : ∀ a, InRange (cellOf D c) scratchCellBytes a → s.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hsame a fun h' => h'.elim (fun h' => C.cell_stk ha (hlow _ _ (by omega) h')) fun h' => C.tok_cell (wq a h') ha
  refine hc.free C.at_.entryOk C.foot C.co C.pre.stk trivial (fun h => h) (Nat.succ_ne_zero 3) (Nat.le_refl _)
    (.of_sub C.pre.align (F.rsp.trans (gbase_sub m0)) (by decide) F.mid.df) F.pc
    (N := 64 * line.2) (by rw [hdi]; exact hbl) fun σ' st' hp _ hpc' hsp' hdf' => ?_
  rw [hdi] at hp ⊢
  obtain ⟨hfr, hcell⟩ := alloc_keep C hc hp hr fun a ha => .inr (hhand a (wl a ha))
  have hfilter : ((γ.tok c.worker).filter fun b => decide (b ≠ (line.1, 64 * line.2))) = [(q, 64 * nc.toNat)] := by
    rw [ht2, List.filter_cons_of_pos (p := fun b => decide (b ≠ (line.1, 64 * line.2))) (decide_eq_true hdiff),
      List.filter_cons_of_neg (p := fun b => decide (b ≠ (line.1, 64 * line.2))) (by simp), List.filter_nil]
  refine ⟨C.pre, hlo, hdf', hi, .inr ⟨line, len, sv, nc, q, hfilter, ⟨hpc'.trans F.ret, by rw [hsp', hr],
    ((Bare.of_scratchF hF).congr hcellk).congr hcell, hN, ?_, hal⟩, hG1.move fun o _ ho => ?_⟩⟩
  · exact F.mid.move hp.1.1 hdf' fun o h1 h2 => hfr o (by omega) (by omega) (by omega)
  · rw [← gbase_fr]
    exact hfr _ (by omega) (by omega) (by omega)

/-- **Segment 3.** It stops only if the allocation failed. -/
theorem seg3 (C : Cx D x k ka kf kr N0 P Bad c m0 γ st.data.dmem) (hlo : c.start ≤ i) (hi : i < c.stop)
    (h : At3 k ka kf D x c m0 i (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ))
      (fun s => (D.stop s ∧ Refused m0 st) ∨ Post0 D (IpBd k ka kf D x i) c m0 3 γ st (fun _ => False) s ∨
        FreeIn (D.rt.at γ.rt) (Rd0 D x c m0 γ) (Wr0 D c m0 γ) s (Post0 D (IpBd k ka kf D x i) c m0 3 γ st)) st := by
  -- a state with the lines ready ends the segment
  have fin : ∀ (s : MachineState) (line : BitVec 64 × Nat) (len : Nat), Kept st.data.dmem s.data.dmem →
      SameOutside st.data.dmem s.data.dmem (Wr0 D c m0 γ) → γ.tok c.worker = lineTok line →
      Ready k x m0 i (cellOf D c) line len s → Post0 D (IpBd k ka kf D x i) c m0 3 γ st (fun _ => False) s :=
    fun s line len hk hs ht R => C.here rfl hk hs ⟨C.pre, hlo, R.df, hi, .inl ⟨line, len, ht, R⟩⟩
  obtain ⟨line, len, ⟨ht, R⟩ | ⟨sv, nc, Z, hG, h'⟩⟩ := h
  · exact .done _ (.inr (.inl (fin st line len (fun _ h' => h') (fun _ _ => rfl) ht R)))
  · have hbare := Bare.of_scratchF Z.scr
    have hR := C.rroom (line := line) (sv := sv)
    have hAc := C.racc (line := line) (sv := sv)
    have stop : ∀ s : MachineState, X64.Reserve.AtHandleError s → D.stop s := fun s hs =>
      C.at_.stop s (X64.Reserve.AtHandleError.atStop hs)
    rcases h' with ⟨-, hax⟩ | ⟨q, ht, hax, htmp, hal⟩
    · -- no block
      rcases Z.place with ⟨-, hpc, hM⟩ | ⟨-, hpc, hM, hcap⟩
      · exact Eventually.monoR (ReservePcsSeg.fail_new C.at_.reserve C.at_.grow hpc Z.rsp hM hax hR hAc) fun s hs =>
          .inl ⟨stop s hs, Z.rsp, hax⟩
      · exact Eventually.monoR (ReservePcsSeg.fail_old C.at_.reserve C.at_.grow hpc Z.rsp hM hcap hax hR hAc)
          fun s hs => .inl ⟨stop s hs, Z.rsp, hax⟩
    · rcases Z.place with ⟨hz, hpc, hM⟩ | ⟨hz, hpc, hM, hcap⟩
      · -- a block, no old lines
        have ht1 : γ.tok c.worker = [(q, 64 * nc.toNat)] := by rw [ht, lineTok_zero hz]
        have hb : (q, 64 * nc.toNat) ∈ γ.tok c.worker := by
          rw [ht1]
          exact List.mem_singleton_self _
        obtain ⟨b1, b2, b3, -, b5, -⟩ := C.ghost.1.2.1.2.2 _ (C.ghost.2.1 _ C.co.2.2 _ hb)
        refine Eventually.monoR (ReservePcsSeg.finish_new C.at_.reserve C.at_.grow hpc Z.rsp hM htmp hax b3 hR hAc)
          fun s R => .inr (.inl ?_)
        obtain ⟨p1, p2, p3⟩ := done_ready C hG hbare Z.nums b1 b2 hal R
        exact fin s (q, nc.toNat) len p1 p2 (ht1.trans (lineTok_pos (by
          have : 0 < 64 * nc.toNat := b5
          omega)).symm) p3
      · exact Eventually.monoR (copy_run C hlo hi hG Z.rsp Z.scr Z.nums hz hpc hM hcap ht hax htmp hal) fun s hs =>
          .inr (.inr hs)

end

end

#guard_axioms ready_run
#guard_axioms seg3

end ProverX64V3Clmul.Ntt.Deep
