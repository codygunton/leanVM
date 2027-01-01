module

public import ProverX64V3Clmul.Ntt.GatheredRun.Seg2
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job, segment 3: from `posix_memalign`'s return to `free`

`seg3` is `LocalJob.walk` at boundary `3` (`Rest3`).

- The lines are ready: boundary `4` (`Rest4`), with no call.
- No block: the code goes to `handle_error`, a stop entry.
- A block, and the old capacity is 0: `do_reserve_and_handle` returns (`finish_new`), and the lines are ready.
- A block, and there are old lines: the code copies them (`regrow`) and calls `free`. Its return is boundary `4`.

`ready_run`: from boundary `4` the lines are ready, after the rest of `do_reserve_and_handle` (`finish_old`).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)

set_option Elab.async false

@[expose] public section

/-- **What the code wrote since the memory `d`** when the lines are ready in the state `st`: the claim's stack and its
worker's cell. -/
structure Since [Kraken.Labels] (D : Disp) (c : Claim) (m0 : MachineData) (d : DataMem) (st : MachineState) : Prop where
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem fun q => scratchRet m0 D.S q ∨ InRange (cellOf D c) scratchCellBytes q

end

public section

/-- Two live blocks are apart. -/
theorem live_apart {a b : BitVec 64 × Nat} : ∀ {l : List (BitVec 64 × Nat)},
    l.Pairwise (fun b b' => Apart b.1 b.2 b'.1 b'.2) → a ∈ l → b ∈ l → a ≠ b → Apart a.1 a.2 b.1 b.2
  | [], _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha | ha
    · rcases List.mem_cons.mp hb with hb | hb
      · exact absurd (ha.trans hb.symm) hne
      · rw [ha]
        exact h.1 _ hb
    · rcases List.mem_cons.mp hb with hb | hb
      · have h' := h.1 _ ha
        rw [hb]
        unfold Apart at h' ⊢
        omega
      · exact live_apart h.2 ha hb hne

/-- The block of `n` lines, `n` not 0. -/
theorem lineTok_pos {q : BitVec 64} {n : Nat} (hn : 0 < n) : lineTok (q, n) = [(q, 64 * n)] := by
  unfold lineTok
  rw [ite_eq_left hn]
  rfl

theorem lineTok_zero {line : BitVec 64 × Nat} (h : line.2 = 0) : lineTok line = [] := by
  unfold lineTok
  exact ite_eq_right (by omega)

section
variable [Host] {k ka kf : Nat} {D : Disp} {κ : SrcKind} {y : GJob κ} {c : Claim} {m0 : MachineData} {γ : Ghost}

/-- **`do_reserve_and_handle` returned** with the new lines at `q`: the lines are ready. -/
theorem done_ready (h : Site D y) (hG : GrowOk D y) (hco : ClaimOf D.T D.job.tasks c) {line : BitVec 64 × Nat}
    {len : Nat} {sv : Reg64 → BitVec 64} {nc q : BitVec 64} {d : DataMem} {s : MachineState} (hS : Still D y c m0 d)
    (hb : Bare d (cellOf D c) len) (hN : Nums y line len sv nc) (hm : Mapped d q (64 * nc.toNat))
    (hnw : NoWrap q (64 * nc.toNat)) (hal : q.toNat % 64 = 0)
    (R : ReservePcsSeg.Done (resOf k m0 (cellOf D c) line sv) nc q d s) :
    Since D c m0 d s ∧ Still D y c m0 s.data.dmem ∧ Ready k y m0 (cellOf D c) (q, nc.toNat) len s := by
  have hO := h.ok
  have hroom := hG.room
  have h0 : StackOk m0 D.S := hS.pre.2.2.2.1
  have hcn : NoWrap (cellOf D c) scratchCellBytes := hb.2.2.2.2
  have hap : ∀ q, InRange (cellOf D c) scratchCellBytes q → ¬ scratchRet m0 D.S q := fun q hq hq' =>
    hO.cell_loc hco.2.2 hq (LocalJob.scratch_local hS.stk hco hq')
  have hsame : SameOutside d s.data.dmem fun a =>
      ReservePcsSeg.Span (gbase m0) 88 112 a ∨ ReservePcsSeg.Span (cellOf D c + 8#64) 0 16 a := R.same
  have s1 : ∀ q, ReservePcsSeg.Span (gbase m0) 88 112 q → scratchRet m0 D.S q := by
    rintro q ⟨o, -, h2, rfl⟩
    exact gbase_stk h0 (by omega) (by omega)
  have s2 : ∀ q, ReservePcsSeg.Span (cellOf D c + 8#64) 0 16 q → InRange (cellOf D c) scratchCellBytes q := by
    rintro q ⟨o, -, h2, rfl⟩
    exact LocalJob.inRange_add (k := 8) (by unfold scratchCellBytes; omega) (by decide)
  have hoff : ∀ q, ¬ scratchRet m0 D.S q → ¬ InRange (cellOf D c) scratchCellBytes q →
      s.data.dmem.get? q = d.get? q := fun q h1 h2 => hsame q fun h' => h'.elim (fun h' => h1 (s1 q h')) fun h' =>
    h2 (s2 q h')
  have hstill : Still D y c m0 s.data.dmem := by
    refine hS.move (fun q hq => ?_) fun o _ ho => ?_
    · obtain ⟨u1, -, -, -, u5⟩ := h.use hq
      exact hoff q (fun h' => u1 (LocalJob.scratch_local hS.stk hco h')) (u5 _ hco.2.2)
    · refine hsame _ fun h' => ?_
      rw [← gbase_fr] at h'
      exact h'.elim (ReservePcsSeg.not_span (.inr (by omega)) (by omega) (by decide)) fun h' =>
        hap _ (s2 _ h') (gbase_stk h0 (by omega) (by omega))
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
  refine ⟨⟨R.kept, fun q hq => hoff q (fun h' => hq (.inl h')) fun h' => hq (.inr h')⟩, hstill, hrsp, R.df,
    hstill.frame, hscr, .inr ⟨.inl ?_, hN.short, hen, (hsv .rbx rfl).trans hN.rbx, (hsv .r13 rfl).trans hN.r13,
      (hsv .r14 rfl).trans hN.r14, (hsv .r15 rfl).trans hN.r15⟩⟩
  rw [R.pc]
  exact Int64.ofBitVec_toBitVec _

/-- **From boundary 4 the lines are ready**, after the rest of `do_reserve_and_handle`. -/
theorem ready_run (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D y) (hG : GrowOk D y)
    {st : MachineState} (hco : ClaimOf D.T D.job.tasks c) (r : Rest4 k ka kf D y c m0 (γ.tok c.worker) st)
    (hg : GhostOk D.rt D.T γ st.data.dmem) (hpl : Solid D γ st.data.dmem)
    (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun s => Since D c m0 st.data.dmem s ∧ Still D y c m0 s.data.dmem ∧
        ∃ line len, γ.tok c.worker = lineTok line ∧ Ready k y m0 (cellOf D c) line len s) st := by
  obtain ⟨S, h'⟩ := r
  rcases h' with ⟨line, len, ht, R⟩ | ⟨line, len, sv, nc, q, ht, F⟩
  · exact .done _ ⟨⟨fun _ h' => h', fun _ _ => rfl⟩, S, line, len, ht, R⟩
  · have hroom := hG.room
    have h0 : StackOk m0 D.S := S.pre.2.2.2.1
    have hF := h.footOk hG hh
    have hff : ∀ q, jWr D True y.W c m0 γ q → ¬ D.Id q ∧ (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧
      GotApart q 1 := fun q hq => foot_facts h.ok hF hco S.stk hg hpl hq
    have hR := room_of (k := k) (line := line) (sv := sv) hg.1.2.2 h0 (by omega)
      (fun q hq => ⟨(hff q (.inr (.inl hq))).2.1, (hff q (.inr (.inl hq))).2.2.2⟩) F.bare.2.2.2.1 F.bare.2.2.2.2
      fun q hq hq' => h.ok.cell_loc hco.2.2 hq (LocalJob.scratch_local S.stk hco hq')
    have hb : (q, 64 * nc.toNat) ∈ γ.tok c.worker := by
      rw [ht]
      exact List.mem_singleton_self _
    obtain ⟨b1, b2, -, -, b5, -⟩ := hg.1.2.1.2.2 _ (hg.2.1 _ hco.2.2 _ hb)
    have hrun := ReservePcsSeg.finish_old
      (C := X64.Conf.claim D.rt (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ)) hka hkf F.pc F.rsp F.mid
      hR (acc_of (γ := γ) h0 (by omega) S.pre.2.2.2.2.1)
    refine Eventually.monoR hrun fun s R => ?_
    obtain ⟨p1, p2, p3⟩ := done_ready h hG hco S F.bare F.nums b1 b2 F.align R
    exact ⟨p1, p2, (q, nc.toNat), len, ht.trans (lineTok_pos (by
      have : 0 < 64 * nc.toNat := b5
      omega)).symm, p3⟩

/-- **The copy of the old lines and the call of `free`**, for an old capacity that is not 0. -/
theorem copy_run (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D y)
    (hG : GrowOk D y) {A : Prop} (hA : ¬ A) {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
    (hn : 4 ≠ n c) {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    (hB : ∀ tk st, Rest4 k ka kf D y c m0 tk st → B c m0 4 tk st) {st : MachineState}
    (hco : ClaimOf D.T D.job.tasks c) (S : Still D y c m0 st.data.dmem) (hg : GhostOk D.rt D.T γ st.data.dmem)
    (hpl : Solid D γ st.data.dmem) (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q)
    {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64} {nc q : BitVec 64}
    (hR : ReservePcsSeg.Room (resOf k m0 (cellOf D c) line sv) st.data.dmem)
    (hrsp : rspOf st.data = gbase m0 + 8#64) (hF : ScratchF st.data.dmem (cellOf D c) line (2 ^ 64 - 1) len)
    (hN : Nums y line len sv nc) (hne : line.2 ≠ 0) (hpc : st.pc = Host.addrOf (kf + 66))
    (hM : ReservePcsSeg.Mid (resOf k m0 (cellOf D c) line sv) ka nc 64#64 64#64 st.data)
    (hcap : ReservePcsSeg.W8 st.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2))
    (ht : γ.tok c.worker = (q, 64 * nc.toNat) :: lineTok line) (hax : (reg st.data .rax).setWidth 32 = 0#32)
    (htmp : ReservePcsSeg.W8 st.data.dmem (gbase m0 + 16#64) q) (hal : q.toNat % 64 = 0) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun s => FreeIn (D.rt.at γ.rt) (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ) s
        (SegPost D True A y.W Q n B c m0 3 γ st)) st := by
  have hO := h.ok
  have hroom := hG.room
  have hFo := h.footOk hG hh
  have h0 : StackOk m0 D.S := S.pre.2.2.2.1
  have hbase := gbase_toNat h0 (by omega)
  have h01 := h0.1
  have hfew := hN.few
  have hen := hN.enough
  have hsm := hN.small
  have hff : ∀ q, jWr D True y.W c m0 γ q → ¬ D.Id q ∧ (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧
    GotApart q 1 := fun q hq => foot_facts hO hFo hco S.stk hg hpl hq
  -- the two blocks in the worker's hands
  have ht2 : γ.tok c.worker = [(q, 64 * nc.toNat), (line.1, 64 * line.2)] := by
    rw [ht]
    exact congrArg (List.cons _) (lineTok_pos (q := line.1) (Nat.pos_of_ne_zero hne))
  have hbq : (q, 64 * nc.toNat) ∈ γ.tok c.worker := by rw [ht2]; exact List.mem_cons_self
  have hbl : (line.1, 64 * line.2) ∈ γ.tok c.worker := by
    rw [ht2]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have lq := hg.2.1 _ hco.2.2 _ hbq
  have ll := hg.2.1 _ hco.2.2 _ hbl
  obtain ⟨q1, q2, q3, -⟩ := hg.1.2.1.2.2 _ lq
  obtain ⟨l1, l2, -⟩ := hg.1.2.1.2.2 _ ll
  have q2 : q.toNat + 64 * nc.toNat ≤ 2 ^ 64 := q2
  have l2 : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := l2
  have hdiff : (q, 64 * nc.toNat) ≠ (line.1, 64 * line.2) := fun e => by
    have e2 := congrArg Prod.snd e
    simp only at e2
    omega
  have hapart : Apart q (64 * nc.toNat) line.1 (64 * line.2) := live_apart hg.1.2.1.2.1 lq ll hdiff
  -- the blocks' bytes: the footprint, off the claims' stacks, cells and rows
  have wq : ∀ a, InRange q (64 * line.2) a → InWords (γ.tok c.worker) a := fun a ha =>
    ⟨_, hbq, show (a - q).toNat < 64 * nc.toNat by
      have : (a - q).toNat < 64 * line.2 := ha
      omega⟩
  have wl : ∀ a, InRange line.1 (64 * line.2) a → InWords (γ.tok c.worker) a := fun a ha => ⟨_, hbl, ha⟩
  have hjw : ∀ a, InWords (γ.tok c.worker) a → jWr D True y.W c m0 γ a := fun a ⟨b, hb, ha⟩ =>
    .inr (.inr (.inr ⟨b, hb, .inl trivial, ha⟩))
  have woff : ∀ a, InWords (γ.tok c.worker) a → ¬ scratchRet m0 D.S a := fun a ha hs =>
    hO.loc_src (LocalJob.scratch_local S.stk hco hs) (src_iff.2 (hh a ha))
  have old : (resOf k m0 (cellOf D c) line sv).old = 64 * line.2 := by
    show 64 * (BitVec.ofNat 64 line.2).toNat = _
    rw [reg_small (by omega)]
  -- the callee's stack
  have hlow : ∀ (m : Nat) (a : BitVec 64), m ≤ D.rt.budget + 648 →
      InRange (gbase m0 - BitVec.ofNat 64 D.rt.budget) m a → scratchRet m0 D.S a := fun m a hm ha => by
    rw [← BarFix.at_off (gbase m0 - BitVec.ofNat 64 D.rt.budget) a]
    exact low_stk h0 hroom (Nat.lt_of_lt_of_le ha hm)
  have hcopy : ReservePcsSeg.Copy (X64.Conf.claim D.rt (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (resOf k m0 (cellOf D c) line sv) D.rt.budget q st.data.dmem := by
    refine ⟨?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩ <;>
      try rw [old]
    · show D.rt.budget ≤ (gbase m0).toNat
      omega
    · exact (hff _ (.inr (.inl (hlow _ _ (by omega) (ProverAsm.Runtime.inRange_ofLt hi))))).2.1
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
      exact woff _ (wq _ hin) (low_stk h0 hroom (by omega))
    · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by decide) fun i hi hin => ?_
      exact woff _ (wl _ hin) (gbase_stk h0 (by omega) (by omega))
    · rw [old] at ha
      exact (hff a (ha.elim (fun ha => hjw a (wq a ha)) fun ha => .inr (.inl (hlow _ _ (by omega) ha)))).2.2.2
    · rw [old] at ha
      exact .inr (.inr (ha.elim (fun ha => hjw a (wl a ha)) fun ha => .inr (.inl (hlow _ _ (by omega) ha))))
    · rw [old] at ha
      exact ha.elim (fun ha => hjw a (wq a ha)) fun ha => .inr (.inl (hlow _ _ (by omega) ha))
  have hrun := ReservePcsSeg.regrow hkf (X64.memcpyR_claim (Nat.le_refl _)) hpc hrsp hM hcap htmp hax q3 hcopy hR
    (acc_of (γ := γ) h0 (by omega) S.pre.2.2.2.2.1)
  refine Eventually.monoR hrun fun s F => ?_
  have hsame : SameOutside st.data.dmem s.data.dmem fun a =>
      InRange (gbase m0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8) a ∨ InRange q (64 * line.2) a := by
    have e := F.same
    rw [old] at e
    exact e
  have hr : rspOf s.data = gbase m0 := F.rsp
  have hc : SegCall D True y.W c m0 γ st.data.dmem D.rt.budget s.data :=
    SegCall.of hO hFo hco S.stk h0 hg hpl F.kept (hsame.mono fun a ha => ha.elim (fun ha =>
      .inr (.inl (hlow _ _ (by omega) ha))) fun ha => hjw a (wq a ha)) F.mid.df (j := 640) (hr.trans (gbase_sub m0))
      (by omega)
  have hdi : reg s.data .rdi = line.1 := F.rdi
  -- the bytes off the callee's stack and the new block are as before the copy
  have hkeep : ∀ a, ¬ scratchRet m0 D.S a → ¬ RtMem D.σ D.T D.lines D.mem a →
      s.data.dmem.get? a = st.data.dmem.get? a := fun a h1 h2 => hsame a fun h' => h'.elim (fun h' =>
    h1 (hlow _ _ (by omega) h')) fun h' => h2 (hh a (wq a h'))
  have hS1 : Still D y c m0 s.data.dmem := by
    refine S.move (fun a ha => ?_) fun o _ ho => hsame _ fun h' => ?_
    · obtain ⟨u1, -, u3, -⟩ := h.use ha
      exact hkeep a (fun h' => u1 (LocalJob.scratch_local S.stk hco h')) u3
    · have hs := fr_stk h0 (by omega) ho
      rcases h' with h' | h'
      · rw [← gbase_fr] at h'
        have hx : InRange (gbase m0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8)
          (gbase m0 + BitVec.ofNat 64 (128 + o)) := h'
        refine gbase_off_ret h0 hroom hr (o := 128 + o) (by omega) (by omega) ?_
        unfold scratchRet
        rw [hr]
        exact hx
      · exact woff _ (wq _ h') hs
  have hcellk : ∀ a, InRange (cellOf D c) scratchCellBytes a → s.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hkeep a (fun h' => hO.cell_loc hco.2.2 ha (LocalJob.scratch_local S.stk hco h')) fun h' =>
      hO.cell_src hco.2.2 ha (src_iff.2 h')
  refine hc.free hO hFo hco S.stk trivial hA hn (Nat.le_refl _)
    (.of_sub S.pre.2.2.2.2.1 (hr.trans (gbase_sub m0)) (by decide) F.mid.df) F.pc (N := 64 * line.2) (by rw [hdi]; exact hbl)
    fun σ' st' hp _ hpc' hsp' hdf' => ?_
  rw [hdi] at hp ⊢
  have hG2 : ∀ a, InRange line.1 (64 * line.2) a → InRange (gbase m0 + 16#64) 8 a ∨
      RtMem D.σ D.T D.lines D.mem a := fun a ha => .inr (hh a (wl a ha))
  have hfilter : ((γ.tok c.worker).filter fun b => decide (b ≠ (line.1, 64 * line.2))) = [(q, 64 * nc.toNat)] := by
    rw [ht2, List.filter_cons_of_pos (p := fun b => decide (b ≠ (line.1, 64 * line.2))) (decide_eq_true hdiff),
      List.filter_cons_of_neg (p := fun b => decide (b ≠ (line.1, 64 * line.2))) (by simp), List.filter_nil]
  refine hB _ _ ⟨hS1.call h hco hroom hpl hc hp hr hG2, .inr ⟨line, len, sv, nc, q, hfilter, hpc'.trans F.ret,
    by rw [hsp', hr], ((Bare.of_scratchF hF).congr hcellk).congr fun a ha =>
      cell_call h hco S.stk h0 hroom hc hp hG2 ha, hN, ?_, hal⟩⟩
  exact F.mid.move hp.1.1 hdf' fun o h1 h2 =>
    base_call h hco S.stk h0 hroom hc hp hr hG2 (by omega) (by omega) (by omega)

/-- **Segment 3**: `LocalJob.walk` from the return of `posix_memalign`. -/
theorem seg3 (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D y) (hG : GrowOk D y)
    (hstop : ∀ st, AtStop st → D.stop st) {A : Prop} (hA : ¬ A)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} (hn : 4 ≠ n c)
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    (hB : ∀ tk st, Rest4 k ka kf D y c m0 tk st → B c m0 4 tk st) {st : MachineState}
    (hco : ClaimOf D.T D.job.tasks c) (r : Rest3 k ka kf D y c m0 (γ.tok c.worker) st)
    (hg : GhostOk D.rt D.T γ st.data.dmem) (hpl : Solid D γ st.data.dmem)
    (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun s => D.stop s ∨ SegPost D True A y.W Q n B c m0 3 γ st (fun _ => False) s ∨
        FreeIn (D.rt.at γ.rt) (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ) s
          (SegPost D True A y.W Q n B c m0 3 γ st)) st := by
  have hO := h.ok
  have hroom := hG.room
  have hF := h.footOk hG hh
  obtain ⟨S, line, len, h'⟩ := r
  have h0 : StackOk m0 D.S := S.pre.2.2.2.1
  have hff : ∀ q, jWr D True y.W c m0 γ q → ¬ D.Id q ∧ (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧
    GotApart q 1 := fun q hq => foot_facts hO hF hco S.stk hg hpl hq
  -- a state with the lines ready ends the segment
  have fin : ∀ (s : MachineState) (line : BitVec 64 × Nat) (len : Nat), Since D c m0 st.data.dmem s →
      Still D y c m0 s.data.dmem → γ.tok c.worker = lineTok line → Ready k y m0 (cellOf D c) line len s →
      SegPost D True A y.W Q n B c m0 3 γ st (fun _ => False) s := by
    intro s line len W S' ht R
    have hc : SegCall D True y.W c m0 γ st.data.dmem D.rt.budget s.data := by
      refine SegCall.of hO hF hco S.stk h0 hg hpl W.kept (W.same.mono fun q hq => hq.elim (fun hq =>
        .inr (.inl hq)) fun hq => .inr (.inr (.inl ⟨trivial, hq⟩))) R.df (j := 504) ?_ (by omega)
      rw [R.rsp]
      unfold fr
      bv_omega
    exact hc.here trivial hA hn (hB _ _ ⟨S', .inl ⟨line, len, ht, R⟩⟩)
  rcases h' with ⟨ht, R⟩ | ⟨sv, nc, Z, h'⟩
  · exact .done _ (.inr (.inl (fin st line len ⟨fun _ h' => h', fun _ _ => rfl⟩ S ht R)))
  · have hbare := Bare.of_scratchF Z.scr
    have hR := room_of (k := k) (line := line) (sv := sv) hg.1.2.2 h0 (by omega)
      (fun q hq => ⟨(hff q (.inr (.inl hq))).2.1, (hff q (.inr (.inl hq))).2.2.2⟩) hbare.2.2.2.1 hbare.2.2.2.2
      fun q hq hq' => hO.cell_loc hco.2.2 hq (LocalJob.scratch_local S.stk hco hq')
    have hAc := acc_of (k := k) (line := line) (sv := sv) (γ := γ) (c := c) (y := y) h0 (by omega) S.pre.2.2.2.2.1
    have stop : ∀ s : MachineState, X64.Reserve.AtHandleError s → D.stop s := fun s hs =>
      hstop s ⟨_, by simp [stopEntries, X64.Reserve.handleErrorSym], hs⟩
    rcases h' with ⟨-, hax⟩ | ⟨q, ht, hax, htmp, hal⟩
    · -- no block
      rcases Z.place with ⟨-, hpc, hM⟩ | ⟨-, hpc, hM, hcap⟩
      · exact Eventually.monoR (ReservePcsSeg.fail_new hka hkf hpc Z.rsp hM hax hR hAc) fun s hs => .inl (stop s hs)
      · exact Eventually.monoR (ReservePcsSeg.fail_old hka hkf hpc Z.rsp hM hcap hax hR hAc) fun s hs =>
          .inl (stop s hs)
    · rcases Z.place with ⟨hz, hpc, hM⟩ | ⟨hz, hpc, hM, hcap⟩
      · -- a block, no old lines
        have ht1 : γ.tok c.worker = [(q, 64 * nc.toNat)] := by rw [ht, lineTok_zero hz]
        have hb : (q, 64 * nc.toNat) ∈ γ.tok c.worker := by
          rw [ht1]
          exact List.mem_singleton_self _
        obtain ⟨b1, b2, b3, -, b5, -⟩ := hg.1.2.1.2.2 _ (hg.2.1 _ hco.2.2 _ hb)
        refine Eventually.monoR (ReservePcsSeg.finish_new hka hkf hpc Z.rsp hM htmp hax b3 hR hAc) fun s R =>
          .inr (.inl ?_)
        obtain ⟨p1, p2, p3⟩ := done_ready h hG hco S hbare Z.nums b1 b2 hal R
        exact fin s (q, nc.toNat) len p1 p2 (ht1.trans (lineTok_pos (by
          have : 0 < 64 * nc.toNat := b5
          omega)).symm) p3
      · exact Eventually.monoR (copy_run hkf h hG hA hn hB hco S hg hpl hh hR Z.rsp Z.scr Z.nums hz hpc hM hcap ht hax
          htmp hal) fun s hs => .inr (.inr hs)

end

end

#guard_axioms ready_run
#guard_axioms seg3

end ProverX64V3Clmul.Ntt.GatheredRun
