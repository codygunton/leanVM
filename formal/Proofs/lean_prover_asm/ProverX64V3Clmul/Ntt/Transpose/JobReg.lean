module

public import ProverX64V3Clmul.Ntt.Transpose.JobBd
public import ProverX64V3Clmul.Runtime.RegisterCall
public import ProverX64V3Clmul.Runtime.ReservePcsSeg
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s job: from the task loop's head to the tile's start

A worker that has not registered its thread-local destructor calls `register`, whose tail call enters the C library's
`__cxa_thread_atexit_impl`. There the segment ends. Else the segment ends at the tile's start, without a call.

- `quiet_own`: what a boundary's cut speaks of stays across a call from the closure's frame.
- `Base.quiet`: `Base` across a run that writes the claim's stack only.
- `head_seg`: the segment, from a state at the head that the claim's code reached with writes on its stack only.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

set_option Elab.async false

public section

variable [Host] {k : Nat} {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost} {u : Nat}
  {line : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- The frame's base, as a number. -/
theorem fb_toNat {m0 : MachineData} {N : Nat} (h0 : StackOk m0 N) (hN : 176 ≤ N) :
    (rspOf m0 - 176#64).toNat = (rspOf m0).toNat - 176 :=
  ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (Nat.le_trans hN h0.1)

omit [Host] in
/-- **The frame is above the stack of a function called from it.** -/
theorem frame_above {m0 : MachineData} {N S : Nat} (h0 : StackOk m0 N) (hS : S + 176 ≤ N) {i : Nat} (hi : i < 184) :
    ¬ InRange (rspOf m0 - 176#64 - BitVec.ofNat 64 S) S (rspOf m0 - 176#64 + BitVec.ofNat 64 i) := by
  have e := fb_toNat h0 (by omega)
  have h1 := h0.1
  have h2 := h0.2.1
  refine ProverX64V3Clmul.Runtime.ReservePcsSeg.above_stack (n := 184) (by omega) ?_ hi
  unfold NoWrap
  omega

/-- **What a boundary's cut speaks of stays** across a call into the C library from the closure's frame. -/
theorem quiet_own (h : Site D t)
    (hp : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hstk : rspOf m0 = D.stk c.worker) (hco : ClaimOf D.T D.job.tasks c) {d : DataMem} (hpl : Solid D γ d) {S : Nat}
    {m m' : MachineData} (hq : QuietCall D m0 γ d S m) (hS : S + 176 ≤ D.S) (hsp : rspOf m = rspOf m0 - 176#64)
    {σ' : RtState} (hr : RtPost D.rt S γ.rt σ' (fun _ => False) m m') (q : BitVec 64) (ho : Own D t c m0 q) :
    m'.dmem.get? q = m.dmem.get? q := by
  have off : ¬ scratchRet m0 D.S q → (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q → ¬ D.Local q →
      m'.dmem.get? q = m.dmem.get? q := fun h1 h2 h3 h4 => (hq.solid hpl hr h2 h3 h4).trans (hq.same q h1).symm
  rcases ho with ⟨i, hi, rfl⟩ | ho | ho
  · refine hq.stack h.ok hpl hr (frame_stk hp.2.2.2.1 (by omega) hi) fun hs => ?_
    unfold scratch at hs
    rw [hsp] at hs
    exact frame_above hp.2.2.2.1 hS hi hs
  · have hl := h.ok.cell_loc hco.2.2 ho
    exact off (fun hs => hl (LocalJob.scratch_local hstk hco hs)) (h.ok.cell_mapped hco.2.2 ho)
      (fun h' => h.ok.cell_src hco.2.2 ho (src_iff.2 h')) hl
  · obtain ⟨b1, b2, b3, -⟩ := h.bytes q (.inl ho)
    exact off (fun hs => b1 (LocalJob.scratch_local hstk hco hs)) b2 b3 b1

/-- **`Base` across a run that writes the claim's stack only.** -/
theorem Base.quiet (b : Base D t c m0 u (γ.tok c.worker) st) (h : Site D t) (hco : ClaimOf D.T D.job.tasks c)
    (hu : u ≤ c.stop) {s : MachineState} (hk : Kept st.data.dmem s.data.dmem)
    (hs : SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S)) (hdf : s.data.df = false) :
    Base D t c m0 u (γ.tok c.worker) s := by
  have loc : ∀ {q}, scratchRet m0 D.S q → D.Local q := fun hq => LocalJob.scratch_local b.stk hco hq
  obtain ⟨line, hl, ht⟩ := b.line
  refine b.of_same hu (fun q hq => hs q fun h' => (h.bytes q (.inl hq)).1 (loc h'))
    (fun q hq => hs q fun h' => (h.bytes q (.inr (h.out hco hq))).1 (loc h')) hdf ⟨line, ?_, ht⟩
  exact LocalJob.scratchAt_congr hl (fun q hq => hs q fun h' => h.ok.cell_loc hco.2.2 hq (loc h'))
    fun i hi => hk _ (hl.2.2.2.2.2.2.2.1 i hi)

/-- The stack of the closure's call is the claim's. -/
theorem jctx_stk (h : Site D t) {σ : RtState} {d : DataMem} {q : BitVec 64}
    (hq : scratchRet (jctx D t c m0 σ line u d).m0 (jctx D t c m0 σ line u d).n q) : scratchRet m0 D.S q := by
  rw [jctx_n h] at hq
  exact hq

/-- **From the head to the tile's start or to the C library**: the segment from a state `s1` at the head of tile `u`,
which the claim's code reached from the boundary `st` with writes on its stack only. -/
theorem head_seg {kr : Nat} (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr) (h : Site D t)
    (hp : NativeRustcX64.Placed code k) (w : Here D c γ st.data.dmem) (b : Base D t c m0 u (γ.tok c.worker) st)
    (r : Rest D t c m0 γ line st.data.dmem) (hu : u < c.stop)
    (hw : NativeRustcX64.word st.data.dmem (rspOf m0) = r16 m0) {A : Prop} (hA0 : ¬ A)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} {i : Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (hn : i + 1 ≠ n c)
    (hB : ∀ s, Base D t c m0 u (γ.tok c.worker) s → AtCut k D t c m0 c365 u s ∨ AtCut k D t c m0 c98 u s →
      B c m0 (i + 1) (γ.tok c.worker) s) {x : Ctx} (hxe : x = jctx D t c m0 γ.rt line u st.data.dmem)
    {s1 : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) head (Ph x) g s1 (rtRel x.Rel))
    (hk : Kept st.data.dmem s1.data.dmem) (hs : SameOutside st.data.dmem s1.data.dmem (scratchRet m0 D.S)) :
    Eventually (jConf D t c m0 γ).tr (fun s =>
      SegPost D True A t.ClaimW Q n B c m0 i γ st (fun _ => False) s ∨
      QuietIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ)
        (jWr D True t.ClaimW c m0 γ) s (SegPost D True A t.ClaimW Q n B c m0 i γ st fun _ => False)) s1 := by
  subst hxe
  have hx := jctx_ok h r u
  have hA' := head_gD hA
  have hP' := hA'.p
  have hroom := h.room
  have h0 : StackOk m0 D.S := b.pre.2.2.2.1
  have hdf1 : s1.data.df = false := hP'.2.2.2.2.2.2
  -- a leaf of the head writes the claim's stack only
  have leaf : ∀ {S : SState} {s : MachineState} {lo hi : Nat}, hi ≤ 176 →
      Match (head.envAt k (gD (jctx D t c m0 γ.rt line u st.data.dmem) g) s1.data) S s.data →
      writesWithin S [(0, lo, hi)] = true → SameOutside s1.data.dmem s.data.dmem (scratchRet m0 D.S) ∧
        Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (scratchRet m0 D.S) :=
    fun {S s lo hi} hhi hm hwi => by
      have h1 : SameOutside s1.data.dmem s.data.dmem (scratchRet m0 D.S) :=
        (hm.sameOutside_within hA'.wf hwi).mono fun a ha =>
          jctx_stk h (hx.frameLim (c := head) rfl (g17_eq hA') hhi ha).1
      exact ⟨h1, fun q hq => hm.kept_ro hA'.wf q (hk q hq), fun q hq => (h1 q hq).trans (hs q hq)⟩
  refine head_step hp hx (body_in h r.pre.1) hA (fun {S s} hok hrsp hm hpc => ?_) (fun {S s} hok hm hpc => ?_)
  · -- `register`, to the C library's entry
    have hwi : writesWithin S [(0, 0, 120)] = true := by
      simp only [callOk2, Bool.and_eq_true] at hok
      exact hok.1.1.1.1.2
    obtain ⟨hs1, hk2, hs2⟩ := leaf (by decide) hm hwi
    have hdf2 : s.data.df = false := hm.df.trans hdf1
    have hsp : rspOf s.data = rspOf m0 - 176#64 := (hm.regs .rsp _ hrsp).trans (by
      show (head.envAt k (gD (jctx D t c m0 γ.rt line u st.data.dmem) g) s1.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (b := gD (jctx D t c m0 γ.rt line u st.data.dmem) g 17) (n := 184) rfl, g17_eq hA',
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl)
    have hq1 : QuietCall D m0 γ st.data.dmem (D.rt.budget + 56) s.data :=
      QuietCall.of h.ok w.claim b.stk h0 w.ghost w.solid hk2 hs2 hdf2 (j := 176) hsp (by omega)
    have hpre : ProverX64V3Clmul.Runtime.Register.RegisterPre D.rt D.rt.budget γ.rt s.data :=
      ⟨hq1.pre, .of_sub b.pre.2.2.2.2.1 hsp (by decide) hdf2, (RtPre.gotAt hq1.pre (List.singleton_sublist.mpr cxa_mem) (areas := [])
        fun _ h => absurd h List.not_mem_nil).1, h.cxa⟩
    have hrun := ProverX64V3Clmul.Runtime.Register.register_call hkr hpre (Rd := (jConf D t c m0 γ).Rd)
      (Wr := (jConf D t c m0 γ).Wr)
      (fun q hq => ⟨jConf_rd (jConf_wr (.inr (.inl (hq1.sub q hq)))), jConf_wr (.inr (.inl (hq1.sub q hq)))⟩)
      fun i hi => jConf_shared (.inr ⟨"__cxa_thread_atexit_impl", by simp [slotSyms], inRange_self hi⟩)
    have es : (⟨s.data, Kraken.label! ProverX64V3Clmul.Runtime.Register.entryLabel⟩ : MachineState) = s := by
      show _ = (⟨s.data, s.pc⟩ : MachineState)
      rw [show s.pc = Kraken.label! ProverX64V3Clmul.Runtime.Register.entryLabel from hpc.1]
    rw [es] at hrun
    refine (Eventually.of_lift (fun s P hs => (jConf D t c m0 γ).lift s P hs) hrun).monoR fun s2 hC => .inr ?_
    have hsp2 : rspOf s2.data = rspOf m0 - 176#64 := hC.rsp.trans hsp
    -- `register`'s 56 bytes are on the claim's stack, below the frame
    have h56 : ∀ q, InRange (rspOf s.data - 56#64) 56 q → scratchRet m0 D.S q := fun q hq =>
      scratchRet_down h0 (S := 56) (j := 176) hsp (by omega) (BarFix.toRet hq)
    have hs3 : SameOutside st.data.dmem s2.data.dmem (scratchRet m0 D.S) := fun q hq =>
      (hC.same q fun h' => hq (h56 q h')).trans (hs2 q hq)
    have hq2 : QuietCall D m0 γ st.data.dmem D.rt.budget s2.data :=
      QuietCall.of h.ok w.claim b.stk h0 w.ghost w.solid (fun q hq => hC.saved.2 q (hk2 q hq)) hs3 hC.df (j := 176)
        hsp2 (by omega)
    refine hq2.cxaIn trivial hA0 hn (Nat.le_refl _)
      (.of_sub b.pre.2.2.2.2.1 hsp2 (by decide) hC.df) hC.pc hC.dso fun σ' s3 hpost hlive e1 e2 e3 => ?_
    have hown : ∀ q, Own D t c m0 q → s3.data.dmem.get? q = s.data.dmem.get? q := fun q hq => by
      refine (quiet_own h b.pre b.stk w.claim w.solid hq2 (by omega) hsp2 hpost q hq).trans (hC.same q fun h' => ?_)
      rcases hq with ⟨i, hi, rfl⟩ | hq | hq
      · rw [hsp] at h'
        exact frame_above h0 (S := 56) (by omega) hi h'
      · exact h.ok.cell_loc w.claim.2.2 hq (LocalJob.scratch_local b.stk w.claim (h56 _ h'))
      · exact (h.bytes q (.inl hq)).1 (LocalJob.scratch_local b.stk w.claim (h56 _ h'))
    have hreg : ∀ r, calleeSaved r = true → s3.data.regs.get64 r = s.data.regs.get64 r := fun r hr =>
      (hpost.1.1 r hr).trans (hC.saved.1 r hr)
    obtain ⟨line', hl', ht'⟩ := b.line
    obtain ⟨-, hline⟩ := hq2.line h.ok w.claim w.solid hpost hlive hl' ht'
    have solid : ∀ q, Shared t D.job.data q ∨ InRange t.out (8 * t.outLen) q →
        s3.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
      obtain ⟨b1, b2, b3, -⟩ := h.bytes q hq
      exact hq2.solid w.solid hpost b2 b3 b1
    refine hB s3 (b.of_same (Nat.le_of_lt hu) (fun q hq => solid q (.inl hq))
      (fun q hq => solid q (.inr (h.out w.claim hq))) e3 ⟨line', hline, ht'⟩) (.inl ?_)
    have hmo : MemOk (jctx D t c m0 γ.rt line u st.data.dmem) s.data.dmem :=
      hP'.2.2.2.2.1.trans hx hs1 fun a ha => .inl (by rw [jctx_n h]; exact ha)
    have hG0 : HG (jctx D t c m0 γ.rt line u st.data.dmem) (gC σReg [] [] (head.envAt k
        (gD (jctx D t c m0 γ.rt line u st.data.dmem) g) s1.data) { s3.data with dmem := s.data.dmem }) := hP'.1
    have back := Anch.back (m0 := m0) (B := c365) (d2 := { s3.data with dmem := s.data.dmem }) hA' hw hm hok
      (Nat.le_refl 9) rfl hreg (e2.trans (by rw [hC.rsp])) rfl
      (fun q hq => aliasesH_eval (c := c365) (d := { s3.data with dmem := s.data.dmem }) hx rfl hG0 hmo q hq)
    have hG : HG (gx D t c m0 u) (gC σReg [] [] (head.envAt k
        (gD (jctx D t c m0 γ.rt line u st.data.dmem) g) s1.data) { s3.data with dmem := s.data.dmem }) := hG0
    have hV : VG (gx D t c m0 u) (gC σReg [] [] (head.envAt k
        (gD (jctx D t c m0 γ.rt line u st.data.dmem) g) s1.data) { s3.data with dmem := s.data.dmem }) :=
      head_VG hx hP' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have at3 := back.stay movable_c365 b.pre rfl (j := 9) rfl (by decide) (fun _ => hG) (fun _ => hV)
      (M := s3.data.dmem) hown
    refine ⟨_, ?_, hG, hV⟩
    have e : s3 = ⟨s3.data, Host.addrOf (k + c365.i)⟩ := by
      show (⟨s3.data, s3.pc⟩ : MachineState) = _
      rw [show s3.pc = Host.addrOf (k + c365.i) from e1.trans (hC.ret.trans hpc.2)]
    rw [e]
    exact at3
  · -- the tile's start, without a call
    have hwi : writesWithin S [(0, 24, 120)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    obtain ⟨-, hk2, hs2⟩ := leaf (by decide) hm hwi
    obtain ⟨g', h98⟩ := head_c98 hx hA hok hm hpc
    refine .done _ (.inl (seg_end h w b.stk hA0 hk2 (hs2.mono fun q hq => .inr (.inl hq))
      (hB s (b.quiet h w.claim (Nat.le_of_lt hu) hk2 hs2 (hm.df.trans hdf1))
        (.inr ⟨g', Anch.of (d0 := st.data.dmem) h98 hw, h98.p.1.1, h98.p.2⟩)) fun he => absurd he hn))

end

#guard_axioms quiet_own
#guard_axioms head_seg

end ProverX64V3Clmul.Ntt.Transpose
