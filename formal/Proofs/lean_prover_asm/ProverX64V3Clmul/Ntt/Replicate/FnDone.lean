module

public import ProverX64V3Clmul.Ntt.Replicate.FnTask
import ProverAsm.Heavy

/-!
# `replicate`'s end and its return (x86-64)

`RInv.post`: at the return, from the run's invariant with the runtime at `σ'` and the scratches holding `lc`, `IN_TASK`
as at the entry,
the `Pool`'s words those of a pool between two dispatches, and the window's bytes the tasks' (`tasksRun`):
`Replicate.FnPost`, the window's words those of the model's `replicate` (`tasksRun_window`).

`done_spec`: from `.LBB628_73` (directive 351, `AtDone`), `IN_TASK` cleared through the frame's word at
`fb + 24`, the pops and `ret`, to `Goal`.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
  LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (Capture CaptureAt chunk)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add)
open ProverX64V3Clmul.Calib (frame_add load_ret)

@[expose] public section

section
variable [Host]

/-- **At `IN_TASK`'s clear** (directive 351, `.LBB628_73`): RSP `fb + 8`; the run's invariant, the runtime at
`σ'` and the scratches holding `lc`; the frame, `IN_TASK`'s address at `fb + 24`; with two threads or more
the `Pool`'s words those of a pool between two dispatches; the window's bytes the tasks'. -/
structure AtDone (k : Nat) (rt : Runtime) (X : RX) (σ' : RtState) (lc : Nat → BitVec 64 × Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 351)
  rsp : rspOf st.data = X.fb + 8#64
  df : st.data.df = false
  inv : RInv rt X σ' lc st.data.dmem
  frame : FrameAt X st.data.dmem
  itSlot : KeccakF.WordAt st.data.dmem (X.fb + BitVec.ofNat 64 24) X.it
  words : 2 ≤ X.T → PoolWords X.pool X.wp X.T st.data.dmem
  win : ∀ q, InRange X.w X.winB q →
    st.data.dmem.get? q = (tasksRun (task X.cap X.B) (ntask X.cap) X.m0.dmem).get? q

/-- The end of a run of `replicate` from `X.m0`: back with `Replicate.FnPost`, or at a stop. -/
def Goal (rt : Runtime) (X : RX) (firstRow : Nat) (st : MachineState) : Prop :=
  (st.pc = retOf X.m0 ∧ rspOf st.data = rspOf X.m0 + 8#64 ∧
    Replicate.FnPost rt X.S X.σ X.T X.pool X.wp X.cell X.sc X.numNtts firstRow X.held X.msgRows X.msgW X.m0
      st.data) ∨ AtStop st

end

end

/-! ## The return -/

public section

variable [Kraken.Labels] {rt : Runtime} {X : RX}

omit [Kraken.Labels] in
/-- A byte of the window: its word, its lane, its byte. -/
theorem win_index {w q : BitVec 64} {held n : Nat} (hn : 0 < n) (hq : InRange w (8 * (held * n)) q) :
    ∃ i l j, i < held ∧ l < n ∧ j < 8 ∧ q = w + BitVec.ofNat 64 (8 * (i * n + l) + j) := by
  set t := (q - w).toNat with ht
  have hlt : t < 8 * (held * n) := hq
  refine ⟨t / 8 / n, t / 8 % n, t % 8, ?_, Nat.mod_lt _ hn, Nat.mod_lt _ (by decide), ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hn).mpr ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm]; exact hlt))
  · have e1 := Nat.div_add_mod (t / 8) n
    have e2 := Nat.div_add_mod t 8
    rw [show 8 * (t / 8 / n * n + t / 8 % n) + t % 8 = t by
      rw [Nat.mul_comm (t / 8 / n) n, e1, e2]]
    rw [ht, eq_add_off]

/-- **`replicate`'s return** from the run's invariant at the end. -/
theorem RInv.post (h : X.Pre rt) {σ' : RtState} {lc : Nat → BitVec 64 × Nat} {m' : MachineData}
    (hi : RInv rt X σ' lc m'.dmem) (hit : m'.dmem.get? X.it = X.m0.dmem.get? X.it)
    (hwords : 2 ≤ X.T → PoolWords X.pool X.wp X.T m'.dmem)
    (hwin : ∀ q, InRange X.w X.winB q →
      m'.dmem.get? q = (tasksRun (task X.cap X.B) (ntask X.cap) X.m0.dmem).get? q)
    (hsv : SavedOff X.Rt X.m0 m') (hdf : m'.df = false) (firstRow : Nat) :
    Replicate.FnPost rt X.S X.σ X.T X.pool X.wp X.cell X.sc X.numNtts firstRow X.held X.msgRows X.msgW X.m0 m' := by
  -- No block newly live but the new lines.
  have hnl : ∀ p, ¬ NewLive X.σ σ' X.T X.sc.lines lc p := by
    rintro p ⟨b, hb, hc, hn, -⟩
    rcases hi.newIn b hb hc with hx | ⟨i, hi', rfl⟩
    · cases hx
    · exact hn i hi' rfl
  -- Memory: the window's bytes are the model's; elsewhere the entry's off what the run may change.
  have core : ∀ p, m'.dmem.get? p = (writeWin X.m0.dmem (reg X.m0 .rdi) X.numNtts firstRow X.held
      (replicate (if reg X.m0 .rdx = 0 then none else some fun i l ↦ X.msgW.getD
          (i * X.numNtts + l) 0) X.numNtts X.msgRows firstRow
        X.held (winBuf X.m0.dmem (reg X.m0 .rdi) X.numNtts firstRow))).get? p ∨
      ¬ InRange X.w X.winB p ∧ p ≠ X.it ∧ X.Chg p := by
    intro p
    have hnw := h.winNw
    by_cases hw : InRange X.w X.winB p
    · left
      -- The window: the tasks' bytes, those of the model's `replicate`.
      obtain ⟨i, l, j, hil, hl, hj, rfl⟩ := win_index h.nPos hw
      rw [hwin _ hw]
      have hR : X.held = X.msgRows * X.R := (Nat.mul_div_cancel' h.dvd).symm
      have hmsg : X.cap.inPlace = true ∧ X.cap.msg = X.cap.dst ∨
          X.cap.inPlace = false ∧ KsAt X.m0.dmem X.cap.msg X.msgW ∧ X.msgW.length = X.msgRows * X.numNtts := by
        by_cases hz : reg X.m0 .rdx = 0
        · left
          refine ⟨by show decide (reg X.m0 .rdx = 0) = true; exact decide_eq_true hz, ?_⟩
          show X.msgA = X.w
          unfold RX.msgA RX.w
          rw [ite_eq_left hz]
        · right
          have hm := h.msg hz
          refine ⟨by show decide (reg X.m0 .rdx = 0) = false; exact decide_eq_false hz, ?_, hm.2⟩
          show KsAt X.m0.dmem X.msgA X.msgW
          unfold RX.msgA
          rw [ite_eq_right hz]
          exact hm.1
      have hcw : ∀ i < 8, ¬ InRange X.cap.dst X.cap.winBytes (X.cell + BitVec.ofNat 64 i) := fun i hi' hin ↦ by
        have hwb : X.cap.winBytes = X.winB := by
          show 8 * (X.R * X.L) = 8 * (X.held * X.numNtts)
          rw [hR, RX.L]; ring
        rw [hwb] at hin
        exact (h.reads (.inr (.inr (.inr (.inl (inRange_add_lt hi')))))).2.2.2
          ⟨_, List.mem_append_right _ RX.Pre.win_mem, hin⟩
      have := tasksRun_window (c := X.cap) (d := X.m0.dmem) (numNtts := X.numNtts) (firstRow := firstRow)
        (held := X.held) (msgRows := X.msgRows) (R := X.R) (msgW := X.msgW) h.nPos h.mPos hR rfl rfl
        h.winMapped hnw hmsg hcw hil hl hj
      refine Eq.trans this ?_
      have hmb : msgBuf X.cap.inPlace X.numNtts X.msgW =
          (if reg X.m0 .rdx = 0 then none else some fun i l ↦ X.msgW.getD (i * X.numNtts + l) 0) := by
        show (if decide (reg X.m0 .rdx = 0) = true then (none : Option Buf)
          else some fun i l ↦ X.msgW.getD (i * X.numNtts + l) 0) = _
        by_cases hz : reg X.m0 .rdx = 0
        · rw [ite_eq_left (decide_eq_true hz), ite_eq_left hz]
        · rw [ite_eq_right (by simpa using hz), ite_eq_right hz]
      rw [hmb]
      rfl
    · -- Elsewhere: the entry's.
      have hoff : (writeWin X.m0.dmem (reg X.m0 .rdi) X.numNtts firstRow X.held
          (replicate (if reg X.m0 .rdx = 0 then none else some fun i l ↦ X.msgW.getD
              (i * X.numNtts + l) 0) X.numNtts X.msgRows
            firstRow X.held (winBuf X.m0.dmem (reg X.m0 .rdi) X.numNtts firstRow))).get? p = X.m0.dmem.get? p := by
        unfold writeWin
        rw [get?_writeBytes _ _ _ _ _ (by unfold NoWrap at hnw; unfold RX.winB at hnw; omega),
          ite_eq_right (show ¬ ((p - reg X.m0 .rdi).toNat < 8 * (X.held * X.numNtts)) from hw)]
      by_cases hpi : p = X.it
      · left
        rw [hoff, hpi, hit]
      · by_cases hc : X.Chg p
        · exact .inr ⟨hw, hpi, hc⟩
        · left
          rw [hoff]
          exact hi.same p hc
  have harr0 : 2 ≤ X.T → ∀ q, InRange X.wp workerBytes q → m'.dmem.get? q = X.m0.dmem.get? q := fun hT q hq ↦
    hi.same q (h.fixed_not_chg (.inr (.inr ⟨hT, hq⟩)))
  refine ⟨σ', lc, ⟨⟨hi.rtAt, fun b hb hnb _ ↦ hi.live b hb fun i hi' e ↦ hnb
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', e.symm⟩),
    hi.ready h hwords, fun q hq ↦ PoolMem.back hi.woken harr0 hq, fun i hi' q hq ↦ .inl (hi.newLines i hi' q hq),
    fun b hb hnb q hq ↦ .inl (hi.newLive b hb hnb q hq), fun p hp ↦ ?_, hi.threads⟩, hsv, hdf, fun p hp ↦ ?_⟩, hi.newIn,
        hi.hole,
    hi.woken, fun p hp ↦ ?_⟩
  · rcases hi.own p hp with ho | hu | ⟨i, hi', hl⟩
    · exact .inl ho
    · exact .inr (.inl hu)
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩), hl⟩)
  · refine (core p).resolve_right fun ⟨hw, hpi, hc⟩ ↦ hp (.inl ⟨?_, hnl p⟩)
    rcases hc with (hs | he | hw' | ⟨hT, hq⟩) | (ho | hu | ⟨i, hi', hl⟩) | ⟨hT, hq | ⟨i, h0, hi', hq⟩⟩
    · exact .inl hs
    · exact absurd he hpi
    · exact absurd hw' hw
    · exact .inr (.inr (.inr (.inl (.inl ⟨hT, .inl hq⟩))))
    · exact .inr (.inl ho)
    · exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi', .inr hl⟩))))
    · exact .inr (.inr (.inr (.inl (.inr ⟨hT, hq⟩))))
    · exact .inr (.inr (.inr (.inl (.inl ⟨hT, .inr (.inl (RX.Pre.entry_arr hi' hq))⟩))))
  · refine (core p).resolve_right fun ⟨hw, hpi, hc⟩ ↦ hp ?_
    rcases hc with (hs | he | hw' | ⟨hT, hq⟩) | hr | ⟨hT, hq⟩
    · exact .inl hs
    · exact absurd he hpi
    · exact absurd hw' hw
    · exact .inr (.inr (.inr ⟨hT, .inl hq⟩))
    · exact .inr (.inl hr)
    · exact .inr (.inr (.inr ⟨hT, .inr hq⟩))

end

/-! ## The end -/

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

/-- **The end**: `IN_TASK` cleared, the pops and `ret`, to `replicate`'s return. -/
theorem done_spec (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) {σ' : RtState}
    {lc : Nat → BitVec 64 × Nat} {st : MachineState} (hA : AtDone k rt X σ' lc st) (firstRow : Nat) :
    Eventually (step1 Host.exe) (Goal rt X firstRow) st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  have hst := h.stackOk
  have hinv := hA.inv
  set d := st.data.dmem with hd
  have hitR := h.it_byte.1
  have A01 : Apart X.fb 184 X.it 1 := ProverX64V3Clmul.Mle.EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ by
      obtain rfl : j = 0 := by omega
      rw [BitVec.add_zero] at hin
      exact hitR (h.fb_scratchRet hS hin)
  have hitM : (d.get? X.it).isSome := hinv.wr_some h (.inr (.inl rfl))
  set env := ProverX64V3Clmul.Calib.frameEnv X.m0 st.data 176 [(X.it, 1)] with henv
  have hwf : env.WFRo := (Env.wf_of (env := env)
    ⟨⟨hinv.fbMapped h hS, hFnw⟩,
      ⟨fun i hi ↦ by
        obtain rfl : i = 0 := (by omega)
        show (d.get? (X.it + BitVec.ofNat 64 0)).isSome = true
        rw [BitVec.add_zero]; exact hitM, X.it.isLt⟩, trivial⟩
    (List.pairwise_cons.mpr ⟨fun b hb ↦ by
      simp only [List.mem_singleton] at hb; subst hb; exact A01, List.pairwise_singleton _ _⟩)).toWFRo
  have hm0 : Match env doneS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = X.fb + BitVec.ofInt 64 8; exact hA.rsp, trivial⟩ trivial trivial
      ⟨by
        show env.load 0 24 8 = X.it + BitVec.ofInt 64 0
        rw [Trace.add_ofInt_zero]
        exact KeccakF.load_of_wordAt hA.itSlot, trivial⟩
  obtain ⟨hmem, hsp, hbx, h12, h13, h14, h15, hbp⟩ := doneFacts
  refine walk_then hp wDone hwf (by simp [AllOf, Stop.RetOk]) hA.pc hm0 ⟨fun st' h1 ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := h1
  -- The return address, the entry's.
  have hret : ∀ j < 8, d.get? (rspOf X.m0 + BitVec.ofNat 64 j) = X.m0.dmem.get? (rspOf X.m0 + BitVec.ofNat 64 j) :=
    fun j hj ↦ hinv.same _ (h.notChg (h.ret_byte hj).1 (h.ret_byte hj).2)
  have hpc' : st'.pc = retOf X.m0 := by rw [hpc]; exact load_ret (ProverX64V3Clmul.Runtime.StackOk.mono hst hS) hret
  -- Memory: `IN_TASK` cleared, the rest kept.
  have hag : ∀ q, q ≠ X.it → st'.data.dmem.get? q = d.get? q := fun q hq ↦
    hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1', h2'⟩ ↦ by
      rw [hmem] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      simp only [env, Env.ofMachine, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := X.it.isLt
      simp at h1' h2'
      exact hq (BitVec.eq_of_toNat_eq (by omega))
  have hclr : st'.data.dmem.get? X.it = some 0 := by
    have := hm.mem 1 X.it 1 rfl 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this, memByte, hmem]
    simp [findWrite, Sym.byteOf, Sym.eval]
  have hit0 : X.m0.dmem.get? X.it = some 0 := by
    have := WordAt.byte h.inTask (i := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [this]; rfl
  have hk : Kept d st'.data.dmem := hm.kept_ro hwf
  have hinv' : RInv rt X σ' lc st'.data.dmem := hinv.writes h hk fun q hq ↦ hag q fun he ↦ hq (.inr (.inl he))
  -- The callee-saved registers, the pushed words.
  have hsave : ∀ (r : Reg64) (j : Nat) (sv : Sym), j < 6 → savedAt j = r → wDone.S0.reg r = some sv →
      sv = .load 0 (128 + 8 * j) 8 → reg st'.data r = reg X.m0 r := fun r j sv hj hr hs he ↦ by
    rw [show reg st'.data r = sv.eval env from hm.regs _ _ hs, he]
    rw [← hr]
    exact KeccakF.load_of_wordAt (hA.frame.saves j hj)
  have hsv : SavedOff X.Rt X.m0 st'.data := ⟨fun r hr ↦ by
      cases r <;> simp [calleeSaved] at hr
      · exact hsave .rbx 0 _ (by decide) rfl hbx rfl
      · exact hsave .rbp 5 _ (by decide) rfl hbp rfl
      · exact hsave .r12 1 _ (by decide) rfl h12 rfl
      · exact hsave .r13 2 _ (by decide) rfl h13 rfl
      · exact hsave .r14 3 _ (by decide) rfl h14 rfl
      · exact hsave .r15 4 _ (by decide) rfl h15 rfl,
    fun q hn hq ↦ hk q (hinv.kept q hn hq)⟩
  refine .done _ (.inl ⟨hpc', ?_, hinv'.post h (by rw [hclr, hit0]) ?_ ?_ hsv (hm.df.trans hA.df) firstRow⟩)
  · show st'.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hsp]
    exact ProverX64V3Clmul.Calib.frame_rsp (m0 := X.m0) 176 8
  · -- The `Pool`'s words: `IN_TASK` is none of its bytes.
    exact fun hT ↦ (hA.words hT).keep fun q hq ↦ hag q fun he ↦ (h.poolPre hT).itApart (he ▸ ⟨hT, .inl hq⟩)
  · intro q hq
    rw [hag q fun he ↦ h.it_region RX.Pre.win_mem (he ▸ hq)]
    exact hA.win q hq

end

end ProverX64V3Clmul.Ntt.ReplicateFn
