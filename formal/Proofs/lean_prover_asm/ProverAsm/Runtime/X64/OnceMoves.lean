module

public import ProverAsm.Runtime.X64.OnceCall
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.OnceOwner
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The pool's moves of `Once::call`, run by its pinned code

On the pool's machine a claim's call of `Once::call` is not one step: it begins (`OnceBeginIn`), the closure runs as the
claim's own code, and it publishes (`OnceEndIn`); on a COMPLETE word it returns at once (`OnceDoneIn`). The machine
takes these moves as given (`SegEnd`). Here each is a run of the pinned code (`Isa.OnceCall.code`), with no other
thread's write inside the move:

- `begin_run`: from a state with `OnceBeginIn`, the code gets to the closure's entry, the word `1`, in a state of the
  move's post. The call is then open (`Opened`): the frame holds what the code reads after the closure;
- `end_lone`, `end_run`: from a state with `OnceEndIn` in an open call, the code gets to a state of the move's post. The
word there is `1`, or `5` when a caller waits. From `5` the code calls the futex wake: its contract is a premise
  (`FutexWakeSpec`),
  with the slot of `syscall`. Between the begin and this state other threads may have run: only the registers, the
  frame and the word RUNNING are asked;
- `done_run`: from a state with `OnceDoneIn`, the code returns in a state of the move's post.

**Not here.** The wait: a caller that finds the word RUNNING calls `syscall` with `FUTEX_WAIT_BITSET` and, if that
fails, `__errno_location`. No contract of the statement covers these two calls. And the atomicity: that other threads'
steps between two instructions of a move commute with it is the machine's reduction, which is trusted
(`TCB-runtime.md`).
-/

namespace ProverAsm.Runtime.OnceWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Isa
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt stackOk_mapped)

@[expose] public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m t : MachineData}

/-- **The call `o` is open in the code placed at `k`**: it began at `o.m` on the word `3`, and `o.m1` is the state at
the closure's entry, where the first walk stops. -/
def Opened (k : Nat) (rt : Runtime) (o : OnceRun) : Prop :=
  ∃ (σ : RtState) (f : Int64), OncePre rt o.S σ f o.m ∧ WordAt o.m.dmem (reg o.m .rdi) 4 3 ∧
    Match (envE o.m f.toBitVec (Host.addrOf (k + 77)).toBitVec) e3W.S0 o.m1 ∧ retOf o.m1 = Host.addrOf (k + 77)

/-- **The begin**: from a state with `OnceBeginIn`, the pinned code gets to the closure's entry in a state of the move's
post, with the call open and the word `1`. -/
theorem begin_run (hp : NativeRustcX64.Placed OnceCall.code k) {Rd Wr : BitVec 64 → Prop} {st : MachineState}
    {post : OnceRun → MachineState → Prop} (h : OnceBeginIn rt Rd Wr st post) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ o, Opened k rt o ∧ o.m = st.data ∧ o.m1 = st'.data ∧
      WordAt o.m1.dmem (reg o.m .rdi) 4 1 ∧ post o st') st := by
  obtain ⟨S, σ, f, hpc, ⟨-, hpre⟩, h3, -, -, hpost⟩ := h
  obtain ⟨m, pc⟩ := st
  dsimp only at hpc hpre h3 hpost
  subst hpc
  refine Eventually.mono (entry3_reaches hp hpre h3) fun st' h' ↦ ?_
  obtain ⟨t, pc'⟩ := st'
  obtain ⟨hmt, -, hpc, hra⟩ := h'
  dsimp only at hmt hpc hra
  have hpc' : pc' = f := hpc.trans (Int64.ofBitVec_toBitVec f)
  subst hpc'
  have h1 := word_one hmt
  exact ⟨⟨S, m, t⟩, ⟨σ, _, hpre, h3, hmt, hra⟩, rfl, rfl, h1, hpost t (callback hpre h3 hmt).1 (.inl h1)⟩

/-- **The return on a COMPLETE word**: from a state with `OnceDoneIn`, the pinned code returns in a state of the move's
post. -/
theorem done_run (hp : NativeRustcX64.Placed OnceCall.code k) {Rd Wr : BitVec 64 → Prop} {st : MachineState}
    {post : MachineState → Prop} (h : OnceDoneIn rt Rd Wr st post) : Eventually (step1 Host.exe) post st := by
  obtain ⟨S, σ, f, hpc, ⟨-, hpre⟩, h0, -, -, hpost⟩ := h
  obtain ⟨m, pc⟩ := st
  dsimp only at hpc hpre h0 hpost
  subst hpc
  refine Eventually.mono (zero_run hp hpre h0 (Q := fun _ _ _ ↦ True)) fun st' h' ↦ hpost st' ?_
  obtain ⟨h1, h2, hsv, hdf, -, hz, hh⟩ := h'
  exact ⟨h1, h2, hsv.1, hdf, (hz h0).1, (hz h0).2, hh⟩

/-- The walk to the wake: its environment is well formed. -/
theorem wake_wf (hpre : OncePre rt S σ f m) {m2 : MachineData} (hfm : Mapped m2.dmem (rspOf m - 112#64) 120)
    (hwm : Mapped m2.dmem (reg m .rdi) 4) (hsm : Mapped m2.dmem (gotAddr "syscall") 8) {sys ret : BitVec 64} :
    (envQ m m2 sys ret).WFRo := by
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hsn := (stack_region hpre.1).2
  have a01 := frame_word hpre
  have a02 : Apart (rspOf m - 112#64) 120 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) (by decide) hsn fun i hi hin ↦ hpre.1.2.2.2.2.2 _ hsys i hi (stack_in hpre.1 hin)
  have a12 : Apart (reg m .rdi) 4 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) (by decide) hpre.2.2.2.2.1 fun i hi hin ↦ hpre.2.2.2.2.2.2.1 _ hsys i hi hin
  refine Env.wf_of_ro ⟨⟨hfm, hsn⟩, ⟨hwm, hpre.2.2.2.2.1⟩, ⟨hsm, (hpre.1.2.2.2.2.1.1 _ hsys).2.1⟩, trivial⟩ ?_
  intro r r' b b' n n' hro hne hb hb'
  match r, r', hb, hb' with
  | 0, 0, _, _ => exact absurd rfl hne
  | 0, 1, hb, hb' => cases hb; cases hb'; exact a01
  | 0, 2, hb, hb' => cases hb; cases hb'; exact a02
  | 1, 0, hb, hb' => cases hb; cases hb'; exact Or.symm a01
  | 1, 1, _, _ => exact absurd rfl hne
  | 1, 2, hb, hb' => cases hb; cases hb'; exact a12
  | 0, _ + 3, _, hb' => nomatch hb'
  | 1, _ + 3, _, hb' => nomatch hb'
  | 2, _, _, _ => exact (hro (show 2 ∈ [2] by decide)).elim
  | _ + 3, _, hb, _ => nomatch hb

/-- The walk to the wake: at the closure's return `m2` with the word `5` its state matches. -/
theorem wake_match (hpre : OncePre rt S σ f m) {ret0 : BitVec 64} (hmt : Match (envE m f.toBitVec ret0) e3W.S0 t)
    (hrsp : rspOf t = rspOf m - 112#64) {m2 : MachineData} (hursp : rspOf m2 = rspOf t + 8#64)
    (hsv : ∀ g, calleeSaved g = true → m2.regs.get64 g = t.regs.get64 g) (hk : FrameKept m t m2.dmem)
    (h5 : WordAt m2.dmem (reg m .rdi) 4 5) {sys : BitVec 64} (hsys : WordAt m2.dmem (gotAddr "syscall") 8 sys.toNat)
    (ret : BitVec 64) : Match (envQ m m2 sys ret) sWake m2 := by
  obtain ⟨-, eb, ex, -⟩ := e3_regs
  have h0 : Match (envQ m m2 sys ret) sWake0 m2 := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨?_, trivial⟩ trivial trivial
    · show rspOf m2 = (rspOf m - 112#64) + BitVec.ofInt 64 8
      rw [hursp, hrsp, show BitVec.ofInt 64 8 = 8#64 by decide]
    · show m2.regs.get64 .rbp = (rspOf m - 112#64) + BitVec.ofInt 64 104
      rw [hsv .rbp rfl, hmt.regs .rbp _ eb]
      rfl
    · show m2.regs.get64 .rbx = reg m .rdi + BitVec.ofInt 64 0
      rw [hsv .rbx rfl, hmt.regs .rbx _ ex]
      rfl
    · show gotAddr "syscall" = _
      rw [gotAddr, show gotLabel "syscall" = "syscall@GOTPCREL" by decide]
  refine ((Pushed.match (hk.pushed hpre hmt hrsp) h0 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).withKnownBytes
    (r := 2) (off := 0) (n := 8) (v := .var 6) fun i hi ↦ ?_).withKnownBytes
      (r := 1) (off := 0) (n := 4) (v := .lit 5) (word_known h5 rfl)
  show m2.dmem.get? (gotAddr "syscall" + BitVec.ofNat 64 (0 + i)) = some (UInt8.ofNat (sys.toNat / 2 ^ (8 * i)))
  rw [Nat.zero_add, hsys.byte hi, Nat.pow_mul]

/-- What the walk to the wake writes: the return address's slot of the wake's call, or the word. -/
theorem wake_written {m2 : MachineData} {sys ret : BitVec 64} (hpre : OncePre rt S σ f m) {p : BitVec 64}
    (hp : Written (envQ m m2 sys ret) wakeW.S0 p) : InRange (rspOf m - 112#64) 8 p ∨ InRange (reg m .rdi) 4 p := by
  obtain ⟨w, hw, b, sz, hb, hlo, hhi⟩ := hp
  have hw' := List.all_eq_true.mp wake_regs.2.2.2.2 w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hnw := hpre.2.2.2.2.1
  rcases hw' with ⟨hr, hle⟩ | ⟨hr, hle⟩
  · rw [hr] at hb
    cases hb
    left
    rw [inRange_iff (by omega)]
    omega
  · rw [hr] at hb
    cases hb
    right
    rw [inRange_iff hnw]
    omega

/-- **From the closure's return to `Once::call`'s, a caller waiting**: as `back_run`, from the word `5`. The run stores
the state's word in the `Once` word, calls the futex wake with `Sw ≤ S` bytes of stack, and returns. -/
theorem wake_run (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : OncePre rt S σ f m)
    (h3 : WordAt m.dmem (reg m .rdi) 4 3) {ret : BitVec 64}
    (hmt : Match (envE m f.toBitVec ret) e3W.S0 t) {u : MachineState} (hupc : u.pc = Host.addrOf (k + 77))
    (hursp : rspOf u.data = rspOf t + 8#64) (hsv : ∀ g, calleeSaved g = true → u.data.regs.get64 g = t.regs.get64 g)
    (hk : FrameKept m t u.data.dmem) (hdf : u.data.df = false)
    (hstk : ∀ q, scratchRet m (S + onceFrame) q → (u.data.dmem.get? q).isSome)
    (h5 : WordAt u.data.dmem (reg m .rdi) 4 5) {w : Nat} (hw : WordAt u.data.dmem (onceStateAt m) 4 w)
    (hsys : WordAt u.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat) {Sw : Nat}
    (hwake : FutexWakeSpec Sw) (hS : Sw ≤ S) (hal : (reg m .rdi).toNat % 4 = 0) :
    Eventually (step1 Host.exe) (Returned m w (scratch m (S + onceFrame)) u) u := by
  have hcb := callback hpre h3 hmt
  have hrsp : rspOf t = rspOf m - 112#64 := hcb.2.2.2
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hR' := hpre.1.1.1
  have hof : S + onceFrame = S + 112 := rfl
  have hfm : Mapped u.data.dmem (rspOf m - 112#64) 120 := fun i hi ↦ hstk _ (stack_in hpre.1 (inRange_add hi))
  have hwf := wake_wf hpre hfm h5.1 hsys.1 (sys := (Kraken.label! "syscall").toBitVec)
    (ret := (Host.addrOf (k + 87)).toBitVec)
  have hm2 := wake_match hpre hmt hrsp hursp hsv hk h5 hsys (Host.addrOf (k + 87)).toBitVec
  refine walk_then (st := u) hp wake_eq hwf ⟨rfl, trivial⟩ hupc hm2 ⟨fun q hq ↦ ?_, trivial⟩
  obtain ⟨hmq, -, hqpc⟩ := hq
  obtain ⟨rsp, rdi, rdx, rsi, -⟩ := wake_regs
  -- The state at `syscall`'s entry.
  have hqrsp : rspOf q.data = rspOf m - 112#64 := by
    show q.data.regs.get64 .rsp = _
    rw [hmq.regs .rsp _ rsp]
    show rspOf m - 112#64 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hqrsi : reg q.data .rsi = reg m .rdi := by
    show q.data.regs.get64 .rsi = _
    rw [hmq.regs .rsi _ rsi]
    exact (congrArg (reg m .rdi + ·) (show BitVec.ofInt 64 0 = 0#64 by decide)).trans (BitVec.add_zero _)
  have hqn : (rspOf q.data).toNat = (rspOf m).toNat - 112 := by rw [hqrsp, h112]
  have hkq : Kept u.data.dmem q.data.dmem := hmq.kept_ro hwf
  have hsq : SameOutside u.data.dmem q.data.dmem fun p ↦ InRange (rspOf m - 112#64) 8 p ∨ InRange (reg m .rdi) 4 p :=
    fun p hp' ↦ hmq.sameOutside_ro hwf p fun h ↦ hp' (wake_written hpre h)
  have hqdf : q.data.df = false := (hmq.df.trans hm2.df.symm).trans hdf
  have hscr : ∀ p, scratchRet q.data Sw p → scratchRet m (S + onceFrame) p := fun p hp' ↦ by
    rw [scratchRet_iff (by omega) (by omega), hqrsp] at hp'
    rw [scratchRet_iff hR' htop]
    omega
  have hscr' : ∀ p, scratch q.data Sw p → p.toNat < (rspOf m).toNat - 112 ∧
      scratch m (S + onceFrame) p := fun p hp' ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega), hqrsp] at hp'
    rw [ProverX64V3Clmul.KeccakGkr.scratch_iff hR']
    omega
  have hstq : StackOk q.data Sw := ⟨by omega, by omega, fun i hi ↦ hkq _ (hstk _ (hscr _ (inRange_add hi)))⟩
  refine callAt_leaf hqpc (Int64.ofBitVec_toBitVec _) hwake ⟨⟨hstq, ?_, ?_, ?_, ?_, fun i hi ↦ ?_⟩, (by call_rule hqdf)⟩
    fun s hspc hsrsp ⟨hns, hsdf⟩ ↦ ?_
  · show (q.data.regs.get64 .rdi).toNat = 202
    rw [hmq.regs .rdi _ rdi]
    rfl
  · show (q.data.regs.get64 .rdx).toNat = 129
    rw [hmq.regs .rdx _ rdx]
    rfl
  · rw [hqrsi]
    exact fun i hi ↦ hkq _ (h5.1 i hi)
  · rw [hqrsi]
    exact hal
  · rw [hqrsp, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact hkq _ (hfm _ (by omega))
  obtain ⟨hss, hssv⟩ := hns
  -- The frame above the return address's slot is as at the closure's return.
  have hframe : ∀ p : BitVec 64, (rspOf m).toNat - 104 ≤ p.toNat → p.toNat < (rspOf m).toNat + 8 →
      s.data.dmem.get? p = u.data.dmem.get? p := fun p h1 h2 ↦ by
    refine (hss p fun h ↦ ?_).trans (hsq p fun h ↦ ?_)
    · have := (hscr' p h).1
      omega
    · rcases h with h | h
      · rw [inRange_iff (by omega)] at h
        omega
      · exact (hpre.2.2.2.2.2.1 p h).2 ((scratchRet_iff hR' htop).mpr (by omega))
  have hat : ∀ j, 8 ≤ j → j < 120 → s.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 j) =
      u.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 j) := fun j h1 h2 ↦ by
    have hq : (rspOf m - 112#64 + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 112 + j := by
      rw [toNat_add_of_lt (by omega), h112]
    exact hframe _ (by omega) (by omega)
  have hku : Kept u.data.dmem s.data.dmem := fun p h ↦ hssv.2 p (hkq p h)
  have hpush : Pushed m s.data.dmem := fun i hi ↦ by
    have hu := hk.pushed hpre hmt hrsp i hi
    exact ⟨(hat _ (by omega) (by omega)).trans hu.1, (hat _ (by omega) (by omega)).trans hu.2.1,
      (hat _ (by omega) (by omega)).trans hu.2.2.1, (hat _ (by omega) (by omega)).trans hu.2.2.2.1,
      (hat _ (by omega) (by omega)).trans hu.2.2.2.2.1, (hat _ (by omega) (by omega)).trans hu.2.2.2.2.2⟩
  have hwfT : (envT m s.data).WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hku _ (hfm i hi), (stack_region hpre.1).2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hvars : (Sym.var 0).eval (envT m s.data) = reg m .rbx ∧ (Sym.var 1).eval (envT m s.data) = reg m .r12 ∧
      (Sym.var 2).eval (envT m s.data) = reg m .r13 ∧ (Sym.var 3).eval (envT m s.data) = reg m .r14 ∧
      (Sym.var 4).eval (envT m s.data) = reg m .r15 ∧ (Sym.var 5).eval (envT m s.data) = reg m .rbp :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmT : Match (envT m s.data) sTail s.data := by
    refine Pushed.match hpush (match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial) rfl hvars
    show rspOf s.data = (rspOf m - 112#64) + BitVec.ofInt 64 8
    rw [hsrsp, hqrsp, show BitVec.ofInt 64 8 = 8#64 by decide]
  refine walk_then (st := s) hp tail_eq hwfT.toWFRo ⟨trivial, trivial⟩ hspc hmT ⟨fun v hv ↦ .done _ ?_, trivial⟩
  obtain ⟨hmv, -, hvpc⟩ := hv
  obtain ⟨vsp, rbx, r12, r13, r14, r15, rbp, hmem⟩ := tail_regs
  have hsame : ∀ p, v.data.dmem.get? p = s.data.dmem.get? p := fun p ↦ hmv.sameOutside hwfT p fun ⟨x, hx, _⟩ ↦ by
    rw [hmem] at hx
    cases hx
  -- The word: the exchange's, which the wake and the epilogue leave.
  have hwq : WordAt q.data.dmem (reg m .rdi) 4 w := word_of_state hmq rfl rfl wake_word hw
  have hwoff : ∀ p, InRange (reg m .rdi) 4 p → ¬ scratch q.data Sw p := fun p h h' ↦
    (hpre.2.2.2.2.2.1 p h).2 (by
      have h2 := (hscr' p h').2
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff hR'] at h2
      exact (scratchRet_iff hR' htop).mpr (by omega))
  refine ⟨hvpc.trans (ret_of (env := envT m s.data) rfl (fun i hi ↦ ?_) hpre.1), ?_,
    saved_of_vars hmv ⟨rbx, r12, r13, r14, r15, rbp⟩ hvars, ((hmv.df.trans hmT.df.symm).trans hsdf).trans hdf.symm,
    fun p h ↦ by rw [hsame]; exact hku p h,
    hwq.of_agree fun i hi ↦ (hsame _).trans (hss _ (hwoff _ (inRange_add hi))), fun p hp' ↦ ?_⟩
  · have hq : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_of_lt (by omega)
    exact (hframe _ (by omega) (by omega)).trans (hk.ret hpre hcb hi)
  · show v.data.regs.get64 .rsp = _
    rw [hmv.regs .rsp _ vsp]
    show rspOf m - 112#64 + BitVec.ofInt 64 120 = _
    bv_omega
  · refine (hsame p).trans ((hss p fun h ↦ hp' (.inr (hscr' p h).2)).trans (hsq p fun h ↦ hp' ?_))
    rcases h with h | h
    · refine .inr ((ProverX64V3Clmul.KeccakGkr.scratch_iff hR').mpr ?_)
      rw [inRange_iff (by omega)] at h
      omega
    · exact .inl h

/-- **The publication, no caller waiting**: from a state with `OnceEndIn` in the open call `o` and the word `1`, the
pinned code gets to a state of the move's post. It asks that the call's stack is mapped. -/
theorem end_lone (hp : NativeRustcX64.Placed OnceCall.code k) {o : OnceRun} (ho : Opened k rt o)
    {Rd Wr : BitVec 64 → Prop} {st : MachineState} {post : MachineState → Prop} (h : OnceEndIn Rd Wr o st post)
    (hstk : ∀ q, scratchRet o.m (o.S + onceFrame) q → (st.data.dmem.get? q).isSome)
    (h1 : WordAt st.data.dmem (reg o.m .rdi) 4 1) : Eventually (step1 Host.exe) post st := by
  obtain ⟨σ, f, hpre, h3, hmt, hra⟩ := ho
  obtain ⟨hpc, hrsp2, hsv, hdf, hfr, -, -, -, hpost⟩ := h
  have hcb := callback hpre h3 hmt
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hw : WordAt st.data.dmem (onceStateAt o.m) 4 0 := hcb.2.2.1.of_agree fun i hi ↦ hfr _ (by
    have hst : (onceStateAt o.m).toNat = (rspOf o.m).toNat - 72 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := rspOf o.m) (S := 72) (by omega)
    have hd : (rspOf o.m - rspOf o.m1).toNat = 112 := by rw [hcb.2.2.2]; bv_omega
    rw [hd, hcb.2.2.2, inRange_iff (by omega), toNat_add_of_lt (by omega)]
    omega)
  refine Eventually.mono (back_run hp hpre h3 hmt (hpc.trans hra) hrsp2 hsv (fun p h _ ↦ hfr p h)
    (fun i hi ↦ hstk _ (stack_in hpre.1 (inRange_add hi))) h1 hw) fun v hv ↦ ?_
  have hs : SameOutside st.data.dmem v.data.dmem fun p ↦
      InRange (reg o.m .rdi) 4 p ∨ scratch o.m (o.S + onceFrame) p := fun p h ↦ hv.same p fun h' ↦
    h (h'.imp_right fun h ↦ (frame_scratch hpre.1 h).1)
  exact hpost v hv.pc hv.rsp hv.saved (hv.df.trans hdf) hv.kept
    (HoleKept.of_sameOutside hs fun p h ↦ h.elim h1.1.isSome_of_inRange fun h ↦ hstk p (ret_of_scratch h)) hv.word hs

/-- **The publication**: from a state with `OnceEndIn` in the open call `o`, the pinned code gets to a state of the
move's post. Besides the move it asks what the code needs when a caller waits: the call's stack mapped (`Conf.Good` has
it of a footprint, and `OnceEndIn` has the stack in the claim's), the GOT slot of `syscall` with its value (no claim
writes a slot, `Disp.Fixed`), and the futex wake's contract at a budget `Sw` within the closure's stack. -/
theorem end_run (hp : NativeRustcX64.Placed OnceCall.code k) {o : OnceRun} (ho : Opened k rt o)
    {Rd Wr : BitVec 64 → Prop} {st : MachineState} {post : MachineState → Prop} (h : OnceEndIn Rd Wr o st post)
    (hstk : ∀ q, scratchRet o.m (o.S + onceFrame) q → (st.data.dmem.get? q).isSome)
    (hsys : WordAt st.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat) {Sw : Nat}
    (hwake : FutexWakeSpec Sw) (hS : Sw ≤ o.S) (hal : (reg o.m .rdi).toNat % 4 = 0) : Eventually (step1 Host.exe) post st := by
  obtain ⟨σ, f, hpre, h3, hmt, hra⟩ := id ho
  obtain ⟨hpc, hrsp2, hsv, hdf, hfr, hrun, -, -, hpost⟩ := id h
  have hcb := callback hpre h3 hmt
  have hk : FrameKept o.m o.m1 st.data.dmem := fun p h _ ↦ hfr p h
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  -- The closure left the state's word `0`.
  have hw : WordAt st.data.dmem (onceStateAt o.m) 4 0 := hcb.2.2.1.of_agree fun i hi ↦ hfr _ (by
    have hst : (onceStateAt o.m).toNat = (rspOf o.m).toNat - 72 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := rspOf o.m) (S := 72) (by omega)
    have hd : (rspOf o.m - rspOf o.m1).toNat = 112 := by rw [hcb.2.2.2]; bv_omega
    rw [hd, hcb.2.2.2, inRange_iff (by omega), toNat_add_of_lt (by omega)]
    omega)
  have hret : ∀ v, Returned o.m 0 (scratch o.m (o.S + onceFrame)) st v → post v := fun v hv ↦
    hpost v hv.pc hv.rsp hv.saved (hv.df.trans hdf) hv.kept
      (HoleKept.of_sameOutside hv.same fun p h ↦ h.elim (hrun.elim (·.1) (·.1)).isSome_of_inRange fun h ↦ hstk p (by
        rw [ProverX64V3Clmul.KeccakGkr.scratch_iff hpre.1.1.1] at h
        exact (scratchRet_iff hpre.1.1.1 htop).mpr (by omega))) hv.word hv.same
  rcases hrun with h1 | h5
  · exact end_lone hp ho h hstk h1
  · exact Eventually.mono (wake_run hp hpre h3 hmt (hpc.trans hra) hrsp2 hsv hk hdf hstk h5 hw hsys hwake hS hal) hret

end

#guard_axioms begin_run
#guard_axioms done_run
#guard_axioms end_lone
#guard_axioms end_run

end ProverAsm.Runtime.OnceWalk
