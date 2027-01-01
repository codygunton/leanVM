module

public import ProverX64V3Clmul.Ntt.Replicate.FnInline
public import ProverX64V3Clmul.Mle.FillTab.PoolLock
import ProverAsm.Heavy

/-!
# `replicate`'s pool path: the dispatch lock and the job's words (x86-64)

From `POOL`'s test (directive 68, `AtGo`) with two tasks and two threads (`pool_lock`): `POOL` initialized, the dispatch
lock taken, no
panic, the lock not poisoned, the job's words written (the environment `fb + 48`, the vtable, the tasks), the counters
`0`; to the store
that opens the dispatch (95, `AtOpen`). `Pub` is what the pool's path keeps of memory from there to `drain`'s call:
`Pub.view` carries it to the sequential view of that call.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of)
open ProverAsm.Commit.X64.Absorb (and_self_apply)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_apply shl_apply eq_apply wordAt_of_bytesAt apart_of_not_inRange
  apart_symm)
open ProverX64V3Clmul.Mle.FillTab (region_byte wordAt_of_bytesAt_n)

@[expose] public section

section
variable [Kraken.Labels]

/-- **Memory on the pool's path**, with the runtime at `σ1`: the run's invariant; the frame, `IN_TASK`'s address at `fb
+ 24`; the window
as at the entry; the `Pool` the entry's but at the publication's offsets, the workers' array the entry's; the job's
words (the environment `fb + 48`, the vtable, the tasks), the counters `0`, the dispatch lock taken. -/
structure Pub (rt : Runtime) (X : RX) (σ1 : RtState) (d : DataMem) : Prop where
  inv : RInv rt X σ1 X.sc.lines d
  frame : FrameAt X d
  itSlot : KeccakF.WordAt d (X.fb + BitVec.ofNat 64 24) X.it
  win : ∀ q, InRange X.w X.winB q → d.get? q = X.m0.dmem.get? q
  pool : ∀ j < poolBytes, ¬ PubOff j → d.get? (X.pool + BitVec.ofNat 64 j) = X.m0.dmem.get? (X.pool + BitVec.ofNat 64 j)
  arr : ∀ q, InRange X.wp (workerBytes * X.T) q → d.get? q = X.m0.dmem.get? q
  data : WordAt d (X.pool + BitVec.ofNat 64 poolJob) 8 X.env.toNat
  vt : WordAt d (X.pool + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf replicateVtableLabel).toNat
  tasks : WordAt d (X.pool + BitVec.ofNat 64 (poolJob + 16)) 8 (ntask X.cap)
  counter : WordAt d (X.pool + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt d (X.pool + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt d (X.pool + BitVec.ofNat 64 poolDispatchLock) 4 1

end

section
variable [Host]

/-- **At the store that opens the dispatch** (95): RSP `fb + 8`, R14 the `Pool`, RBP the "was panicking" flag `0`;
memory `Pub`, `Pool::entry` still closed. -/
structure AtOpen (k : Nat) (rt : Runtime) (X : RX) (σ1 : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 95)
  rsp : rspOf st.data = X.fb + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = X.pool
  rbp : reg st.data .rbp = BitVec.ofNat 64 0
  mem : Pub rt X σ1 st.data.dmem
  shut : ∃ v, entryClosed ≤ v ∧ WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolEntry) 8 v

end

end

/-! ## The pool's memory along the run -/

public section

variable [Kraken.Labels] {rt : Runtime} {X : RX}

/-- The bytes that a ready pool fixes are the entry's along the run. -/
theorem RInv.fixed {σc : RtState} {lc : Nat → BitVec 64 × Nat} {d : DataMem} (h : X.Pre rt)
    (hi : RInv rt X σc lc d) {q : BitVec 64} (hq : PoolFixed X.T X.wp X.cell q) : d.get? q = X.m0.dmem.get? q :=
  hi.same q (h.fixed_not_chg hq)

/-- **The pool between two dispatches, along the run** where the pool's memory is the entry's. -/
theorem RInv.poolAt {σc : RtState} {lc : Nat → BitVec 64 × Nat} {d : DataMem} (h : X.Pre rt)
    (hi : RInv rt X σc lc d) (hT : 2 ≤ X.T)
        (hpm : ∀ q, PoolMem X.pool X.wp X.T X.m0.dmem q → d.get? q = X.m0.dmem.get? q) :
    PoolAt X.pool X.wp X.T d :=
  ProverAsm.Runtime.PoolAt.of_agree hT (h.poolAt hT) fun q hq _ ↦
    hq.elim (hpm q) fun hq ↦ hi.fixed h (hq.imp (fun hq ↦ .inr (.inl hq)) .inl)

/-- The frame is apart from the bytes a dispatch reads. -/
theorem fb_apart_reads (h : X.Pre rt) (hS : 176 ≤ X.S) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hr : ∀ i < n, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (a + BitVec.ofNat 64 i)) : Apart X.fb 184 a n := by
  obtain ⟨-, -, -, -, hFnw⟩ := h.geo hS
  exact ProverX64V3Clmul.Mle.EqTabSer.apart_of_out (by decide) hn hFnw fun j hj hin ↦
    (h.reads (hr j hj)).1 (h.fb_scratchRet hS hin)

omit [Kraken.Labels] in
/-- The frame's bytes `FrameAt` reads are the frame's. -/
theorem frameBytes_fb (hFnw : NoWrap X.fb 184) {q : BitVec 64} (hq : FrameBytes X q) : InRange X.fb 184 q := by
  unfold NoWrap at hFnw
  have := frameBytes_toNat hFnw hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff hFnw]
  omega

/-- A byte of the frame is no byte a dispatch reads. -/
theorem fb_not_reads (h : X.Pre rt) (hS : 176 ≤ X.S) {q : BitVec 64} (hq : InRange X.fb 184 q) :
    ¬ DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q := fun hr ↦ (h.reads hr).1 (h.fb_scratchRet hS hq)

end

/-! ## The lock -/

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

omit [Host] in
/-- A word of the `Pool` lies in it. -/
theorem word_pool {p q : BitVec 64} {o : Nat} (ho : o + 8 ≤ poolBytes) (hq : InRange (p + BitVec.ofNat 64 o) 8 q) :
    InRange p poolBytes q := BarFix.sub hq ho (by decide)

omit [Host] in
/-- A byte of the `Pool` outside one of its words. -/
theorem not_word {p : BitVec 64} (hnw : NoWrap p poolBytes) {i o : Nat} (hi : i < poolBytes) (ho : o + 8 ≤ poolBytes)
    (h : i < o ∨ o + 8 ≤ i) : ¬ InRange (p + BitVec.ofNat 64 o) 8 (p + BitVec.ofNat 64 i) := fun hin ↦ by
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi ho
  unfold InRange at hin
  bv_omega

omit [Host] in
/-- **`Pub` at the sequential view of `drain`'s call**: the window writes the generation and `Pool::entry`, the view the
call's return slot. -/
theorem Pub.view [Kraken.Labels] (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) {σ1 : RtState} {d d' : DataMem}
    (hP : Pub rt X σ1 d) (hk : Kept d d')
    (hs : SameOutside d d' fun q ↦ InRange X.fb 8 q ∨ InRange X.pool 8 q ∨ InRange (X.pool + BitVec.ofNat 64 256) 8 q) :
    Pub rt X σ1 d' := by
  obtain ⟨-, -, -, -, hFnw⟩ := h.geo hS
  have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.bytes (h.poolAt hT)).2
  have hG : ∀ q, InRange X.pool 8 q ∨ InRange (X.pool + BitVec.ofNat 64 256) 8 q → InRange X.pool poolBytes q :=
      fun q hq ↦
    hq.elim (fun hq ↦ word_pool (o := 0) (by decide) (by simpa using hq)) (word_pool (by decide))
  have hr : ∀ q, InRange X.fb 8 q → InRange X.fb 176 q := fun q hq ↦ by unfold InRange at hq ⊢; omega
  have hsc : ∀ q, InRange X.fb 8 q → scratchRet X.m0 X.S q := fun q hq ↦
    Trace.scratchRet_of_scratch (h.fb_scratch hS (hr q hq))
  -- A byte that is none of the stack's or the `Pool`'s is kept, and one of the frame above `fb + 8`.
  have hoff : ∀ q, ¬ scratchRet X.m0 X.S q → ¬ InRange X.pool poolBytes q → d'.get? q = d.get? q := fun q h1 h2 ↦
    hs q fun hq ↦ hq.elim (fun hq ↦ h1 (hsc q hq)) fun hq ↦ h2 (hG q hq)
  have hfr : ∀ q, InRange X.fb 184 q → X.fb.toNat + 8 ≤ q.toNat → d'.get? q = d.get? q :=
      fun q hq hle ↦ hs q fun hx ↦ by
    rcases hx with hx | hx
    · unfold NoWrap at hFnw
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hx
      omega
    · exact fb_not_reads h hS hq (.inl ⟨hT, .inl (hG q hx)⟩)
  have hpb : ∀ i < poolBytes, 8 ≤ i → (i < 256 ∨ 264 ≤ i) →
      d'.get? (X.pool + BitVec.ofNat 64 i) = d.get? (X.pool + BitVec.ofNat 64 i) := fun i hi h8 he ↦ hs _ fun hq ↦ by
    have hin : InRange X.pool poolBytes (X.pool + BitVec.ofNat 64 i) := inRange_add_lt hi
    rcases hq with hq | hq | hq
    · exact (h.reads (.inl ⟨hT, .inl hin⟩)).1 (hsc _ hq)
    · exact not_word (o := 0) hpnw hi (by decide) (.inr h8) (by simpa using hq)
    · exact not_word hpnw hi (by decide) he hq
  have hW : ∀ {o m v : Nat}, 8 ≤ o ∧ o + m ≤ poolBytes ∧ (o + m ≤ 256 ∨ 264 ≤ o) → WordAt d
      (X.pool + BitVec.ofNat 64 o) m v →
      WordAt d' (X.pool + BitVec.ofNat 64 o) m v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_off]
    exact hpb _ (by omega) (by omega) (by omega)
  unfold NoWrap at hFnw
  refine ⟨hP.inv.writes h hk fun q hq ↦ hs q fun hx ↦ hq ?_, hP.frame.of_agree fun q hq ↦
      hfr q (frameBytes_fb hFnw hq) (by have := frameBytes_toNat hFnw hq; omega), fun j hj ↦ ?_, fun q hq ↦ ?_,
          fun j hj hn ↦ ?_,
    fun q hq ↦ ?_, hW (by decide) hP.data, hW (by decide) hP.vt, hW (by decide) hP.tasks, hW (by decide) hP.counter,
    hW (by decide) hP.exited, hW (by decide) hP.lock⟩
  · exact hx.elim (fun hx ↦ .inl (h.fb_scratch hS (hr q hx))) fun hx ↦ .inr (.inr (.inr ⟨hT, hG q hx⟩))
  · refine bytesAt_fb (fun i hi ↦ ?_) hP.itSlot j hj
    have hi8 : i < 8 := by simpa using hi
    exact hfr _ (inRange_add_lt (by omega)) (by rw [toNat_add (by omega)]; omega)
  · exact (hoff q (h.region_byte RX.Pre.win_mem hq).1 fun hin ↦
      (h.reads (.inl ⟨hT, .inl hin⟩)).2.2.2 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩).trans (hP.win q hq)
  · unfold PubOff at hn
    exact (hpb j hj (by omega) (by omega)).trans (hP.pool j hj hn)
  · exact (hoff q (h.reads (.inl ⟨hT, .inr (.inl hq)⟩)).1 fun hin ↦ not_inRange_of_apart (h.poolPre hT).workers hpnw
      (ProverX64V3Clmul.Runtime.PoolAt.array (h.poolAt hT)).2 hq hin).trans (hP.arr q hq)

/-- **The dispatch lock and the job's words**: from `POOL`'s test with two tasks and two threads, to the store that
opens the dispatch. -/
theorem pool_lock (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) {σ1 : RtState}
    {st : MachineState} (hA : AtGo 68 k rt X σ1 st) :
    Eventually (step1 Host.exe) (AtOpen k rt X σ1) st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  set d := st.data.dmem with hd
  have hpm : ∀ q, PoolMem X.pool X.wp X.T X.m0.dmem q → d.get? q = X.m0.dmem.get? q :=
    fun q hq ↦ hA.pool q ⟨hT, hq⟩
  have hpa : PoolAt X.pool X.wp X.T d := hA.inv.poolAt h hT hpm
  have PP := h.poolPre hT
  have hPS : ∀ i < poolStaticBytes, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem
      (addrOf poolLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inl (inRange_add_lt hi)))
  have hGS : ∀ i < 8, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem
      (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inr (.inr (inRange_add_lt hi))))
  have hPm : ∀ i < poolBytes, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (X.pool + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inl ⟨hT, .inl (inRange_add_lt hi)⟩
  have hgnw : NoWrap (addrOf globalPanicCountLabel) 8 := by rw [← panicCountAddr_eq]; exact h.panicFree.1.1
  let env : Env := { Env.ofMachine st.data [(X.fb, 184), (addrOf poolLabel, poolStaticBytes),
    (addrOf globalPanicCountLabel, 8), (X.pool, poolBytes)] with roRegions := [1, 2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hA.inv.fbMapped h hS, hFnw⟩,
      ⟨ProverX64V3Clmul.Runtime.PoolAt.staticMapped hpa, h.shared.2.2.1⟩,
      ⟨hpa.2.2.2.2.2.2.2.2.2.2.2.2.1, hgnw⟩,
      ⟨(ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).1, (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne e1 e2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp e1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp e2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 := fb_apart_reads h hS (by decide) hPS
    have h02 := fb_apart_reads h hS (by decide) hGS
    have h03 := fb_apart_reads h hS (by decide) hPm
    have h31 : Apart X.pool poolBytes (addrOf poolLabel) poolStaticBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (PP.statics _ ⟨hT, .inl hin⟩).1
        (.inr (.inl (inRange_add_lt hi)))
    have h32 : Apart X.pool poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (PP.statics _ ⟨hT, .inl hin⟩).2 (inRange_add_lt hi)
    rcases hr03 with rfl | rfl <;> cases e1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases e2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases e2
      · exact apart_symm h03
      · exact h31
      · exact h32
  have hLp : env.load 1 0 8 = X.pool := by
    rw [eval_load (v := X.pool.toNat) (by
      show WordAt d (addrOf poolLabel + BitVec.ofNat 64 0) 8 X.pool.toNat
      rw [BitVec.add_zero]; exact hpa.1), Trace.ofNat_toNat']
  have hm0 : Match env lockS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = X.fb + BitVec.ofInt 64 8
      exact hA.rsp
    · show env.load 1 0 8 = X.pool + BitVec.ofInt 64 0
      rw [hLp, Trace.add_ofInt_zero]
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 := eval_load hpa.2.1
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by
      show WordAt d (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
      rw [BitVec.add_zero]; exact ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa)
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (ProverX64V3Clmul.Runtime.PoolAt.lock hpa)
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 := eval_load (ProverX64V3Clmul.Runtime.PoolAt.poison hpa)
  have c_once : ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 1 8 4) (.load 1 8 4)) (.lit 0)).not).eval env =
      false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4))
      (BitVec.ofNat 64 0)) = false
    rw [hLonce]; decide
  have c_lock : (SBool.cmp .eq .W32 (.lit 0) (.load 3 536 4)).eval env = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 3 536 4) = true
    rw [hLlock]; decide
  have c_panic : ((SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
      (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpanic]; decide
  have c_poison : ((SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 3 540 1))
      (.un (.zext .W8) .W32 (.load 3 540 1))) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpoison]; decide
  refine walk_then hp wLock hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    hA.pc hm0 ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_once] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_panic] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_poison] at hc1; cases hc1
  · rintro st' ⟨hm', -, hpc'⟩
    obtain ⟨hsp, h14, hbp, hwi⟩ := lockFacts
    have hb3 : env.regions[3]? = some (X.pool, poolBytes) := rfl
    obtain ⟨hpw, w512, w520, w528, w128, w384, w536⟩ := lockWrites
    set d' := st'.data.dmem with hd'
    -- Off the `Pool` memory is as before; in the `Pool`, but at the publication's offsets.
    have hoff : ∀ q, ¬ InRange X.pool poolBytes q → d'.get? q = d.get? q := fun q hq ↦
      Trace.get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb3] at hb; cases hb; exact hq hin
    have hpool : ∀ j < poolBytes, ¬ PubOff j →
        d'.get? (X.pool + BitVec.ofNat 64 j) = d.get? (X.pool + BitVec.ofNat 64 j) := fun j hj hn ↦
      region_byte hm' hb3 hj (keepsOff_none hpw hj (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        unfold PubOff at hn
        rintro ab (rfl | rfl | rfl) <;> simp only <;> omega))
    have hk : Kept d d' := hm'.kept_ro hwf
    have hsame : SameOutside d d' fun q ↦ InRange X.pool poolBytes q := fun q hq ↦ hoff q hq
    have hinv : RInv rt X σ1 X.sc.lines d' :=
      hA.inv.writes h hk fun q hq ↦ hoff q fun hin ↦ hq (.inr (.inr (.inr ⟨hT, hin⟩)))
    have hnfb : ∀ q, InRange X.fb 184 q → ¬ InRange X.pool poolBytes q := fun q hq hin ↦
      fb_not_reads h hS hq (.inl ⟨hT, .inl hin⟩)
    have hw8 : ∀ {o : Nat} {v : Sym}, o + 8 ≤ poolBytes → wroteAt 3 o 8 v wLock.S3.mem = true →
        WordAt d' (X.pool + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
      fun ho hw ↦ wordAt_of_bytesAt (hm'.bytesAt_write hb3 ho (wroteAt_get hw))
    have htn := (ntask_lt h).1
    have hshut : ∃ v, entryClosed ≤ v ∧ WordAt d' (X.pool + BitVec.ofNat 64 poolEntry) 8 v := by
      obtain ⟨v, hv, hw⟩ := PP.closed
      refine ⟨v, hv, hw.of_agree fun i hi ↦ ?_⟩
      rw [add_off]
      refine (region_byte hm' hb3 (by unfold poolEntry poolBytes; omega)
          (keepsOff_none hpw (by unfold poolEntry; omega) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        unfold poolEntry
        rintro ab (rfl | rfl | rfl) <;> simp only <;> omega))).trans (hpm _ ⟨hT, .inl (inRange_add_lt ?_)⟩)
      unfold poolEntry poolBytes
      omega
    refine .done _ ⟨hpc', (hm'.regs .rsp _ hsp).trans (by show X.fb + BitVec.ofInt 64 8 = _; rfl),
      hm'.df.trans hA.df, (hm'.regs .r14 _ h14).trans hLp, hm'.regs .rbp _ hbp, ⟨hinv,
      hA.frame.of_agree fun q hq ↦ hoff q (hnfb q ?_), fun j hj ↦ ?_, fun q hq ↦ ?_, fun j hj hn ↦ ?_, fun q hq ↦ ?_,
      hw8 (o := 512) (v := .ptr 0 48) (by decide) w512, hw8 (o := 520) (by decide) w520, ?_,
      hw8 (o := 128) (v := .lit 0) (by decide) w128, hw8 (o := 384) (v := .lit 0) (by decide) w384,
      wordAt_of_bytesAt_n (x := BitVec.ofNat 64 1) (n := 4)
        (hm'.bytesAt_write hb3 (o := 536) (v := .lit 1) (by decide) (wroteAt_get w536)) (by decide)⟩, hshut⟩
    · exact frameBytes_fb hFnw hq
    · refine bytesAt_fb (fun i hi ↦ ?_) hA.itSlot j hj
      have hi8 : i < 8 := by simpa using hi
      exact hoff _ (hnfb _ (inRange_add_lt (by omega)))
    · exact (hoff q fun hin ↦ (h.reads (.inl ⟨hT, .inl hin⟩)).2.2.2
        ⟨_, List.mem_append_right _ RX.Pre.win_mem, hq⟩).trans (hA.win q hq)
    · exact (hpool j hj hn).trans (hpm _ ⟨hT, .inl (inRange_add_lt hj)⟩)
    · exact (hoff q fun hin ↦ not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2
          (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2 hq hin).trans (hpm q ⟨hT, .inr (.inl hq)⟩)
    · have := hw8 (o := 528) (v := .reg .r15) (by decide) w528
      rwa [show (Sym.reg .r15).eval env = BitVec.ofNat 64 (ntask X.cap) from hA.r15, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt htn] at this
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1; cases hc1

end

#guard_axioms pool_lock

end ProverX64V3Clmul.Ntt.ReplicateFn
