module

public import ProverX64V3Clmul.Ntt.ReplicateFn.Inline

/-!
# `replicate`'s pool path: the dispatch lock and the job's words (x86-64)

From `POOL`'s test (directive 68, `AtGo`) with two tasks and two threads (`pool_open`): `POOL` initialized, the dispatch lock taken, no panic, the lock not poisoned,
the job's words written (the environment `fb + 48`, the vtable, the tasks), the counter and `Pool::exited` `0`; to the instruction that opens `Pool::entry` (95, `AtOpen`).
From there on other threads run claims: `Open` and `Pool`.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of)
open ProverAsm.Commit.X64.Absorb (and_self_apply)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_apply shl_apply eq_apply wordAt_of_bytesAt apart_of_not_inRange
  apart_symm)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

section
variable [Host]

/-- **At the opening of the dispatch** (directive 95): RSP `fb + 8`, R14 the `Pool`, RBP the "was panicking" flag `0`; the run's invariant with the
runtime at `σ1`; the frame, `IN_TASK`'s address at `fb + 24`; the window as at the entry; the `Pool` the entry's but at the publication's offsets, `Pool::entry`
still closed, the workers' array the entry's; the job's words (the environment `fb + 48`, the vtable, the tasks), the counter and `Pool::exited` `0`, the
dispatch lock taken. -/
structure AtOpen (k : Nat) (rt : Runtime) (X : RX) (σ1 : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 95)
  rsp : rspOf st.data = X.fb + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = X.pool
  rbp : reg st.data .rbp = BitVec.ofNat 64 0
  inv : RInv rt X σ1 X.sc.lines st.data.dmem
  frame : FrameAt X st.data.dmem
  itSlot : KeccakF.WordAt st.data.dmem (X.fb + BitVec.ofNat 64 24) X.it
  win : ∀ q, InRange X.w X.winB q → st.data.dmem.get? q = X.m0.dmem.get? q
  pool : ∀ j < poolBytes, ¬ PubOff j →
    st.data.dmem.get? (X.pool + BitVec.ofNat 64 j) = X.m0.dmem.get? (X.pool + BitVec.ofNat 64 j)
  arr : ∀ q, InRange X.wp (workerBytes * X.T) q → st.data.dmem.get? q = X.m0.dmem.get? q
  data : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolJob) 8 X.env.toNat
  vt : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf replicateVtableLabel).toNat
  tasks : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 (poolJob + 16)) 8 (ntask X.cap)
  counter : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolCounter) 8 0
  shut : ∃ v, entryClosed ≤ v ∧ WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolEntry) 8 v
  exited : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt st.data.dmem (X.pool + BitVec.ofNat 64 poolDispatchLock) 4 1

end

end

/-! ## A walk's bytes -/

public section

/-- A byte of a walk's region that no write covers is as before. -/
theorem region_byte [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    {r : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {i : Nat} (hi : i < sz)
    (hn : findWrite r i S'.mem = none) : d'.dmem.get? (b + BitVec.ofNat 64 i) = env.mem0.get? (b + BitVec.ofNat 64 i) := by
  have := hm.mem r b sz hb i hi
  unfold memByte at this
  rw [hn] at this
  exact this

/-- A write of `n` bytes of a value below `256 ^ n` leaves the word. -/
theorem wordAt_of_bytesAt_n {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range n).map (Sym.byteOf x))) (hx : x.toNat < 256 ^ n) :
    WordAt d a n x.toNat := by
  refine wordAt_of_digits hx fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

end

/-! ## The pool's memory along the run -/

public section

variable [Kraken.Labels] {rt : Runtime} {X : RX}

/-- A byte a dispatch reads off the pool's memory is the entry's along the run. -/
theorem RInv.reads {σc : RtState} {lc : Nat → BitVec 64 × Nat} {d : DataMem} (h : X.Pre rt)
    (hi : RInv rt X σc lc d) {q : BitVec 64} (hq : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q)
    (hnp : ¬ PoolMem X.pool X.wp X.T X.m0.dmem q) (hm : (X.m0.dmem.get? q).isSome) : d.get? q = X.m0.dmem.get? q :=
  hi.same q (h.reads_not_chg hq hnp hm)

/-- A word a dispatch reads off the pool's memory is the entry's along the run. -/
theorem RInv.readsW {σc : RtState} {lc : Nat → BitVec 64 × Nat} {d : DataMem} (h : X.Pre rt)
    (hi : RInv rt X σc lc d) {a : BitVec 64} {n v : Nat}
    (hr : ∀ i < n, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (a + BitVec.ofNat 64 i) ∧
      ¬ PoolMem X.pool X.wp X.T X.m0.dmem (a + BitVec.ofNat 64 i)) (hw : WordAt X.m0.dmem a n v) :
    WordAt d a n v :=
  hw.of_agree fun i hi' ↦ hi.reads h (hr i hi').1 (hr i hi').2 (hw.1 i hi')

omit [Kraken.Labels] in
theorem inRange_add_of {a : BitVec 64} {N i : Nat} (hi : i < N) : InRange a N (a + BitVec.ofNat 64 i) :=
  inRange_add_lt hi

/-- **The pool between two dispatches, along the run** where the pool's memory is the entry's. -/
theorem RInv.poolAt {σc : RtState} {lc : Nat → BitVec 64 × Nat} {d : DataMem} (h : X.Pre rt)
    (hi : RInv rt X σc lc d) (hT : 2 ≤ X.T) (hpm : ∀ q, PoolMem X.pool X.wp X.T X.m0.dmem q → d.get? q = X.m0.dmem.get? q) :
    PoolAt X.pool X.wp X.T d :=
  ProverAsm.Runtime.PoolAt.of_agree hT (h.poolAt hT) fun q hq hm ↦ by
    by_cases hp : PoolMem X.pool X.wp X.T X.m0.dmem q
    · exact hpm q hp
    · refine hi.reads h ?_ hp hm
      rcases hq with hq | hq | hq
      · exact absurd hq hp
      · exact .inr (.inr (.inl (by unfold poolStaticBytes; exact hq)))
      · exact .inr (.inr (.inr (.inr hq)))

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

/-- `IN_TASK` is no byte of the `Pool`. -/
theorem it_not_pool (h : X.Pre rt) (hT : 2 ≤ X.T) : ¬ InRange X.pool poolBytes X.it := fun hin ↦
  (h.poolPre hT).itApart ⟨hT, .inl hin⟩

/-- A byte of the frame is no byte a dispatch reads. -/
theorem fb_not_reads (h : X.Pre rt) (hS : 176 ≤ X.S) {q : BitVec 64} (hq : InRange X.fb 184 q) :
    ¬ DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q := fun hr ↦ (h.reads hr).1 (h.fb_scratchRet hS hq)

end

/-! ## The lock -/

public section

variable [Host] {k : Nat} {rt : Runtime} {X : RX}

/-- **The dispatch lock and the job's words**: from `POOL`'s test with two tasks and two threads, to the opening. -/
theorem pool_open (hp : Placed code k) (h : X.Pre rt) (hS : 176 ≤ X.S) (hT : 2 ≤ X.T) {σ1 : RtState}
    {st : MachineState} (hA : AtGo 68 k rt X σ1 st) :
    Eventually (step1 Host.exe) (AtOpen k rt X σ1) st := by
  obtain ⟨hfb, h1, h2, hFmap, hFnw⟩ := h.geo hS
  set d := st.data.dmem with hd
  have hpm : ∀ q, PoolMem X.pool X.wp X.T X.m0.dmem q → d.get? q = X.m0.dmem.get? q :=
    fun q hq ↦ hA.pool q ⟨hT, hq⟩
  have hpa : PoolAt X.pool X.wp X.T d := hA.inv.poolAt h hT hpm
  have PP := h.poolPre hT
  have hPS : ∀ i < poolStaticBytes, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (addrOf poolLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inl (inRange_add_lt hi)))
  have hGS : ∀ i < 8, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inr (.inr (inRange_add_lt hi))))
  have hPm : ∀ i < poolBytes, DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (X.pool + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inl ⟨hT, .inl (inRange_add_lt hi)⟩
  have hgnw : NoWrap (addrOf globalPanicCountLabel) 8 := by rw [← panicCountAddr_eq]; exact h.panicFree.1.1
  let env : Env := { Env.ofMachine st.data [(X.fb, 184), (addrOf poolLabel, poolStaticBytes),
    (addrOf globalPanicCountLabel, 8), (X.pool, poolBytes)] with roRegions := [1, 2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨NativeRustcX64.Mapped.of_kept hFmap hA.inv.kept, hFnw⟩,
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
  refine walk_then hp wOpen hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    hA.pc hm0 ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_once] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_panic] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_poison] at hc1; cases hc1
  · rintro st' ⟨hm', -, hpc'⟩
    obtain ⟨hsp, h14, hbp, hwi⟩ := openFacts
    have hb3 : env.regions[3]? = some (X.pool, poolBytes) := rfl
    obtain ⟨hpw, w512, w520, w528, w128, w384, w536⟩ := openWrites
    set d' := st'.data.dmem with hd'
    -- Off the `Pool` memory is as before; in the `Pool`, but at the publication's offsets.
    have hoff : ∀ q, ¬ InRange X.pool poolBytes q → d'.get? q = d.get? q := fun q hq ↦
      Trace.get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb3] at hb; cases hb; exact hq hin
    have hpool' : ∀ j < poolBytes, ¬ ((128 ≤ j ∧ j < 136) ∨ (384 ≤ j ∧ j < 392) ∨ (512 ≤ j ∧ j < 540)) →
        d'.get? (X.pool + BitVec.ofNat 64 j) = d.get? (X.pool + BitVec.ofNat 64 j) := fun j hj hn ↦
      region_byte hm' hb3 hj (keepsOff_none hpw hj (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab (rfl | rfl | rfl) <;> simp only <;> omega))
    have hpool : ∀ j < poolBytes, ¬ PubOff j →
        d'.get? (X.pool + BitVec.ofNat 64 j) = d.get? (X.pool + BitVec.ofNat 64 j) := fun j hj hn ↦
      hpool' j hj (by unfold PubOff at hn; omega)
    have hk : Kept d d' := hm'.kept_ro hwf
    have hsame : SameOutside d d' fun q ↦ InRange X.pool poolBytes q := fun q hq ↦ hoff q hq
    have hinv : RInv rt X σ1 X.sc.lines d' :=
      hA.inv.writes h hk fun q hq ↦ hoff q fun hin ↦ hq (.inr (.inr (.inr ⟨hT, .inl ⟨hT, .inl hin⟩⟩)))
    have hnfb : ∀ q, InRange X.fb 184 q → ¬ InRange X.pool poolBytes q := fun q hq hin ↦
      fb_not_reads h hS hq (.inl ⟨hT, .inl hin⟩)
    have hw8 : ∀ {o : Nat} {v : Sym}, o + 8 ≤ poolBytes → wroteAt 3 o 8 v wOpen.S3.mem = true →
        WordAt d' (X.pool + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
      fun ho hw ↦ wordAt_of_bytesAt (hm'.bytesAt_write hb3 ho (wroteAt_get hw))
    have htn := (ntask_lt h).1
    obtain ⟨v, hv, hcl⟩ := PP.closed
    refine .done _ ⟨hpc', (hm'.regs .rsp _ hsp).trans (by show X.fb + BitVec.ofInt 64 8 = _; rfl),
      hm'.df.trans hA.df, (hm'.regs .r14 _ h14).trans hLp, hm'.regs .rbp _ hbp, hinv,
      hA.frame.of_agree fun q hq ↦ hoff q (hnfb q ?_), fun j hj ↦ ?_, fun q hq ↦ ?_, fun j hj hn ↦ ?_, fun q hq ↦ ?_,
      hw8 (o := 512) (v := .ptr 0 48) (by decide) w512, hw8 (o := 520) (by decide) w520, ?_,
      hw8 (o := 128) (v := .lit 0) (by decide) w128, ⟨v, hv, hcl.of_agree fun i hi ↦ ?_⟩,
      hw8 (o := 384) (v := .lit 0) (by decide) w384,
      wordAt_of_bytesAt_n (x := BitVec.ofNat 64 1) (n := 4)
        (hm'.bytesAt_write hb3 (o := 536) (v := .lit 1) (by decide) (wroteAt_get w536)) (by decide)⟩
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
    · rw [add_off]
      have hj : poolEntry + i < poolBytes := by unfold poolEntry poolBytes; omega
      exact (hpool' _ hj (by unfold poolEntry; omega)).trans (hpm _ ⟨hT, .inl (inRange_add_lt hj)⟩)
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1; cases hc1

end

end ProverX64V3Clmul.Ntt.ReplicateFn
