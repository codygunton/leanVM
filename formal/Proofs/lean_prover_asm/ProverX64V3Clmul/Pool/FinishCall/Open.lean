module

public import ProverX64V3Clmul.Pool.FinishCall.ExecOpen
public import ProverX64V3Clmul.Pool.FinishCall.Pub

/-!
# A dispatch of `segments::run`, up to its opening (x86-64)

`pub_open`: from `POOL`'s test, with two threads at least, to the store that opens `Pool::entry`: the dispatch lock
taken, the job's words written, the claim counter and `exited` `0`. The pool's contract starts there (`DispatchAt`), as
a worker may join from that store on. `entry` still has its closing bit and the epoch is the last dispatch's (`OpenOff`
has neither).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace (eval_load ult_apply eq_apply add_apply add_ofNat_apply shl_apply mul_apply
  add_ofNat_zero add_ofInt_zero ofNat_toNat' writesIn get?_of_unwritten apart_of_not_inRange apart_symm)

@[expose] public section

/-- The `Pool`'s offsets that a dispatch writes before its opening: the claim counter, `exited`, the job's words and the
dispatch lock's futex word. -/
def OpenOff (i : Nat) : Prop := (128 ≤ i ∧ i < 136) ∨ (384 ≤ i ∧ i < 392) ∨ (512 ≤ i ∧ i < 540)

section
variable [Kraken.Labels]

/-- **At the opening store**, from memory `d`: RSP `R`, the direction flag clear, RBP the pool, R13 the lock's "was
panicking" flag `0`; memory kept and changed only in the frame's word at `lo` (the lock's address, now there) and the
pool, there only at `OpenOff`: the job's words, the counter and `exited` `0`, the lock taken. -/
structure OpenSt (lo : Nat) (vt : Label) (R p : BitVec 64) (n : Nat) (d : DataMem) (m : MachineData) : Prop where
  rsp : reg m .rsp = R
  df : m.df = false
  rbp : reg m .rbp = p
  kept : Kept d m.dmem
  same : SameOutside d m.dmem (fun q ↦ InRange (R + BitVec.ofNat 64 lo) 8 q ∨ InRange p poolBytes q)
  job : JobWords vt p (R + 704#64) n m.dmem
  lockAddr : WordAt m.dmem (R + BitVec.ofNat 64 lo) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat
  r13 : reg m .r13 = 0#64
  exited : WordAt m.dmem (p + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt m.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 1
  poolKeep : ∀ i < poolBytes, ¬ OpenOff i →
    m.dmem.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)

end

section
variable [Host]

/-- **The dispatch lock and the job's words** (`L.start`): under `PHyp` and `PPool`, with two threads at least, the task
count `n` the value of `L.nS`, to the opening store (`L.opn`). -/
theorem pub_open {k : Nat} (hp : Placed Execute.SegmentsRun.code k) (L : OpenCode) {vt tr vt' : Label}
    {rt : Runtime} {S Sw Sd : Nat}
    {R it cell p wp : BitVec 64} {T w0 : Nat} {σ : RtState} {d : DataMem}
    (hc : PHyp vt tr rt S Sw Sd R it cell T w0 σ d) (hpp : PPool vt' S R it cell p wp T σ d) (hT2 : 2 ≤ T)
    {n : Nat} (hn : n < 2 ^ 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + L.start)) (hrsp : reg st.data .rsp = R)
    (hdf : st.data.df = false) (hd : st.data.dmem = d) (hnS : NVal L.nS R n st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.opn) ∧
      OpenSt L.lo L.vt R p n d st'.data) st := by
  have hF := hc.frame
  have hpa := hpp.pre.pool
  subst hd
  set d := st.data.dmem with hd
  have hP : ∀ i < poolBytes, PoolMem p wp T d (p + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨hT2, .inl (inRange_add (by decide) hi)⟩
  have hPS : ∀ i < poolStaticBytes, Statics (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_add (by decide) hi))
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (inRange_add (by decide) hi))
  let env : Env := renv R st.data [(addrOf poolLabel, poolStaticBytes),
    (addrOf globalPanicCountLabel, 8), (p, poolBytes)] [1, 2]
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ (hc.lowOk _ (hF.frame_stk hi)).1, hF.noWrap⟩,
      ⟨PoolAt.staticMapped hpa, hc.poolNw⟩,
      ⟨fun i hi ↦ hpa.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi, hc.panicNw⟩,
      ⟨(PoolAt.bytes hpa).1, (PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart (R - 8#64) 2456 (addrOf poolLabel) poolStaticBytes :=
      hF.apart (by decide) fun i hi ↦ hc.statLow _ (hPS i hi)
    have h02 : Apart (R - 8#64) 2456 (addrOf globalPanicCountLabel) 8 :=
      hF.apart (by decide) fun i hi ↦ hc.statLow _ (hGS i hi)
    have h03 : Apart (R - 8#64) 2456 p poolBytes :=
      hF.apart (by decide) fun i hi ↦ hpp.lowPool _ (hP i hi)
    have h31 : Apart p poolBytes (addrOf poolLabel) poolStaticBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        hpp.pre.not_statics ⟨hT2, .inl hin⟩ (hPS i hi)
    have h32 : Apart p poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        hpp.pre.not_statics ⟨hT2, .inl hin⟩ (hGS i hi)
    rcases hr03 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h2
      · exact apart_symm h03
      · exact h31
      · exact h32
  have hLp : env.load 1 0 8 = p := by
    rw [eval_load (v := p.toNat) (by
      show WordAt d (addrOf poolLabel + BitVec.ofNat 64 0) 8 p.toNat
      rw [add_ofNat_zero]
      exact (PoolAt.static hpa).1), ofNat_toNat']
  have hm0 : Match env lockS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
    · show env.load 1 0 8 = p + BitVec.ofInt 64 0
      rw [hLp, add_ofInt_zero]
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 := eval_load (PoolAt.static hpa).2
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by
      show WordAt d (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
      rw [add_ofNat_zero]
      exact PoolAt.noPanic hpa)
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (PoolAt.lock hpa)
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 := eval_load (PoolAt.poison hpa)
  have c_pool : cPool.eval env = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4))
      (BitVec.ofNat 64 0)) = false
    rw [hLonce]; decide
  have c_lock : cLock.eval env = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 3 536 4) = true
    rw [hLlock]; decide
  have c_gpc : cGpc.eval env = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpanic]; decide
  have c_poison : cPoison.eval env = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpoison]; decide
  obtain ⟨hs4, hbp4, h134⟩ := L.regs
  obtain ⟨w384, w128, w536, w512, w520, w528, wlo⟩ := L.wrote
  have hlo := L.lo_lt
  refine walk_then hp L.eq hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    hpc hm0 ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_pool] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_gpc] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_poison] at hc1; cases hc1
  · rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
    have hb0 : env.regions[0]? = some (R - 8#64, 2456) := rfl
    have hb3 : env.regions[3]? = some (p, poolBytes) := rfl
    have hsame : ∀ q, ¬ InRange (R + BitVec.ofNat 64 L.lo) 8 q → ¬ InRange p poolBytes q →
        d'.dmem.get? q = d.get? q :=
      fun q h1 h2 ↦ frame_keep hm' hwf hF hb0 (rs := [3]) L.writes (lo := L.lo) hlo (by decide) L.win h1
        (fun r hr b sz hb hin ↦ by
          rw [List.mem_singleton] at hr; subst hr; rw [hb3] at hb; cases hb; exact h2 hin)
    have hpw : ∀ {o : Nat} {v : Sym}, o + 8 ≤ poolBytes → wroteAt 3 o 8 v L.s3.mem = true →
        WordAt d'.dmem (p + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun ho hw ↦
      ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm'.bytesAt_write hb3 ho (wroteAt_get hw))
    have hla : WordAt d'.dmem (R - 8#64 + BitVec.ofNat 64 (L.lo + 8)) 8
        (Sym.eval env (.bin .add .W64 (.load 1 0 8) (.lit 536))).toNat :=
      ProverX64V3Clmul.Trace.wordAt_of_bytesAt
        (hm'.bytesAt_write hb0 (by omega) (wroteAt_get wlo))
    refine .done _ ⟨hpc', (hm'.regs .rsp _ hs4).trans (rsp8 R), hm'.df.trans hdf,
      (hm'.regs .rbp _ hbp4).trans hLp,
      fun q hq ↦ hm'.kept_ro hwf q hq,
      fun q hq ↦ hsame q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h), ⟨?_, ?_, ?_, ?_⟩, ?_,
      hm'.regs .r13 _ h134,
      hpw (o := 384) (v := .lit 0) (by decide) w384,
      ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm' hb3 (off := 536) (n := 4) (by decide)
        (wroteAt_get (v := .lit 1) w536) rfl (by decide) (by decide),
      fun i hi hP ↦ ?_⟩
    · have := hpw (o := 512) (v := .ptr 0 712) (by decide) w512
      rwa [show (Sym.ptr 0 712).eval env = R + 704#64 by
        show R - 8#64 + BitVec.ofInt 64 712 = R + 704#64
        rw [show BitVec.ofInt 64 712 = BitVec.ofNat 64 (704 + 8) from rfl, frame_addr]] at this
    · exact hpw (o := 520) (v := .label L.vt) (by decide) w520
    · have := hpw (o := 528) (v := L.nS) (by decide) w528
      rwa [show L.nS.eval env = BitVec.ofNat 64 n from hnS _ _, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn] at this
    · exact hpw (o := 128) (v := .lit 0) (by decide) w128
    · have e : R - 8#64 + BitVec.ofNat 64 (L.lo + 8) = R + BitVec.ofNat 64 L.lo := frame_addr R L.lo
      rw [e] at hla
      rwa [show Sym.eval env (.bin .add .W64 (.load 1 0 8) (.lit 536)) =
          p + BitVec.ofNat 64 poolDispatchLock by
        show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
        rw [hLp, ProverX64V3Clmul.Trace.add_apply, poolDispatchLock]] at hla
    · -- The pool's other bytes: the job's writes are at the publication's offsets.
      have := hm'.mem 3 p poolBytes hb3 i hi
      unfold memByte at this
      rw [findWrite_none fun w hw hr ↦ by have := L.pool w hw hr; unfold OpenOff at hP; omega] at this
      exact this
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1; cases hc1

end

end

end ProverX64V3Clmul.Pool.FinishCall
