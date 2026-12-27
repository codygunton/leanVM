module

public import ProverX64V3Clmul.Ntt.Transform.GaShare
public import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Runtime.DispKit.Pub
public import ProverX64V3Clmul.Trace.Common
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Runtime.Publish
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s first dispatch: the dispatch lock and the job's words

From directive 619, before `POOL` is read, to directive 648, the store that opens the dispatch (`pub_spec`): `POOL`'s
`Once` word, the dispatch lock (`lock cmpxchg` at `pool + 536`), `GLOBAL_PANIC_COUNT`, the lock guard's "was panicking"
flag (`8(%rsp)`), the poison byte, the job's words (the environment `208(%rsp)`, the vtable, the task count in R13), the
counter and `exited`. `Pool::entry` is still closed at 648, so the thread runs alone up to there.

The walk stops at the slow paths: `POOL`'s setup (761), a taken lock (764), a panic in progress (768), the poison byte
(1502). Under `PoolPre` it reaches none of them. This is the proof of `Grind.Lock.lock_spec` for this site.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- The walk's cuts: the store that opens the dispatch, and the slow paths. -/
def poCuts : List Nat := [648, 761, 764, 768, 1502]

/-- At 619: region `0` the frame (RSP its offset `8`), `1` `POOL`'s 12 bytes, `2` `GLOBAL_PANIC_COUNT` (both read-only),
`3` the `Pool` (`POOL`'s word). -/
def poS : SState :=
  initRo [1, 2] [632, 12, 8, 640] [(.rsp, .ptr 0 8)] [(poolLabel, 1), (globalPanicCountLabel, 2)] []
    [(.load 1 0 8, 3, 0)]

sym_walk wPub := run AdditiveNttF64Transform.code jt poCuts 619 poS

/-- The registers at 648: RSP the frame, R14 the `Pool`, R15 the lock's address, RBX `IN_TASK`'s address from the frame,
RBP `2^63`, R12 and R13 kept. The walk writes the frame and the `Pool`. -/
theorem wPub_regs : wPub.S3.reg .rsp = some (.ptr 0 8) ∧ wPub.S3.reg .r14 = some (.load 1 0 8) ∧
    wPub.S3.reg .r15 = some (.bin .add .W64 (.load 1 0 8) (.lit 536)) ∧ wPub.S3.reg .rbx = some (.load 0 8 8) ∧
    wPub.S3.reg .rbp = some (.lit 9223372036854775808) ∧ wPub.S3.reg .r12 = some (.reg .r12) ∧
    wPub.S3.reg .r13 = some (.reg .r13) ∧ ProverX64V3Clmul.Trace.writesIn [0, 3] wPub.S3 = true := by
  decide +kernel

/-- What the walk writes: in the frame the flag, in the `Pool` the counter, `exited`, the job and the lock. -/
theorem wPub_writes :
    ProverX64V3Clmul.Runtime.keepsOff 0 632 [(16, 20)] wPub.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 3 640 [(128, 136), (384, 392), (512, 540)] wPub.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 512 8 (.ptr 0 216) wPub.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 520 8 (.label gatheredRunVtableLabel) wPub.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 528 8 (.reg .r13) wPub.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 128 8 (.lit 0) wPub.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 384 8 (.lit 0) wPub.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 536 4 (.lit 1) wPub.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 16 4 (.lit 0) wPub.S3.mem = true := by
  decide +kernel

/-! ## Addresses -/

theorem po_add {a : BitVec 64} {o : Nat} (h : a.toNat + o < 2 ^ 64) : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left o _) h),
    Nat.mod_eq_of_lt h]

theorem po_in {a q : BitVec 64} {o n : Nat} (hn : 0 < n) (h : a.toNat + o + n ≤ 2 ^ 64) :
    InRange (a + BitVec.ofNat 64 o) n q ↔ a.toNat + o ≤ q.toNat ∧ q.toNat < a.toNat + o + n := by
  have e := po_add (a := a) (o := o) (by omega)
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e]; exact h), e]

theorem po_off (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `CLOSED`, as the code writes it. -/
theorem po_bit : BitVec.ofNat 64 9223372036854775808 = BitVec.ofNat 64 (2 ^ 63) := by
  decide

/-! ## What the walk leaves -/

section
variable [Kraken.Labels]

/-- The offsets of the `Pool` that the walk writes: the publication's but the generation's and `Pool::entry`'s, which
the site writes from the opening on. -/
def PoOff (i : Nat) : Prop := 128 ≤ i ∧ i < 136 ∨ 384 ≤ i ∧ i < 392 ∨ 512 ≤ i ∧ i < 540

/-- **At the store that opens the dispatch**, from the memory `d` and the registers `R` at 619, the frame's base at `B`:
the registers; memory kept, and changed only in the flag and in the `Pool`, there only at `PoOff`'s offsets; the job's
words, the counter and `exited` `0`, the dispatch lock taken. `v` is the word at `(%rsp)`. -/
structure PubOut (B p : BitVec 64) (v : Nat) (R : Reg64 → BitVec 64) (d : DataMem) (m : MachineData) : Prop where
  rsp : reg m .rsp = B + 8#64
  df : m.df = false
  r14 : reg m .r14 = p
  r15 : reg m .r15 = p + BitVec.ofNat 64 poolDispatchLock
  rbx : reg m .rbx = BitVec.ofNat 64 v
  rbp : reg m .rbp = BitVec.ofNat 64 (2 ^ 63)
  r12 : reg m .r12 = R .r12
  r13 : reg m .r13 = R .r13
  kept : Kept d m.dmem
  same : SameOutside d m.dmem fun q => InRange (B + BitVec.ofNat 64 16) 4 q ∨ InRange p poolBytes q
  data : WordAt m.dmem (p + BitVec.ofNat 64 poolJob) 8 (B + BitVec.ofNat 64 216).toNat
  vt : WordAt m.dmem (p + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf gatheredRunVtableLabel).toNat
  tasks : WordAt m.dmem (p + BitVec.ofNat 64 (poolJob + 16)) 8 (R .r13).toNat
  counter : WordAt m.dmem (p + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt m.dmem (p + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt m.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 1
  flag : WordAt m.dmem (B + BitVec.ofNat 64 16) 4 0
  poolKeep : ∀ i < poolBytes, ¬ PoOff i → m.dmem.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)

/-- The walk's memory at 619. -/
def poEnv (B p : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 632), (addrOf poolLabel, poolStaticBytes), (addrOf globalPanicCountLabel, 8),
    (p, poolBytes)] with roRegions := [1, 2] }

/-- The walk's regions are mapped, do not wrap, and the written ones are apart from the others. -/
theorem poEnv_wf {B p wp it cell : BitVec 64} {T : Nat} {σ : RtState} {d : MachineData} (hT : 2 ≤ T)
    (PP : PoolPre p wp T it cell σ d.dmem) (hnw : NoWrap B 632) (hmap : Mapped d.dmem B 632)
    (hpoolNw : NoWrap (addrOf poolLabel) poolStaticBytes) (hpanicNw : NoWrap (addrOf globalPanicCountLabel) 8)
    (hfr : ∀ q, InRange B 632 q → ¬ PoolMem p wp T d.dmem q ∧ ¬ ProverX64V3Clmul.Runtime.Statics q) :
    (poEnv B p d).WFRo := by
  have hpa := PP.pool
  have hPS : ∀ i < poolStaticBytes, ProverX64V3Clmul.Runtime.Statics (addrOf poolLabel + BitVec.ofNat 64 i) :=
    fun i hi => .inr (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
  have hGS : ∀ i < 8, ProverX64V3Clmul.Runtime.Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi => .inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
  have hPm : ∀ i < poolBytes, PoolMem p wp T d.dmem (p + BitVec.ofNat 64 i) := fun i hi =>
    ⟨hT, .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)⟩
  refine Env.wf_of_ro (env := poEnv B p d) ⟨⟨hmap, hnw⟩,
    ⟨ProverX64V3Clmul.Runtime.PoolAt.staticMapped hpa, hpoolNw⟩,
    ⟨(ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa).1, hpanicNw⟩,
    ⟨(ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).1, (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2⟩, trivial⟩ ?_
  intro r r' b b' m m' hr hne h1 h2
  have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
  have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
  have hr03 : r = 0 ∨ r = 3 := by
    simp only [poEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have h01 : Apart B 632 (addrOf poolLabel) poolStaticBytes :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin => (hfr _ hin).2 (hPS i hi)
  have h02 : Apart B 632 (addrOf globalPanicCountLabel) 8 :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin => (hfr _ hin).2 (hGS i hi)
  have h03 : Apart B 632 p poolBytes :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin => (hfr _ hin).1 (hPm i hi)
  have h31 : Apart p poolBytes (addrOf poolLabel) poolStaticBytes :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin =>
      PP.not_statics ⟨hT, .inl hin⟩ (hPS i hi)
  have h32 : Apart p poolBytes (addrOf globalPanicCountLabel) 8 :=
    ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin =>
      PP.not_statics ⟨hT, .inl hin⟩ (hGS i hi)
  rcases hr03 with rfl | rfl <;> cases h1
  · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
    · exact h01
    · exact h02
    · exact h03
  · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h2
    · exact ProverX64V3Clmul.Trace.apart_symm h03
    · exact h31
    · exact h32

/-- **The good leaf**, at 648: what the walk leaves. -/
theorem pubOut_of {B p : BitVec 64} {v : Nat} {d d' : MachineData} (hwf : (poEnv B p d).WFRo) (hnw : NoWrap B 632)
    (hdf : d.df = false) (hLp : (poEnv B p d).load 1 0 8 = p) (hv : WordAt d.dmem (B + BitVec.ofNat 64 8) 8 v)
    (hm : Match (poEnv B p d) wPub.S3 d') : PubOut B p v (reg d) d.dmem d' := by
  obtain ⟨hsp, h14, h15, hbx, hbp, h12, h13, hwi⟩ := wPub_regs
  obtain ⟨hfw, hpw, w512, w520, w528, w128, w384, w536, w16⟩ := wPub_writes
  have hb0 : (poEnv B p d).regions[0]? = some (B, 632) := rfl
  have hb3 : (poEnv B p d).regions[3]? = some (p, poolBytes) := rfl
  have hB : B.toNat + 632 ≤ 2 ^ 64 := hnw
  have hsame : ∀ q, ¬ InRange (B + BitVec.ofNat 64 16) 4 q → ¬ InRange p poolBytes q →
      d'.dmem.get? q = d.dmem.get? q := fun q hg hpq => by
    by_cases hin : InRange B 632 q
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
      have := hm.mem 0 B 632 hb0 i hi
      unfold memByte at this
      rw [ProverX64V3Clmul.Runtime.keepsOff_none hfw hi (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        intro h
        refine hg ((po_in (by decide) (by omega)).mpr ?_)
        rw [po_add (by omega)]
        omega)] at this
      exact this
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hb0] at hb; cases hb; exact hin hin'
      · rw [hb3] at hb; cases hb; exact hpq hin'
  have hw8 : ∀ {o : Nat} {x : Sym} {rr : Nat} {b : BitVec 64} {sz : Nat},
      (poEnv B p d).regions[rr]? = some (b, sz) → o + 8 ≤ sz →
      ProverX64V3Clmul.Runtime.wroteAt rr o 8 x wPub.S3.mem = true →
      WordAt d'.dmem (b + BitVec.ofNat 64 o) 8 (x.eval (poEnv B p d)).toNat := fun hb ho hw =>
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write hb ho (ProverX64V3Clmul.Runtime.wroteAt_get hw))
  have hLv : (poEnv B p d).load 0 8 8 = BitVec.ofNat 64 v := ProverX64V3Clmul.Trace.eval_load hv
  refine ⟨hm.regs .rsp _ hsp, hm.df.trans hdf, (hm.regs .r14 _ h14).trans hLp, (hm.regs .r15 _ h15).trans ?_,
    (hm.regs .rbx _ hbx).trans hLv, (hm.regs .rbp _ hbp).trans po_bit, hm.regs .r12 _ h12, hm.regs .r13 _ h13,
    fun q hq => hm.kept_ro hwf q hq, fun q hq => hsame q (fun h => hq (.inl h)) fun h => hq (.inr h),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi hP => ?_⟩
  · show BinOp.apply .add .W64 ((poEnv B p d).load 1 0 8) (BitVec.ofNat 64 536) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hLp]
    rfl
  · exact hw8 (o := 512) (x := .ptr 0 216) hb3 (by decide) w512
  · exact hw8 (o := 520) (x := .label gatheredRunVtableLabel) hb3 (by decide) w520
  · exact hw8 (o := 528) (x := .reg .r13) hb3 (by decide) w528
  · exact hw8 (o := 128) (x := .lit 0) hb3 (by decide) w128
  · exact hw8 (o := 384) (x := .lit 0) hb3 (by decide) w384
  · exact ProverX64V3Clmul.DispKit.wordAt_of_bytesAt' (x := BitVec.ofNat 64 1) (n := 4)
      (hm.bytesAt_write hb3 (o := 536) (v := .lit 1) (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get w536))
      (by decide)
  · exact ProverX64V3Clmul.DispKit.wordAt_of_bytesAt' (x := BitVec.ofNat 64 0) (n := 4)
      (hm.bytesAt_write hb0 (o := 16) (v := .lit 0) (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get w16))
      (by decide)
  · have := hm.mem 3 p poolBytes hb3 i hi
    unfold memByte at this
    rw [ProverX64V3Clmul.Runtime.keepsOff_none hpw hi (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      unfold PoOff at hP
      rintro ab (rfl | rfl | rfl) <;> simp only <;> omega)] at this
    exact this

end

/-! ## The walk -/

section
variable [Host]

/-- **The dispatch lock and the job's words**: from 619, with two threads or more and the pool as between two
dispatches, to the store that opens the dispatch (648), `Pool::entry` still closed. The thread runs alone. -/
theorem pub_spec {k : Nat} (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState}
    {B p wp it cell : BitVec 64} {T v : Nat} {σ : RtState} (hpc : st.pc = Host.addrOf (k + 619))
    (hsp : rspOf st.data = B + 8#64) (hdf : st.data.df = false) (hT : 2 ≤ T)
    (PP : PoolPre p wp T it cell σ st.data.dmem) (hnw : NoWrap B 632) (hmap : Mapped st.data.dmem B 632)
    (hpoolNw : NoWrap (addrOf poolLabel) poolStaticBytes) (hpanicNw : NoWrap (addrOf globalPanicCountLabel) 8)
    (hfr : ∀ q, InRange B 632 q → ¬ PoolMem p wp T st.data.dmem q ∧ ¬ ProverX64V3Clmul.Runtime.Statics q)
    (hv : WordAt st.data.dmem (B + BitVec.ofNat 64 8) 8 v) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 648) ∧
      PubOut B p v (reg st.data) st.data.dmem st'.data ∧
      ∃ x, entryClosed ≤ x ∧ WordAt st'.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 x) st := by
  have hpa := PP.pool
  have hwf := poEnv_wf hT PP hnw hmap hpoolNw hpanicNw hfr
  have hLp : (poEnv B p st.data).load 1 0 8 = p := by
    rw [ProverX64V3Clmul.Trace.eval_load (v := p.toNat) (by
      show WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 0) 8 p.toNat
      rw [BitVec.add_zero]
      exact hpa.1), ProverX64V3Clmul.Trace.ofNat_toNat']
  have hm0 : Match (poEnv B p st.data) poS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = B + BitVec.ofInt 64 8
      exact hsp
    · show (poEnv B p st.data).load 1 0 8 = p + BitVec.ofInt 64 0
      rw [hLp, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have hLonce : (poEnv B p st.data).load 1 8 4 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load hpa.2.1
  have hLpanic : (poEnv B p st.data).load 2 0 8 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (by
    show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa)
  have hLlock : (poEnv B p st.data).load 3 536 4 = BitVec.ofNat 64 0 :=
    ProverX64V3Clmul.Trace.eval_load (ProverX64V3Clmul.Runtime.PoolAt.lock hpa)
  have hLpoison : (poEnv B p st.data).load 3 540 1 = BitVec.ofNat 64 0 :=
    ProverX64V3Clmul.Trace.eval_load (ProverX64V3Clmul.Runtime.PoolAt.poison hpa)
  have c_once : ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 1 8 4) (.load 1 8 4)) (.lit 0)).not).eval
      (poEnv B p st.data) = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((poEnv B p st.data).load 1 8 4)
      ((poEnv B p st.data).load 1 8 4)) (BitVec.ofNat 64 0)) = false
    rw [hLonce]
    decide
  have c_lock : (SBool.cmp .eq .W32 (.lit 0) (.load 3 536 4)).eval (poEnv B p st.data) = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) ((poEnv B p st.data).load 3 536 4) = true
    rw [hLlock]
    decide
  have c_panic : ((SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
      (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not).eval (poEnv B p st.data) = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 ((poEnv B p st.data).load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 ((poEnv B p st.data).load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpanic]
    decide
  have c_poison : ((SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 3 540 1))
      (.un (.zext .W8) .W32 (.load 3 540 1))) (.lit 0)).not).eval (poEnv B p st.data) = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (UnOp.apply (.zext .W8) .W32 ((poEnv B p st.data).load 3 540 1))
      (UnOp.apply (.zext .W8) .W32 ((poEnv B p st.data).load 3 540 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpoison]
    decide
  refine walk_then hk wPub hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_once] at hc1
    cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_panic] at hc1
    cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_poison] at hc1
    cases hc1
  · rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
    have hO := pubOut_of hwf hnw hdf hLp hv hm'
    obtain ⟨x, hx, hw⟩ := PP.closed
    exact .done _ ⟨hpc', hO, x, hx, ProverX64V3Clmul.Runtime.wordAt_pool hO.poolKeep (by decide)
      (fun j hj => by unfold PoOff poolEntry; omega) hw⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1
    cases hc1

end

end

#guard_axioms pub_spec

end ProverX64V3Clmul.Ntt.Transform
