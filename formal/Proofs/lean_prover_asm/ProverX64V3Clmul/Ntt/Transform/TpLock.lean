module

public import ProverX64V3Clmul.Ntt.Transform.PoLock
public import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Runtime.DispKit.Pub
public import ProverX64V3Clmul.Trace.Common
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.PoLock
public meta import ProverX64V3Clmul.Runtime.Publish
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s transpose: the dispatch lock and the job's words

From directive 305, before `POOL` is read, to directive 335, the store that opens the dispatch (`tc_pub`). It is
`pub_spec` for this site: the pool in RBX, the task count in R14, the environment `168(%rsp)`. The site also saves
`IN_TASK`'s address at `(%rsp)` and the lock's at `96(%rsp)`. `Pool::entry` is still closed at 335, so the thread runs
alone up to there. The walk stops at the slow paths (1696, 1699, 1706, 1713); under `PoolPre` it reaches none of them.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- The walk's cuts: the store that opens the dispatch, and the slow paths. -/
def tcCuts : List Nat := [335, 1696, 1699, 1706, 1713]

sym_walk wPubT := run AdditiveNttF64Transform.code jt tcCuts 305 poS

/-- The registers at 335: RSP the frame, RBX the `Pool`, RBP and R14 kept. The walk writes the frame and the `Pool`. -/
theorem wPubT_regs : wPubT.S3.reg .rsp = some (.ptr 0 8) ∧ wPubT.S3.reg .rbx = some (.load 1 0 8) ∧
    wPubT.S3.reg .rbp = some (.reg .rbp) ∧ wPubT.S3.reg .r14 = some (.reg .r14) ∧
    ProverX64V3Clmul.Trace.writesIn [0, 3] wPubT.S3 = true := by
  decide +kernel

/-- What the walk writes: in the `Pool` the counter, `exited`, the job and the lock. -/
theorem wPubT_writes :
    ProverX64V3Clmul.Runtime.keepsOff 0 632 [(8, 20), (104, 112)] wPubT.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 3 640 [(128, 136), (384, 392), (512, 540)] wPubT.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 512 8 (.ptr 0 176) wPubT.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 520 8 (.label transposeLaneMajorVtableLabel) wPubT.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 528 8 (.reg .r14) wPubT.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 128 8 (.lit 0) wPubT.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 384 8 (.lit 0) wPubT.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 536 4 (.lit 1) wPubT.S3.mem = true := by
  decide +kernel

/-- What the walk writes in the frame, for the code after the wait: `IN_TASK`'s address, the lock's address, and the
guard's flag. -/
theorem wPubT_frame :
    ProverX64V3Clmul.Runtime.wroteAt 0 8 8 (.reg .rbx) wPubT.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 16 4 (.lit 0) wPubT.S3.mem = true := by
  decide +kernel

/-! ## What the walk leaves -/

section
variable [Kraken.Labels]

/-- **At the store that opens the dispatch**, from the memory `d` and the registers `R` at 305, the frame's base at `B`:
the registers; memory kept, and changed only in the site's words of the frame and in the `Pool`, there only at
`PoOff`'s offsets; the job's words, the counter and `exited` `0`, the dispatch lock taken; `IN_TASK`'s address and the
guard's flag in the frame. -/
structure TcOut (B p : BitVec 64) (R : Reg64 → BitVec 64) (d : DataMem) (m : MachineData) : Prop where
  rsp : reg m .rsp = B + 8#64
  df : m.df = false
  rbx : reg m .rbx = p
  rbp : reg m .rbp = R .rbp
  kept : Kept d m.dmem
  same : SameOutside d m.dmem fun q => InRange (B + BitVec.ofNat 64 8) 12 q ∨ InRange (B + BitVec.ofNat 64 104) 8 q ∨
    InRange p poolBytes q
  data : WordAt m.dmem (p + BitVec.ofNat 64 poolJob) 8 (B + BitVec.ofNat 64 176).toNat
  vt : WordAt m.dmem (p + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf transposeLaneMajorVtableLabel).toNat
  tasks : WordAt m.dmem (p + BitVec.ofNat 64 (poolJob + 16)) 8 (R .r14).toNat
  counter : WordAt m.dmem (p + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt m.dmem (p + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt m.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 1
  itw : WordAt m.dmem (B + BitVec.ofNat 64 8) 8 (R .rbx).toNat
  flag : WordAt m.dmem (B + BitVec.ofNat 64 16) 4 0
  poolKeep : ∀ i < poolBytes, ¬ PoOff i → m.dmem.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)

/-- **The good leaf**, at 335: what the walk leaves. -/
theorem tcOut_of {B p : BitVec 64} {d d' : MachineData} (hwf : (poEnv B p d).WFRo) (hnw : NoWrap B 632)
    (hdf : d.df = false) (hLp : (poEnv B p d).load 1 0 8 = p) (hm : Match (poEnv B p d) wPubT.S3 d') :
    TcOut B p (reg d) d.dmem d' := by
  obtain ⟨hsp, hbx, hbp, -, hwi⟩ := wPubT_regs
  obtain ⟨hfw, hpw, w512, w520, w528, w128, w384, w536⟩ := wPubT_writes
  obtain ⟨w8, w16⟩ := wPubT_frame
  have hb0 : (poEnv B p d).regions[0]? = some (B, 632) := rfl
  have hb3 : (poEnv B p d).regions[3]? = some (p, poolBytes) := rfl
  have hB : B.toNat + 632 ≤ 2 ^ 64 := hnw
  have hsame : ∀ q, ¬ InRange (B + BitVec.ofNat 64 8) 12 q → ¬ InRange (B + BitVec.ofNat 64 104) 8 q →
      ¬ InRange p poolBytes q → d'.dmem.get? q = d.dmem.get? q := fun q h1 h2 hpq => by
    by_cases hin : InRange B 632 q
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
      rw [po_in (by decide) (by omega), po_add (by omega)] at h1
      rw [po_in (by decide) (by omega), po_add (by omega)] at h2
      have := hm.mem 0 B 632 hb0 i hi
      unfold memByte at this
      rw [ProverX64V3Clmul.Runtime.keepsOff_none hfw hi (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab (rfl | rfl) <;> simp only <;> omega)] at this
      exact this
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hb0] at hb; cases hb; exact hin hin'
      · rw [hb3] at hb; cases hb; exact hpq hin'
  have hw8 : ∀ {o : Nat} {x : Sym} {rr : Nat} {b : BitVec 64} {sz : Nat},
      (poEnv B p d).regions[rr]? = some (b, sz) → o + 8 ≤ sz →
      ProverX64V3Clmul.Runtime.wroteAt rr o 8 x wPubT.S3.mem = true →
      WordAt d'.dmem (b + BitVec.ofNat 64 o) 8 (x.eval (poEnv B p d)).toNat := fun hb ho hw =>
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write hb ho (ProverX64V3Clmul.Runtime.wroteAt_get hw))
  refine ⟨hm.regs .rsp _ hsp, hm.df.trans hdf, (hm.regs .rbx _ hbx).trans hLp, hm.regs .rbp _ hbp,
    fun q hq => hm.kept_ro hwf q hq, fun q hq => hsame q (fun h => hq (.inl h)) (fun h => hq (.inr (.inl h)))
      fun h => hq (.inr (.inr h)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi hP => ?_⟩
  · exact hw8 (o := 512) (x := .ptr 0 176) hb3 (by decide) w512
  · exact hw8 (o := 520) (x := .label transposeLaneMajorVtableLabel) hb3 (by decide) w520
  · exact hw8 (o := 528) (x := .reg .r14) hb3 (by decide) w528
  · exact hw8 (o := 128) (x := .lit 0) hb3 (by decide) w128
  · exact hw8 (o := 384) (x := .lit 0) hb3 (by decide) w384
  · exact ProverX64V3Clmul.DispKit.wordAt_of_bytesAt' (x := BitVec.ofNat 64 1) (n := 4)
      (hm.bytesAt_write hb3 (o := 536) (v := .lit 1) (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get w536))
      (by decide)
  · exact hw8 (o := 8) (x := .reg .rbx) hb0 (by decide) w8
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

/-- **The dispatch lock and the job's words**: from 305, with two threads or more and the pool as between two
dispatches, to the store that opens the dispatch (335), `Pool::entry` still closed. The thread runs alone. -/
theorem tc_pub {k : Nat} (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState}
    {B p wp it cell : BitVec 64} {T : Nat} {σ : RtState} (hpc : st.pc = Host.addrOf (k + 305))
    (hsp : rspOf st.data = B + 8#64) (hdf : st.data.df = false) (hT : 2 ≤ T)
    (PP : PoolPre p wp T it cell σ st.data.dmem) (hnw : NoWrap B 632) (hmap : Mapped st.data.dmem B 632)
    (hpoolNw : NoWrap (addrOf poolLabel) poolStaticBytes) (hpanicNw : NoWrap (addrOf globalPanicCountLabel) 8)
    (hfr : ∀ q, InRange B 632 q → ¬ PoolMem p wp T st.data.dmem q ∧ ¬ ProverX64V3Clmul.Runtime.Statics q) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 335) ∧
      TcOut B p (reg st.data) st.data.dmem st'.data ∧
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
  refine walk_then hk wPubT hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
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
    have hO := tcOut_of hwf hnw hdf hLp hm'
    obtain ⟨x, hx, hw⟩ := PP.closed
    exact .done _ ⟨hpc', hO, x, hx, ProverX64V3Clmul.Runtime.wordAt_pool hO.poolKeep (by decide)
      (fun j hj => by unfold PoOff poolEntry; omega) hw⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1
    cases hc1

end

end

#guard_axioms tc_pub

end ProverX64V3Clmul.Ntt.Transform
