module

public import ProverX64V3Clmul.Ntt.Transform.PoSite
public import ProverX64V3Clmul.Runtime.DispKit.Pub
import ProverAsm.Heavy

/-!
# A dispatch of `transform`: the dispatch lock and the job's words

From a site's first directive, before `POOL` is read, to the store that opens the dispatch (`PoolSite.opened`): `POOL`'s
`Once` word, the dispatch lock (`lock cmpxchg` at `pool + 536`), `GLOBAL_PANIC_COUNT`, the lock guard's "was panicking"
flag (`8(%rsp)`), the poison byte, the job's words, the counter and `exited`. `Pool::entry` is still closed there, so
the thread runs alone up to it.

The walk stops at the slow paths: `POOL`'s setup, a taken lock, a panic in progress, the poison byte (`pubBad`). Under
`PoolPre` it reaches none of them. The walk itself and its check are the site's (`PubSite.Ok.lock`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **At the store that opens the dispatch**, from the memory `d0` at the site's first directive: the registers, what
the site keeps of memory, and `Pool::entry` closed. -/
structure Opened (X : PubSite) (c : Call) (it : BitVec 64) (d0 : DataMem) (m : MachineData) : Prop where
  rsp : reg m .rsp = c.fbase + 8#64
  df : m.df = false
  pool : reg m X.pR = c.pool
  regs : X.regs c (reg m)
  mem : PubMem X c it d0 m.dmem
  shut : ∃ x, entryClosed ≤ x ∧ WordAt m.dmem (c.pool + BitVec.ofNat 64 poolEntry) 8 x

end

end

public section

section
variable [Kraken.Labels]

/-- The walk's memory at the site's first directive. -/
@[expose] def poEnv (B p : BitVec 64) (d : MachineData) : Env :=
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

/-- The slow paths' conditions do not hold. -/
theorem pubBad_off {B p wp it cell : BitVec 64} {T : Nat} {σ : RtState} {d : MachineData}
    (PP : PoolPre p wp T it cell σ d.dmem) : ∀ x ∈ pubBad, x.1.eval (poEnv B p d) = !x.2 := by
  have hpa := PP.pool
  have hLonce : (poEnv B p d).load 1 8 4 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load hpa.2.1
  have hLpanic : (poEnv B p d).load 2 0 8 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (by
    show WordAt d.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa)
  have hLlock : (poEnv B p d).load 3 536 4 = BitVec.ofNat 64 0 :=
    ProverX64V3Clmul.Trace.eval_load (ProverX64V3Clmul.Runtime.PoolAt.lock hpa)
  have hLpoison : (poEnv B p d).load 3 540 1 = BitVec.ofNat 64 0 :=
    ProverX64V3Clmul.Trace.eval_load (ProverX64V3Clmul.Runtime.PoolAt.poison hpa)
  intro x hx
  simp only [pubBad, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((poEnv B p d).load 1 8 4) ((poEnv B p d).load 1 8 4))
      (BitVec.ofNat 64 0)) = false
    rw [hLonce]
    decide
  · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 ((poEnv B p d).load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 ((poEnv B p d).load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpanic]
    decide
  · show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 ((poEnv B p d).load 3 540 1))
      (UnOp.apply (.zext .W8) .W32 ((poEnv B p d).load 3 540 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpoison]
    decide
  · show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) ((poEnv B p d).load 3 536 4) = true
    rw [hLlock]
    decide

/-- `IN_TASK`'s address at `(%rsp)`, after the walk. -/
theorem itw_of {iR : Option Reg64} {B p it : BitVec 64} {d d' : MachineData} {S : SState}
    (hg : itGood iR S.mem = true) (hi : ItAt iR B it d) (hm : Match (poEnv B p d) S d') :
    WordAt d'.dmem (B + BitVec.ofNat 64 8) 8 it.toNat := by
  have hb0 : (poEnv B p d).regions[0]? = some (B, 632) := rfl
  cases iR with
  | some r =>
    have h := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
      (hm.bytesAt_write hb0 (o := 8) (v := .reg r) (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get hg))
    have e : (Sym.reg r).eval (poEnv B p d) = it := hi
    rw [e] at h
    exact h
  | none =>
    have hi : WordAt d.dmem (B + BitVec.ofNat 64 8) 8 it.toNat := hi
    refine hi.of_agree fun i hi8 => ?_
    rw [po_off]
    have h := hm.mem 0 B 632 hb0 (8 + i) (by omega)
    unfold memByte at h
    rw [Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hg i (List.mem_range.mpr hi8))] at h
    exact h

end

section
variable [Host] {k : Nat} {X : PubSite} {c : Call} {it : BitVec 64} {ls : Nat → BitVec 64 × Nat}
  {σ : RtState}

/-- **From the site's first directive to the store that opens the dispatch**, the thread alone. -/
theorem PoolSite.opened {st : MachineState} (h : PoolSite X c it ls σ st.data)
    (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it)
    (hpc : st.pc = Host.addrOf (k + X.start)) :
    Eventually (step1 Host.exe) (fun o => o.pc = Host.addrOf (k + X.opens) ∧ Opened X c it st.data.dmem o.data)
      st := by
  obtain ⟨hpanicNw, rs, _, -, -, hSA⟩ := hp.sharedApart
  have PP := h.pool
  have hpa := PP.pool
  have hnw : NoWrap c.fbase 632 := hp.fr_nw
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hnw
  have hwf : (poEnv c.fbase c.pool st.data).WFRo := by
    refine poEnv_wf h.two PP hnw (fun i hi => h.stk _ (hp.fr_stk ?_)) hSA.2.2.1 hpanicNw fun q hq => ?_
    · exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
    · have ho := h.stack_off hp hs (hp.fr_stk hq)
      exact ⟨ho.1, ho.2.1⟩
  have hLp : (poEnv c.fbase c.pool st.data).load 1 0 8 = c.pool := by
    rw [ProverX64V3Clmul.Trace.eval_load (v := c.pool.toNat) (by
      show WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 0) 8 c.pool.toNat
      rw [BitVec.add_zero]
      exact hpa.1), ProverX64V3Clmul.Trace.ofNat_toNat']
  have hm0 : Match (poEnv c.fbase c.pool st.data) poS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = c.fbase + BitVec.ofInt 64 8
      exact h.rsp
    · show (poEnv c.fbase c.pool st.data).load 1 0 8 = c.pool + BitVec.ofInt 64 0
      rw [hLp, ProverX64V3Clmul.Trace.add_ofInt_zero]
  obtain ⟨lv, hw, hok⟩ := hX.lock
  refine walk_cases hk hw hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf st' h' => ?_
  obtain ⟨hm, hcs, hpc'⟩ := h'
  have hg := ProverX64V3Clmul.DispKit.leaf_good hok (pubBad_off PP) hlf hcs
  simp only [pubGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hsp⟩, hpR⟩, hrv⟩, hwi⟩, hfw⟩, hpw⟩, w512⟩, w520⟩, w528⟩, w128⟩, w384⟩, w536⟩, w16⟩,
    wit⟩, wlk⟩ := hg
  rw [hstop] at hpc'
  have hb0 : (poEnv c.fbase c.pool st.data).regions[0]? = some (c.fbase, 632) := rfl
  have hb3 : (poEnv c.fbase c.pool st.data).regions[3]? = some (c.pool, poolBytes) := rfl
  -- memory off the site's writes
  have hsame : ∀ q, ¬ X.InWr c.fbase q → ¬ InRange c.pool poolBytes q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q hf hpq => by
    by_cases hin : InRange c.fbase 632 q
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
      have := hm.mem 0 c.fbase 632 hb0 i hi
      unfold memByte at this
      rw [ProverX64V3Clmul.Runtime.keepsOff_none hfw hi (by
        rintro ab hab ⟨h1, h2⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hab
        have h1 : w.1 ≤ i := h1
        have h2 : i < w.1 + w.2 := h2
        obtain ⟨w0, w1⟩ := hX.wr w hw
        refine hf ⟨w, hw, (po_in w0 (by omega)).mpr ?_⟩
        rw [po_add (by omega)]
        omega)] at this
      exact this
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hb0] at hb; cases hb; exact hin hin'
      · rw [hb3] at hb; cases hb; exact hpq hin'
  have hpool : ∀ i < poolBytes, ¬ (128 ≤ i ∧ i < 136 ∨ 384 ≤ i ∧ i < 392 ∨ 512 ≤ i ∧ i < 540) →
      st'.data.dmem.get? (c.pool + BitVec.ofNat 64 i) = st.data.dmem.get? (c.pool + BitVec.ofNat 64 i) :=
    fun i hi hP => by
      have := hm.mem 3 c.pool poolBytes hb3 i hi
      unfold memByte at this
      rw [ProverX64V3Clmul.Runtime.keepsOff_none hpw hi (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro ab (rfl | rfl | rfl) <;> simp only <;> omega)] at this
      exact this
  have hw8 : ∀ {o : Nat} {x : Sym}, o + 8 ≤ poolBytes →
      ProverX64V3Clmul.Runtime.wroteAt 3 o 8 x lf.S.mem = true →
      WordAt st'.data.dmem (c.pool + BitVec.ofNat 64 o) 8 (x.eval (poEnv c.fbase c.pool st.data)).toNat :=
    fun ho hw => ProverX64V3Clmul.Trace.wordAt_of_bytesAt
      (hm.bytesAt_write hb3 ho (ProverX64V3Clmul.Runtime.wroteAt_get hw))
  obtain ⟨x, hx, hxw⟩ := PP.closed
  refine .done _ ⟨hpc', hm.regs .rsp _ hsp, hm.df.trans h.df, (hm.regs X.pR _ hpR).trans hLp,
    hX.opened c (poEnv c.fbase c.pool st.data) _ h.regs fun y hy =>
      hm.regs y.1 _ (of_decide_eq_true (List.all_eq_true.mp hrv y hy)),
    ⟨fun q hq => hm.kept_ro hwf q hq, fun q hq => hsame q (fun h => hq (.inl h)) fun h => hq (.inr h),
      fun i hi hn => hpool i hi fun ho => hn ?_, ?_, ?_, ?_, ?_, ?_, ?_, itw_of wit h.itAt hm, ?_, fun o ho => ?_⟩,
    x, hx, ProverX64V3Clmul.Runtime.wordAt_pool hpool (by decide) (fun j hj => by unfold poolEntry; omega) hxw⟩
  · unfold ProverX64V3Clmul.Runtime.PubOff
    omega
  · have hd := hw8 (o := 512) (x := .ptr 0 X.env) (by decide) w512
    have e : (Sym.ptr 0 (X.env : Int)).eval (poEnv c.fbase c.pool st.data) = c.fr X.env := by
      show c.fbase + BitVec.ofInt 64 (X.env : Int) = c.fbase + BitVec.ofNat 64 X.env
      rw [BitVec.ofInt_natCast]
    rw [e] at hd
    exact hd
  · exact hw8 (o := 520) (x := .label X.vtl) (by decide) w520
  · rw [← h.tasks]
    exact hw8 (o := 528) (x := .reg X.nR) (by decide) w528
  · exact hw8 (o := 128) (x := .lit 0) (by decide) w128
  · exact hw8 (o := 384) (x := .lit 0) (by decide) w384
  · exact ProverX64V3Clmul.DispKit.wordAt_of_bytesAt' (x := BitVec.ofNat 64 1) (n := 4)
      (hm.bytesAt_write hb3 (o := 536) (v := .lit 1) (by decide) (ProverX64V3Clmul.Runtime.wroteAt_get w536))
      (by decide)
  · exact ProverX64V3Clmul.DispKit.wordAt_of_bytesAt' (x := BitVec.ofNat 64 0) (n := 4)
      (hm.bytesAt_write hb0 (o := X.flagO) (v := .lit 0) hX.flag.2 (ProverX64V3Clmul.Runtime.wroteAt_get w16))
      (by decide)
  · rw [ho] at wlk
    have wlk : ProverX64V3Clmul.Runtime.wroteAt 0 o 8 (.bin .add .W64 (.load 1 0 8) (.lit 536)) lf.S.mem = true := wlk
    have hd := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
      (hm.bytesAt_write hb0 (hX.lockO o ho).2 (ProverX64V3Clmul.Runtime.wroteAt_get wlk))
    have e : (Sym.bin .add .W64 (.load 1 0 8) (.lit 536)).eval (poEnv c.fbase c.pool st.data) =
        c.pool + BitVec.ofNat 64 poolDispatchLock := by
      show BinOp.apply .add .W64 ((poEnv c.fbase c.pool st.data).load 1 0 8) (BitVec.ofNat 64 536) = _
      rw [po_sum, hLp]
      rfl
    rw [e] at hd
    exact hd

end

end

#guard_axioms PoolSite.opened

end ProverX64V3Clmul.Ntt.Transform
