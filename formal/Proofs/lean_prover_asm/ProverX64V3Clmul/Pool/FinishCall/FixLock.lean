module

public import ProverX64V3Clmul.Pool.FinishCall.FixHead
public import ProverX64V3Clmul.Runtime.Join
public import ProverX64V3Clmul.Trace.Common

/-!
# The first pass of `finish`: the lock, the inline call, the locks' release (x86-64)

From the publication (`L583`, directive `3728`), `run`'s frame at `R` (RSP), the task count `n` in RBX:

- `pub_head`: fewer than two tasks or threads, the inline path (`L606`, `3839`); else `POOL`'s test (`3735`);
- `pub_lock`: from `3735`, with the pool between two dispatches (`PoolPre`), the dispatch lock taken, the job's words written, the counter and
  `Pool::exited` `0`, the lock's address in the frame at `80`: to the store that opens the dispatch (`3763`), `Pool::entry` still closed (`LockOut`);
- `inline_call`: from `3839`, the trampoline's entry with all the tasks, or `L608` (`3847`) with none;
- `unlock`: from the end of the wait (`3793`), both locks released without a wake and no payload, to `L608`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Fix

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.Fixups (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (eval_load ult_apply eq_apply add_ofNat_apply add_ofNat_zero add_ofInt_zero ofNat_toNat' writesIn
  get?_of_unwritten apart_of_not_inRange apart_symm)

@[expose] public section

section
variable [Kraken.Labels]

/-- What the lock leaves, from memory `d`: RSP `R`, the direction flag clear, RBP the pool, R13 the lock's flag `0`; memory changed only in the
frame's word at `80` (the lock's address, now there) and the pool, there only at the publication's offsets (`PubOff`) but `Pool::entry`'s,
where the job's words are, the counter and `exited` `0`, and the lock taken. -/
structure LockOut (R p : BitVec 64) (n : Nat) (d : DataMem) (m : MachineData) : Prop where
  rsp : reg m .rsp = R
  df : m.df = false
  rbp : reg m .rbp = p
  r13 : reg m .r13 = 0#64
  kept : Kept d m.dmem
  same : SameOutside d m.dmem (fun q ↦ InRange (R + BitVec.ofNat 64 80) 8 q ∨ InRange p poolBytes q)
  pool : ∀ i < poolBytes, ¬ PubOff i ∨ (256 ≤ i ∧ i < 264) → m.dmem.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)
  data : WordAt m.dmem (p + BitVec.ofNat 64 poolJob) 8 (R + BitVec.ofNat 64 704).toNat
  vt : WordAt m.dmem (p + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf fixVt).toNat
  tasks : WordAt m.dmem (p + BitVec.ofNat 64 (poolJob + 16)) 8 n
  counter : WordAt m.dmem (p + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt m.dmem (p + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt m.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 1
  lockAddr : WordAt m.dmem (R + BitVec.ofNat 64 80) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat

/-- The site's places: `run`'s frame, which holds neither the pool nor a static; the statics do not wrap around. -/
structure SitePlace (S : Nat) (R p : BitVec 64) : Prop where
  frame : FrameFit S R
  pool : ∀ q, InRange p poolBytes q → ¬ stk R S q ∧ ¬ Statics q
  stat : ∀ q, Statics q → ¬ stk R S q
  poolNw : NoWrap (addrOf poolLabel) poolStaticBytes
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8

end

end

public section

theorem rsp8 (R : BitVec 64) : R - 8#64 + BitVec.ofInt 64 8 = R := by
  rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

/-- The bytes of a frame word at `R + o`, as offsets of the frame's region. -/
theorem win_iff {S : Nat} {R q : BitVec 64} (h : FrameFit S R) {lo n : Nat} (hl : lo + n ≤ 2448) (hn : 0 < n)
    (hq : InRange (R - 8#64) 2456 q) :
    InRange (R + BitVec.ofNat 64 lo) n q ↔ lo + 8 ≤ (q - (R - 8#64)).toNat ∧ (q - (R - 8#64)).toNat < lo + 8 + n := by
  have h1 := h.fb
  have hh := h.hi
  have hl' := h.lo
  have hq' := hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff h.noWrap] at hq'
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.off_toNat (by omega)]; omega), h.off_toNat (by omega)]
  unfold InRange at hq
  rw [BitVec.toNat_sub, h1] at hq ⊢
  have := q.isLt
  constructor <;> intro h' <;> omega

theorem findWrite_none {r i : Nat} : ∀ {mem : List Write}, (∀ w ∈ mem, w.r = r → i < w.off ∨ w.off + w.n ≤ i) → findWrite r i mem = none
  | [], _ => rfl
  | w :: ws, h => by
    unfold findWrite
    split
    · rename_i hc
      have := h w (.head _) hc.1
      omega
    · exact findWrite_none fun w' hw' ↦ h w' (.tail _ hw')

/-- A byte of a walk's region that no write covers is as before. -/
theorem region_byte [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d') {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {i : Nat} (hi : i < sz) (hn : ∀ w ∈ S'.mem, w.r = r → i < w.off ∨ w.off + w.n ≤ i) :
    d'.dmem.get? (b + BitVec.ofNat 64 i) = env.mem0.get? (b + BitVec.ofNat 64 i) := by
  have := hm.mem r b sz hb i hi
  unfold memByte at this
  rw [findWrite_none hn] at this
  exact this

theorem and64_self (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

variable [Host] {k : Nat}

/-- **The job's head** (`L583`): fewer than two tasks or threads, to the inline path (`L606`);
else to `POOL`'s test (`3735`). Memory, RSP, the direction flag and `pubKeep` as before. -/
theorem pub_head {k : Nat} (hp : Placed code k) {S : Nat} {R : BitVec 64} {n T : Nat}
    (hF : FrameFit S R) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3728))
    (hrsp : reg st.data .rsp = R) (hrbx : reg st.data .rbx = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hfm : Mapped st.data.dmem (R - 8#64) 2456) (htopo : TopologyAt T st.data.dmem)
    (hTnw : NoWrap (addrOf topologyLabel) topoBytes)
    (hTap : Apart (R - 8#64) 2456 (addrOf topologyLabel) topoBytes) (hT64 : T < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun st' ↦ ((st'.pc = Host.addrOf (k + 3735) ∧ 2 ≤ n ∧ 2 ≤ T) ∨
      (st'.pc = Host.addrOf (k + 3839) ∧ (n < 2 ∨ T < 2))) ∧ st'.data.dmem = st.data.dmem ∧
      reg st'.data .rsp = R ∧ st'.data.df = st.data.df ∧
      ∀ r ∈ pubKeep, reg st'.data r = reg st.data r) st := by
  obtain ⟨perf, eff, hperf, heff, hT, hT1⟩ := TopologyAt.counts htopo
  let env : Env := { Env.ofMachine st.data [(R - 8#64, 2456), (addrOf topologyLabel, topoBytes)]
    with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, ⟨TopologyAt.mapped htopo, hTnw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    obtain rfl : r' = 1 := by omega
    cases h1; cases h2
    exact hTap
  have hm0 : Match env pubS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  have hLp : env.load 1 0 8 = BitVec.ofNat 64 perf :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                  rw [add_ofNat_zero]; exact hperf)
  have hLe : env.load 1 8 8 = BitVec.ofNat 64 eff := eval_load heff
  have c_n : cN2.eval env = decide (n < 2) := by
    show CmpOp.apply .ult .W64 (reg st.data .rbx) (BitVec.ofNat 64 2) = _
    rw [hrbx, ult_apply hn (by decide)]
  have c_T : cT1.eval env = decide (T ≤ 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 1 8 8) (env.load 1 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 1 8 8) (env.load 1 0 8)) (BitVec.ofNat 64 1)) = _
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide), eq_apply (by omega) (by decide)]
    by_cases h1 : eff + perf < 1 <;> by_cases h2 : eff + perf = 1 <;> simp [h1, h2] <;> omega
  obtain ⟨hs0, hm0', hk0, hs1, hm1, hk1⟩ := pA_S
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.reg .rsp = some (.ptr 0 8) →
      S'.mem = [] → keepsAll S' pubKeep = true →
      d.dmem = st.data.dmem ∧ reg d .rsp = R ∧ d.df = st.data.df ∧ ∀ r ∈ pubKeep, reg d r = reg st.data r :=
    fun hm hs hmem hk ↦ ⟨hm.dmem_eq_ro hwf hmem, (hm.regs .rsp _ hs).trans (rsp8 R), hm.df,
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr⟩
  refine walk_then hp pA_eq hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    exact .done _ ⟨.inr ⟨hpc', .inl (of_decide_eq_true hc1)⟩, post hm' hs0 hm0' hk0⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_T] at hc1
    exact .done _ ⟨.inr ⟨hpc', .inr (by have := of_decide_eq_true hc1; omega)⟩, post hm' hs1 hm1 hk1⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_T] at hc1
    rw [c_n] at hc2
    exact .done _ ⟨.inl ⟨hpc', by have := of_decide_eq_false hc2; omega,
      by have := of_decide_eq_false hc1; omega⟩, post hm' hs1 hm1 hk1⟩

/-- **The dispatch lock and the job's words**: from `POOL`'s test to the store that opens the dispatch. -/
theorem pub_lock (hp : NativeRustcX64.Placed code k) {S : Nat} {R it cell p wp : BitVec 64} {T : Nat} {σ : RtState} (hF : SitePlace S R p)
    {n : Nat} (hn : n < 2 ^ 64) {st : MachineState} (hpp : PoolPre p wp T it cell σ st.data.dmem)
    (hfm : Mapped st.data.dmem (R - 8#64) 2456) (hpc : st.pc = Host.addrOf (k + 3735)) (hrsp : reg st.data .rsp = R)
    (hdf : st.data.df = false) (hrbx : reg st.data .rbx = BitVec.ofNat 64 n) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3763) ∧ LockOut R p n st.data.dmem st'.data) st := by
  have hpa := hpp.pool
  set d := st.data.dmem with hd
  have hP : ∀ i < poolBytes, InRange p poolBytes (p + BitVec.ofNat 64 i) := fun i hi ↦ inRange_add (by decide) hi
  have hPS : ∀ i < poolStaticBytes, Statics (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦ .inr (.inl (inRange_add (by decide) hi))
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦ .inr (.inr (inRange_add (by decide) hi))
  let env : Env := renv R st.data [(addrOf poolLabel, poolStaticBytes), (addrOf globalPanicCountLabel, 8), (p, poolBytes)] [1, 2]
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.frame.noWrap⟩, ⟨PoolAt.staticMapped hpa, hF.poolNw⟩, ⟨(PoolAt.noPanic hpa).1, hF.panicNw⟩,
      ⟨(PoolAt.bytes hpa).1, (PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart (R - 8#64) 2456 (addrOf poolLabel) poolStaticBytes := hF.frame.apart (by decide) fun i hi ↦ hF.stat _ (hPS i hi)
    have h02 : Apart (R - 8#64) 2456 (addrOf globalPanicCountLabel) 8 := hF.frame.apart (by decide) fun i hi ↦ hF.stat _ (hGS i hi)
    have h03 : Apart (R - 8#64) 2456 p poolBytes := hF.frame.apart (by decide) fun i hi ↦ (hF.pool _ (hP i hi)).1
    have h31 : Apart p poolBytes (addrOf poolLabel) poolStaticBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (hF.pool _ hin).2 (hPS i hi)
    have h32 : Apart p poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (hF.pool _ hin).2 (hGS i hi)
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
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial ⟨?_, trivial⟩
    show env.load 1 0 8 = p + BitVec.ofInt 64 0
    rw [hLp, add_ofInt_zero]
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 := eval_load (PoolAt.static hpa).2
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt d (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
    rw [add_ofNat_zero]
    exact PoolAt.noPanic hpa)
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (PoolAt.lock hpa)
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 := eval_load (PoolAt.poison hpa)
  have c_pool : cPool.eval env = false := by simp only [cPool, SBool.eval, Sym.eval, hLonce]; decide
  have c_lock : cLock.eval env = true := by simp only [cLock, SBool.eval, Sym.eval, hLlock]; decide
  have c_gpc : cGpc.eval env = false := by simp only [cGpc, SBool.eval, Sym.eval, hLpanic]; decide
  have c_poison : cPoison.eval env = false := by simp only [cPoison, SBool.eval, Sym.eval, hLpoison]; decide
  obtain ⟨hs, hbp, h13, hmem, hwi⟩ := pL_S3
  refine walk_then hp pL_eq hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_pool] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_gpc] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_poison] at hc1; cases hc1
  · rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
    have hb0 : env.regions[0]? = some (R - 8#64, 2456) := rfl
    have hb3 : env.regions[3]? = some (p, poolBytes) := rfl
    have hw : ∀ {o n x : Nat} {v : Sym}, o + n ≤ poolBytes → wroteAt 3 o n v pL.S3.mem = true → v.eval env = BitVec.ofNat 64 x → x < 256 ^ n →
        n ≤ 8 → WordAt d'.dmem (p + BitVec.ofNat 64 o) n x := fun ho hw hv hx hn ↦
      ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm' hb3 ho (wroteAt_get hw) hv hx hn
    refine .done _ ⟨hpc', (hm'.regs .rsp _ hs).trans (rsp8 R), hm'.df.trans hdf, (hm'.regs .rbp _ hbp).trans hLp, hm'.regs .r13 _ h13,
      fun q hq ↦ hm'.kept_ro hwf q hq, fun q hq ↦ ?_, fun i hi hP ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine frame_same hm' hwf hb0 (rs := [3]) hwi (P := fun i ↦ 88 ≤ i ∧ i < 96) (fun i _ hP ↦ findWrite_none ?_)
        (fun hin hP ↦ hq (.inl ((win_iff hF.frame (by decide) (by decide) hin).mpr hP))) fun r hr b sz hb hin ↦ ?_
      · rw [hmem]
        intro w hw hr
        simp only [jobMem, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [show ¬ (3 : Nat) = 0 by decide] at hr
        exact Classical.byContradiction fun h ↦ hP ⟨by simp only at h; omega, by simp only at h; omega⟩
      · rw [List.mem_singleton] at hr; subst hr; rw [hb3] at hb; cases hb
        exact hq (.inr hin)
    · refine region_byte hm' hb3 hi ?_
      rw [hmem]
      intro w hw hr
      unfold PubOff at hP
      simp only [jobMem, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hr ⊢ <;> omega
    · exact hw (o := 512) (v := .ptr 0 712) (by decide) (by rw [hmem]; decide)
        (by show R - 8#64 + BitVec.ofInt 64 712 = _
            rw [ofNat_toNat', show BitVec.ofInt 64 712 = BitVec.ofNat 64 (704 + 8) from rfl, fr_add]) (BitVec.isLt _) (by decide)
    · exact hw (o := 520) (v := .label fixVt) (by decide) (by rw [hmem]; decide) (by rw [ofNat_toNat']; rfl) (BitVec.isLt _) (by decide)
    · exact hw (o := 528) (v := .reg .rbx) (by decide) (by rw [hmem]; decide) hrbx hn (by decide)
    · exact hw (o := 128) (v := .lit 0) (by decide) (by rw [hmem]; decide) rfl (by decide) (by decide)
    · exact hw (o := 384) (v := .lit 0) (by decide) (by rw [hmem]; decide) rfl (by decide) (by decide)
    · exact hw (o := 536) (v := .lit 1) (by decide) (by rw [hmem]; decide) rfl (by decide) (by decide)
    · have h := ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm' hb0 (off := 88) (n := 8) (v := .bin .add .W64 (.load 1 0 8) (.lit 536))
        (x := (p + BitVec.ofNat 64 poolDispatchLock).toNat) (by decide) (wroteAt_get (by rw [hmem]; decide))
        (by show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
            rw [hLp, ofNat_toNat', ProverX64V3Clmul.Trace.add_apply]; rfl) (BitVec.isLt _) (by decide)
      rwa [show (88 : Nat) = 80 + 8 from rfl, fr_add] at h
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1; cases hc1

/-- **The locks' release** (`3793` to `L608`): under `JoinAt` but for the two counts, both locks free and no payload after; memory changed only
in the `Pool`, at the two locks' futex words and the payload's first word. -/
theorem unlock (hp : NativeRustcX64.Placed code k) {S : Nat} {R p : BitVec 64} (hF : SitePlace S R p) {st : MachineState}
    (hlock : WordAt st.data.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 1)
    (hpl : WordAt st.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 5 0) (hpay : WordAt st.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0)
    (hpm : Mapped st.data.dmem p poolBytes) (hpnw : NoWrap p poolBytes) (hnp : NoPanic st.data.dmem)
    (hla : WordAt st.data.dmem (R + BitVec.ofNat 64 80) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat)
    (hfm : Mapped st.data.dmem (R - 8#64) 2456) (hpc : st.pc = Host.addrOf (k + 3793)) (hrsp : reg st.data .rsp = R)
    (hrbp : reg st.data .rbp = p) (hr13 : reg st.data .r13 = 0#64) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3847) ∧ reg st'.data .rsp = R ∧ st'.data.df = st.data.df ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange p poolBytes) ∧
      (∀ i < poolBytes, ¬ ((536 ≤ i ∧ i < 540) ∨ (544 ≤ i ∧ i < 548) ∨ (552 ≤ i ∧ i < 560)) →
        st'.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i)) ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 0 ∧ WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 4 0 ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0) st := by
  have hP : ∀ i < poolBytes, InRange p poolBytes (p + BitVec.ofNat 64 i) := fun i hi ↦ inRange_add (by decide) hi
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦ .inr (.inr (inRange_add (by decide) hi))
  let env : Env := renv R st.data [(p, poolBytes), (addrOf globalPanicCountLabel, 8)] [2]
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.frame.noWrap⟩, ⟨hpm, hpnw⟩, ⟨hnp.1, hF.panicNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart (R - 8#64) 2456 p poolBytes := hF.frame.apart (by decide) fun i hi ↦ (hF.pool _ (hP i hi)).1
    have h02 : Apart (R - 8#64) 2456 (addrOf globalPanicCountLabel) 8 := hF.frame.apart (by decide) fun i hi ↦ hF.stat _ (hGS i hi)
    have h12 : Apart p poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (hF.pool _ hin).2 (hGS i hi)
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm h01
      · exact h12
  have hL88 : env.load 0 88 8 = p + BitVec.ofNat 64 poolDispatchLock := by
    have h := renv_word (st := st.data) (rs := [(p, poolBytes), (addrOf globalPanicCountLabel, 8)]) (ro := [2]) (vars := fun _ ↦ 0) (ret := 0) hla
    exact h.trans (ofNat_toNat' _)
  have hLg : env.load 2 0 8 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
    rw [add_ofNat_zero]; exact hnp)
  have hf4 := WordAt.zero_sub hpl (o := 0) (m := 4) (by decide)
  have hf1 := WordAt.zero_sub hpl (o := 4) (m := 1) (by decide)
  rw [BitVec.add_zero] at hf4
  rw [add_off] at hf1
  have hL544 : env.load 1 544 4 = BitVec.ofNat 64 0 := eval_load hf4
  have hL548 : env.load 1 548 1 = BitVec.ofNat 64 0 := eval_load hf1
  have hL536 : env.load 1 536 4 = BitVec.ofNat 64 1 := eval_load hlock
  have hL552 : env.load 1 552 8 = BitVec.ofNat 64 0 := eval_load hpay
  have hm0 : Match env unlockS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, ?_, hr13, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rbp = p + BitVec.ofInt 64 0
      rw [hrbp, add_ofInt_zero]
    · show env.load 0 88 8 = p + BitVec.ofInt 64 536
      rw [hL88]; rfl
  have c_g : cGpcJ.eval env = false := by simp only [cGpcJ, SBool.eval, Sym.eval, hLg]; decide
  have c_pp : cPanicPoison.eval env = false := by simp only [cPanicPoison, SBool.eval, Sym.eval, hL548]; decide
  have c_pl : cPanicLock.eval env = true := by simp only [cPanicLock, SBool.eval, Sym.eval, hL544]; decide
  have c_l2 : cLock2.eval env = false := by simp only [cLock2, SBool.eval, Sym.eval, hL536]; decide
  have c_np : cNoPay.eval env = true := by simp only [cNoPay, SBool.eval, Sym.eval, hL552]; decide
  obtain ⟨hs, hmem, hwi⟩ := pU_S5
  have hb1 : env.regions[1]? = some (p, poolBytes) := rfl
  refine walk_then hp pU_eq hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_g] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_pp] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_g] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_g] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_l2] at hc; cases hc
  · rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
    have hz : ∀ {o n : Nat}, o + n ≤ poolBytes → n ≤ 8 → wroteAt 1 o n (.lit 0) pU.S5.mem = true → WordAt d'.dmem (p + BitVec.ofNat 64 o) n 0 :=
      fun hon hn hw ↦ ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm' hb1 hon (wroteAt_get hw) (x := 0) rfl (Nat.pow_pos (by decide)) hn
    refine .done _ ⟨hpc', (hm'.regs .rsp _ hs).trans (rsp8 R), hm'.df, fun q hq ↦ hm'.kept_ro hwf q hq, fun q hq ↦ ?_, fun i hi hj ↦ ?_,
      hz (by decide) (by decide) (by rw [hmem]; decide), hz (by decide) (by decide) (by rw [hmem]; decide),
      hz (by decide) (by decide) (by rw [hmem]; decide)⟩
    · refine get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin ↦ ?_
      rw [List.mem_singleton] at hr; subst hr; rw [hb1] at hb; cases hb
      exact hq hin
    · refine region_byte hm' hb1 hi ?_
      rw [hmem]
      intro w hw hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp only at hr ⊢ <;> omega
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_np] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_pl] at hc; cases hc

/-- **The inline path's call** (`L606`): with no output, `L608`; else the trampoline's entry with RDI the job's data (`R + 704`), RSI `0`, RDX the
task count, the return address `L608` in the frame's return slot, and nothing else changed. -/
theorem inline_call (hp : NativeRustcX64.Placed code k) {S : Nat} {R : BitVec 64} (hF : FrameFit S R) {n M w : Nat} (hM : M < 2 ^ 64)
    (hw : w < 2 ^ 64) {st : MachineState} (hfm : Mapped st.data.dmem (R - 8#64) 2456) (hpc : st.pc = Host.addrOf (k + 3839))
    (hrsp : reg st.data .rsp = R) (hrbx : reg st.data .rbx = BitVec.ofNat 64 n) (hr14 : reg st.data .r14 = BitVec.ofNat 64 M)
    (hr15 : reg st.data .r15 = BitVec.ofNat 64 w) :
    Eventually (step1 Host.exe) (fun st' ↦
      (M < w ∧ st'.pc = Host.addrOf (k + 3847) ∧ reg st'.data .rsp = R ∧ st'.data.df = st.data.df ∧ st'.data.dmem = st.data.dmem) ∨
      (w ≤ M ∧ st'.pc = Kraken.label! finishFixupsTrampoline ∧ rspOf st'.data = R - 8#64 ∧ retOf st'.data = Host.addrOf (k + 3847) ∧
        reg st'.data .rdi = R + BitVec.ofNat 64 704 ∧ reg st'.data .rsi = 0#64 ∧ reg st'.data .rdx = BitVec.ofNat 64 n ∧
        st'.data.df = st.data.df ∧ Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange (R - 8#64) 8))) st := by
  let env : Env := renv R st.data [] [] (fun _ ↦ 0) (Host.addrOf (k + 3847)).toBitVec
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have hr1' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env frS st.data := match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ trivial trivial trivial
  have cE : cEmpty.eval env = decide (M < w) := by
    simp only [cEmpty, SBool.eval, Sym.eval, show env.regs .r15 = _ from hr15, show env.regs .r14 = _ from hr14, ult_apply hw hM, eq_apply hw hM]
    by_cases h1 : w < M <;> by_cases h2 : w = M <;> simp [h1, h2] <;> omega
  obtain ⟨hs0, hm0', hs1, hdi, hsi, hdx, hm1, hwi⟩ := pI_S
  refine walk_then hp pI_eq hwf ⟨trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d', pc⟩ ⟨hm', ⟨hc, -⟩, hpc'⟩
    rw [cE] at hc
    exact .done _ (.inl ⟨of_decide_eq_true hc, hpc', (hm'.regs .rsp _ hs0).trans (rsp8 R), hm'.df, hm'.dmem_eq_ro hwf hm0'⟩)
  · rintro ⟨d', pc⟩ ⟨hm', ⟨hc, -⟩, hpc'⟩
    rw [cE] at hc
    have hb0 : env.regions[0]? = some (R - 8#64, 2456) := rfl
    have hsp : rspOf d' = R - 8#64 := (hm'.regs .rsp _ hs1).trans (add_ofInt_zero _)
    refine .done _ (.inr ⟨Nat.le_of_not_lt (of_decide_eq_false hc), hpc'.1, hsp, ?_, (hm'.regs .rdi _ hdi).trans ?_, hm'.regs .rsi _ hsi,
      (hm'.regs .rdx _ hdx).trans hrbx, hm'.df, fun q hq ↦ hm'.kept_ro hwf q hq, fun q hq ↦ ?_⟩)
    · exact hpc'.2
    · show R - 8#64 + BitVec.ofInt 64 712 = _
      rw [show BitVec.ofInt 64 712 = BitVec.ofNat 64 (704 + 8) from rfl, fr_add]
    · refine frame_same hm' hwf hb0 (rs := []) hwi (P := fun i ↦ i < 8) (fun i _ hP ↦ findWrite_none ?_) (fun _ hP ↦ hq hP)
        fun r hr ↦ absurd hr List.not_mem_nil
      rw [hm1]
      intro w hw _
      rw [List.mem_singleton] at hw; subst hw
      simp only at hP ⊢
      omega

end

end ProverX64V3Clmul.Pool.FinishCall.Fix
