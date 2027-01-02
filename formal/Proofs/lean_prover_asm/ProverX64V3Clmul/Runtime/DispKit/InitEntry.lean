module

public import ProverX64V3Clmul.Runtime.DispKit.Threads
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Mono

/-!
# Inline pool dispatches: the dispatch whose test of `POOL` sets the pool up (x86-64)

A dispatch whose caller has not set the pool up (`ProveStateUninit`'s path) cannot start from the
kit's head: `HeadInv`'s pool clause (`PoolPre`) is false while `POOL`'s `Once` word is not `0`. This
module adds, beside the kit's head and lock, the pieces of that path:

- `AtHeadU`, `head_endsU`, `head_stepU`: the head's walk (`HeadCode`) from the head's facts but the pool's
  (`TOPOLOGY`, `IN_TASK`, the frame), to the inline path's head (`AtInlU`) or `POOL`'s test
  (`AtPoolU`), memory changed only at `IN_TASK` and the frame's head bytes and slots (`KeepU`);
- `AtPoolK`, `disp_spec_atK`: the kit's entry at the lock after `POOL`'s setup (`InitCall`'s
  `init_step`): a head `sh` whose data is the setup's memory with `IN_TASK` clear, where `HeadInv`
  holds (its pool clause from the setup, `poolPre_of_init`), and `AtPoolT` at the lock's directive
  from it; then the lock's walk from that directive (`lock_stepT`, `pool_drainAt`) and the kit's
  pool path (`pool_done`) to a stop or the dispatch's end (`AtDoneK`), against `sh`;
- `poolPre_of_init`: `HeadInv`'s pool clause after `PoolInitSpec`, from its post (`PoolAt`,
  `PoolLive`, the pool's memory the runtime's or unmapped at the call and none of the runtime's
  after it), the runtime's live blocks apart after it, and the dispatch's fixed bytes (the statics,
  `IN_TASK`, `WORKER_ID`, the GOT slots) mapped and none of the runtime's at the call;
- `exists_set`: memory with one byte set, the head's data of `AtPoolK`.

The kit's existing statements are unchanged.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero add_ofInt_zero get?_of_unwritten
  apart_of_not_inRange apart_symm)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The bytes the head's walk writes**: `IN_TASK`, the frame's lowest `16` bytes and the site's
slots (`DispW` but the pool's memory and the callees' stack). -/
def HeadW (K : DispSite) (c : DispCtx) (q : BitVec 64) : Prop :=
  q = c.X.it ∨ InRange c.base 16 q ∨ ∃ s ∈ K.slots, InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 q

/-- **What the head's walk did to memory** from the head's `d0` to `d` (`PubKeep` without the
pool's memory): data memory kept; changed only at `IN_TASK` and the frame; the frame but `HeadW`
kept; `IN_TASK` set; the head's slots written. -/
structure KeepU (K : DispSite) (c : DispCtx) (d0 : MachineData) (d : DataMem) : Prop where
  kept : Kept d0.dmem d
  same : SameOutside d0.dmem d (fun q ↦ q = c.X.it ∨ InRange c.base K.fsz q)
  it : d.get? c.X.it = some 1
  frame : ∀ q, ¬ HeadW K c q → InRange c.base K.fsz q → d.get? q = d0.dmem.get? q
  slots : ∀ s ∈ K.hslots, WordAt d (c.base + BitVec.ofNat 64 s.1) s.2.1 (s.2.2.eval c d0).toNat

end

section
variable [Host]

/-- **At the head before the pool's setup**, `n` tasks: `AtHeadK`'s registers, and of `HeadInv`
only what the head's walk reads: the frame's numbers, the frame data memory, apart from `IN_TASK`
and `TOPOLOGY`; `TOPOLOGY` with `T` threads, `IN_TASK` clear. -/
structure AtHeadU (K : DispSite) (k : Nat) (c : DispCtx) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.head)
  rsp : rspOf st.data = c.base + 16#64
  it : K.itS.eval (K.headEnv c st.data) = c.X.it
  cnt : K.nS.eval (K.headEnv c st.data) = BitVec.ofNat 64 n
  nLt : n < 2 ^ 64
  df : st.data.df = false
  nt : ∀ b, K.nt = some b → b.eval (K.headEnv c st.data) = decide (n < 2)
  regs : ∀ r ∈ K.headRegs, reg st.data r.1 = r.2.eval c st.data
  fr : FrameOk K c
  frMapped : Mapped st.data.dmem c.base K.fsz
  frIt : ∀ q, InRange c.base K.fsz q → q ≠ c.X.it
  frTopo : ∀ q, InRange c.base K.fsz q → ¬ InRange (addrOf topologyLabel) topoBytes q
  topo : TopologyAt c.X.T st.data.dmem
  inTask : WordAt st.data.dmem c.X.it 1 0
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  itStatics : ¬ ProverX64V3Clmul.Runtime.Statics c.X.it

/-- **At the inline path's head before the pool's setup**: `AtInl` with `KeepU`. -/
structure AtInlU (K : DispSite) (k : Nat) (c : DispCtx) (rs : List (Reg64 × Sym))
    (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.inl)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : KeepU K c d0 st.data.dmem
  regs : ∀ r ∈ rs, reg st.data r.1 = r.2.eval (K.headEnv c d0)

/-- **At `POOL`'s test before the pool's setup** (directive `s`), two tasks and two threads at
least: `AtPoolT` with `KeepU`, no pool yet. -/
structure AtPoolU (K : DispSite) (rs : List (Reg64 × Sym)) (k : Nat) (c : DispCtx) (s n : Nat)
    (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + s)
  n2 : 2 ≤ n
  T2 : 2 ≤ c.X.T
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : KeepU K c d0 st.data.dmem
  regs : ∀ r ∈ rs, reg st.data r.1 = r.2.eval (K.headEnv c d0)
  dat : ∀ r, K.dataR = some r → reg st.data r = K.e c

/-- **At the lock after `POOL`'s setup** (directive `s`, `n` tasks): a head `sh` for the context
(`AtHeadK`, `HeadInv` among its facts; `sh` need not be a state the run passed through: the site
takes the setup's memory with `IN_TASK` clear) and `AtPoolT` at `s` from its data. -/
structure AtPoolK (K : DispSite) (rs : List (Reg64 × Sym)) (k : Nat) (c : DispCtx) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (s n : Nat) (sh st : MachineState) : Prop where
  head : AtHeadK K k c σc lines n sh
  pool : AtPoolT K s rs k c n sh.data st

end

/-- **Memory with one byte set**: the byte at `a` is `v`, every other byte `d`'s. -/
theorem exists_set (d : DataMem) (a : BitVec 64) (v : UInt8) :
    ∃ d' : DataMem, d'.get? a = some v ∧ ∀ q, q ≠ a → d'.get? q = d.get? q :=
  ⟨d.insert a v, by simp, fun q hq ↦ by simp [Std.ExtHashMap.getElem?_insert, Ne.symm hq]⟩

end

/-! ## The head before the pool's setup -/

public section

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {n : Nat}

/-- **The head's leaves before the pool's setup** (`leaf_post` without the pool): from the head's
data `d`, a state that a leaf passing `leafOk` describes has RSP region `0`'s `16`, `KeepU` and the
registers `rs`. -/
theorem leaf_postU {d : MachineData} (hf : FrameOk K c) (hdf : d.df = false)
    (hit : K.itS.eval (K.headEnv c d) = c.X.it) (hwf : (K.headEnv c d).WFRo)
    {S : SState} (hok : leafOk K rs S = true) {d' : MachineData}
    (hm : Match (K.headEnv c d) S d') :
    rspOf d' = c.base + 16#64 ∧ d'.df = false ∧ KeepU K c d d'.dmem ∧
      ∀ r ∈ rs, reg d' r.1 = r.2.eval (K.headEnv c d) := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hrsp, hwi⟩, hwit⟩, hfw⟩, hsl⟩, hrs⟩ := hok
  set env := K.headEnv c d with henv
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  have hb1 : env.regions[1]? = some (c.X.it, 1) := rfl
  -- Off the frame and `IN_TASK`, memory is the head's.
  have hout : ∀ q, ¬ InRange c.base K.fsz q → q ≠ c.X.it → d'.dmem.get? q = d.dmem.get? q :=
    fun q h0 h1 ↦ get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hb0] at hb; cases hb; exact h0 hin
      · rw [hb1] at hb; cases hb; exact h1 (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin)
  have htop := hf.top
  refine ⟨(hm.regs .rsp _ hrsp).trans (by
      show c.base + BitVec.ofInt 64 16 = c.base + 16#64
      rfl), hm.df.trans hdf, ⟨hm.kept_ro hwf, fun q hq ↦ ?_, ?_, fun q hq hin ↦ ?_, fun s hs ↦ ?_⟩,
    fun r hr ↦ hm.regs r.1 r.2 (hrs r hr)⟩
  · exact hout q (fun h0 ↦ hq (.inr h0)) fun h1 ↦ hq (.inl h1)
  · have := hm.bytesAt_write hb1 (o := 0) (n := 1) (by decide) (wroteAt_get hwit) 0 (by simp)
    simp only [BitVec.add_zero] at this
    rw [this, List.getElem_map, List.getElem_range]
    show some (Sym.byteOf (BitVec.ofNat 64 1) 0) = some 1
    decide
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    have := hm.mem 0 c.base K.fsz hb0 j hj
    unfold memByte at this
    rw [keepsOff_none hfw hj ?_] at this
    · exact this
    · intro ab hab hj'
      simp only [List.mem_cons, List.mem_map] at hab
      rcases hab with rfl | ⟨s, hs, rfl⟩
      · exact hq (.inr (.inl (by
          unfold InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega)))
      · exact hq (.inr (.inr ⟨s, hs, inRange_of_off hj'.1 hj'.2 (by omega)⟩))
  · obtain ⟨⟨hle, hw8⟩, hwr⟩ := hsl s hs
    cases hv : s.2.2.headSym K with
    | none => rw [hv] at hwr; cases hwr
    | some v =>
      rw [hv] at hwr
      have hb := hm.bytesAt_write hb0 hle (wroteAt_get hwr)
      have := wordAt_of_bytesAt' hb (by
        rcases hw8 with h8 | hz
        · rw [h8]; exact (v.eval env).isLt
        · rw [hz] at hv; simp only [DVal.headSym, Option.some.injEq] at hv; subst hv
          show (BitVec.ofNat 64 0).toNat < _
          simp)
      rwa [DVal.headSym_eval hit hv] at this

/-- **The job's environment register** at a head leaf passing `dataROk` (`dat_of_dataROk` from
`AtHeadU`). -/
theorem datU {st : MachineState} (h : AtHeadU K k c n st) {S : SState}
    (hok : dataROk K S = true) {d' : MachineData} (hm : Match (K.headEnv c st.data) S d') :
    ∀ r, K.dataR = some r → reg d' r = K.e c := by
  intro r hr
  unfold dataROk at hok
  rw [hr] at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hok
  rcases hok with hp | ⟨q, hq, hq2, hqr⟩
  · refine (hm.regs r _ hp).trans ?_
    show c.base + BitVec.ofInt 64 (K.data : Int) = c.base + BitVec.ofNat 64 K.data
    rw [BitVec.ofInt_natCast]
  · refine (hm.regs r _ hqr).trans ?_
    show reg st.data q.1 = _
    rw [h.regs q hq, hq2]
    rfl

/-- **The head's ends before the pool's setup** (from `AtHeadU`): from the head, `IN_TASK` clear and
`TOPOLOGY` initialized, to the inline path only with fewer than two tasks or threads (the code adds
`TOPOLOGY`'s counts modulo `2^64`), else to `POOL`'s test. -/
theorem head_endsU (H : HeadCode code K rs) (hp : Placed code k) {st : MachineState}
    (h : AtHeadU K k c n st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (AtInlU K k c rs st.data st' ∧ (n < 2 ∨ c.X.T % 2 ^ 64 < 2)) ∨
      AtPoolU K rs k c H.pool n st.data st') st := by
  have hf := h.fr
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts h.topo
  set env := K.headEnv c st.data with henv
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨h.frMapped, hf.frame_nw⟩, ⟨h.inTask.1, c.X.it.isLt⟩,
        ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped h.topo, h.topoNw⟩, trivial⟩ ?_
    have h01 : Apart c.base K.fsz c.X.it 1 := apart_of_not_inRange (by have := hf.f24; omega)
      (by decide) fun i hi hin ↦ by
        obtain rfl : i = 0 := by omega
        rw [add_ofNat_zero] at hin
        exact h.frIt _ hin rfl
    have h02 : Apart c.base K.fsz (addrOf topologyLabel) topoBytes :=
      apart_of_not_inRange (by have := hf.f24; omega) (by decide) fun i hi hin ↦
        h.frTopo _ hin (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
    have h12 : Apart c.X.it 1 (addrOf topologyLabel) topoBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
        have e := ProverX64V3Clmul.Runtime.eq_of_inRange_one hin
        exact h.itStatics (e ▸ .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
    intro r r' b b' m m' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, DispSite.headEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm h01
      · exact h12
  have hm0 : Match env K.headS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show rspOf st.data = c.base + BitVec.ofInt 64 16
      exact h.rsp
    · show K.itS.eval env = c.X.it + BitVec.ofInt 64 0
      rw [add_ofInt_zero]
      exact h.it
  have hL1 : env.load 1 0 1 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (c.X.it + BitVec.ofNat 64 0) 1 0
    rw [add_ofNat_zero]; exact h.inTask)
  have hL2 : env.load 2 16 4 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0
    exact ProverX64V3Clmul.Runtime.TopologyAt.once h.topo)
  have hLp : env.load 2 0 8 = BitVec.ofNat 64 perf := eval_load (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
    rw [add_ofNat_zero]; exact hperf)
  have hLe : env.load 2 8 8 = BitVec.ofNat 64 eff := eval_load (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff
    exact heff)
  have c_it : cIT.eval env = false := by
    show (!CmpOp.apply .eq .W8 (env.load 1 0 1) (BitVec.ofNat 64 0)) = false
    rw [hL1]; decide
  have c_topo : cTopo.eval env = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 2 16 4) (env.load 2 16 4))
      (BitVec.ofNat 64 0)) = false
    rw [hL2]; decide
  have c_n : H.cN.eval env = decide (n < 2) := by
    cases hK : K.nt with
    | none => exact H.cN_eval hK env n h.nLt h.cnt
    | some b => rw [H.okNt b hK]; exact h.nt b hK
  have c_T := H.cT_eval env perf eff hLp hLe
  obtain ⟨ok2, ok3, ok4⟩ := H.ok
  have hit := h.it
  have hdf := h.df
  have inl : ∀ {S : SState} {st' : MachineState}, leafOk K rs S = true → Match env S st'.data →
      st'.pc = Host.addrOf (k + K.inl) → AtInlU K k c rs st.data st' := fun hok hm hpc ↦ by
    obtain ⟨g1, g2, g3, g4⟩ := leaf_postU hf hdf hit hwf hok hm
    exact ⟨hpc, g1, g2, g3, g4⟩
  refine walk_then hp H.wH hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ h.pc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_it] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_topo] at hc1; cases hc1
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    exact .done _ (.inl ⟨inl ok2 hm' hpc', .inl (of_decide_eq_true hc1)⟩)
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_T] at hc1
    refine .done _ (.inl ⟨inl ok3 hm' hpc', .inr ?_⟩)
    rw [hTT, Nat.add_comm perf eff]
    exact of_decide_eq_true hc1
  · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_T] at hc1
    rw [c_n] at hc2
    have h1 := of_decide_eq_false hc1
    have h2 := of_decide_eq_false hc2
    obtain ⟨g1, g2, g3, g4⟩ := leaf_postU hf hdf hit hwf ok4 hm'
    have hle : (eff + perf) % 2 ^ 64 ≤ eff + perf := Nat.mod_le _ _
    exact .done _ (.inr ⟨hpc', by omega, by omega, g1, g2, g3, g4, datU h H.okD hm'⟩)

/-- **The head before the pool's setup**: `head_endsU` without the inline path's reason. -/
theorem head_stepU (H : HeadCode code K rs) (hp : Placed code k) {st : MachineState}
    (h : AtHeadU K k c n st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtInlU K k c rs st.data st' ∨
      AtPoolU K rs k c H.pool n st.data st') st :=
  (head_endsU H hp h).mono fun _ h' ↦ h'.imp_left And.left

end

/-! ## The entry at the lock after the setup -/

public section

variable [Host] {code : List Directive} {K : DispSite} {k : Nat} {c : DispCtx}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState} {n : Nat} {sh : MachineState}

/-- **From the lock's directive `s` to `drain`'s entry** (`pool_drain` from `AtPoolT`, the lock's
walk from `s`), with `D.cSet` `CLOSED` in `D.cR`. -/
theorem pool_drainAt (D : DispCode code K) (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh)
    {Sd Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSw : Sw + 8 ≤ c.S) (hwake : FutexWakeSpec Sw)
    {s : Nat} {lv : List Leaf} (hw : run code D.jt D.cuts s (lockS K.fsz) = some lv)
    (hok : leavesOk (lockGood K D.rs D.pR D.lim D.kr D.wake0 D.cR D.cSet) lockBad lv = true)
    {st : MachineState} (h : AtPoolT K s D.rs k c n sh.data st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtDrain K k c n Sd sh.data st' ∧
      reg st'.data D.pR = c.X.p ∧
      (D.cSet = true → reg st'.data D.cR = BitVec.ofNat 64 9223372036854775808)) st := by
  have hv : ∀ r ∈ D.rs.filter fun q ↦ !(D.cSet && decide (q.1 = D.cR)), lockV (fun r ↦ reg st.data r) D.cR D.cSet K.lockRegs
      (c.X.p + BitVec.ofNat 64 poolDispatchLock) r.1 = r.2.eval (K.headEnv c sh.data) :=
    fun r hr ↦ by
    obtain ⟨hr, hc⟩ := List.mem_filter.mp hr
    have hc : ¬ (D.cSet && decide (r.1 = D.cR)) = true := Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp hc)
    have hl : r.1 ∉ K.lockRegs := fun hl ↦ (D.lockR hl).2.2 r hr rfl
    unfold lockV
    rw [Bool.eq_false_iff.mpr hc, Bool.cond_false, regIn_false hl, Bool.cond_false]
    exact h.regs r hr
  have hvL : ∀ r ∈ K.lockRegs, lockV (fun r ↦ reg st.data r) D.cR D.cSet K.lockRegs
      (c.X.p + BitVec.ofNat 64 poolDispatchLock) r = c.X.p + BitVec.ofNat 64 poolDispatchLock :=
    fun r hr ↦ by
    have hc : ¬ (D.cSet && decide (r = D.cR)) = true := fun hc ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact (D.lockR hr).2.1 hc
    unfold lockV
    rw [Bool.eq_false_iff.mpr hc, Bool.cond_false, regIn_iff.mpr hr, Bool.cond_true]
  refine Eventually.bind (lock_stepT hp hh hw hok D.okN D.okSl h) fun s1 h1 ↦ ?_
  refine Eventually.bind (D.Wk.step hp hh h.T2 D.okSl D.wS D.okS D.okKr hSw hwake h1)
    fun s2 h2 ↦ ?_
  refine (call_step hp hh h.T2 D.okSl D.okData D.wC D.okC (callRegsOk_but (P := fun r ↦ D.cSet && decide (r = D.cR)) (callRegsOk_krW D.okCR) fun q hq hc ↦ by
      have h2 := D.okCR2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [hc.1, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
      exact h2.2 q hq hc.2) hSd
    hv hvL h2).mono fun _ h3 ↦ ⟨h3.1, h3.2.1, fun hs ↦ ?_⟩
  refine (h3.2.2 D.cR (by simp [krW, hs])).trans ?_
  unfold lockV
  rw [show (D.cSet && decide (D.cR = D.cR)) = true by simp [hs], Bool.cond_true]

/-- **A dispatch from the lock after `POOL`'s setup** (`AtPoolK` at directive `s`, the lock's walk
from `s` checked as `DispCode.okL`), under `drain`'s contract with its stops in `Stp`: to a stop in
`Stp` or the dispatch's end (`AtDoneK`), against the head `sh`. -/
theorem disp_spec_atK {Stp : MachineState → Prop} (D : DispCode code K) (hp : Placed code k)
    {s : Nat} {lv : List Leaf} (hw : run code D.jt D.cuts s (lockS K.fsz) = some lv)
    (hok : leavesOk (lockGood K D.rs D.pR D.lim D.kr D.wake0 D.cR D.cSet) lockBad lv = true)
    {Sd Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSw : Sw + 8 ≤ c.S) (hwake : FutexWakeSpec Sw)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hdrain : CallOrStop Stp (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m'))
    (hpreD : ∀ st', AtDrain K k c n Sd sh.data st' → PreD σc lines st'.data)
    {st : MachineState} (h : AtPoolK K D.rs k c σc lines s n sh st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val sh.data σ' lines' st') st :=
  Eventually.bind (pool_drainAt D hp h.head hSd hSw hwake hw hok h.pool) fun _ h2 ↦
    pool_done D hp h.head hBf hSd hdrain hpreD h2.1 h2.2.1 h2.2.2

end

/-! ## `HeadInv`'s pool clause after the setup -/

public section

variable [Kraken.Labels]

/-- **The pool's facts after `POOL`'s setup** (`HeadInv.pool`), in the setup's memory `d`, the
runtime at `σ'` after it, `σ` and data `m` at the call: from `PoolInitSpec`'s post (`PoolAt`,
`PoolLive`, the pool's memory the runtime's or unmapped at the call and none of the runtime's after
it), the live blocks apart after it (`RtPost`'s `LiveApart`), and the dispatch's fixed bytes (the
statics, `GLOBAL_PANIC_COUNT`, `IN_TASK`, `WORKER_ID`, the GOT slots) data memory and none of the
runtime's at the call. -/
theorem poolPre_of_init {σ σ' : RtState} {p wp it cell : BitVec 64} {T : Nat} {m : MachineData}
    {d : DataMem} (halign : p.toNat % 128 = 0)
    (hclosed : ∃ v, entryClosed ≤ v ∧ WordAt d (p + BitVec.ofNat 64 poolEntry) 8 v)
    (hpool : PoolAt p wp T d) (hlive : PoolLive σ' p wp T d) (hla : LiveApart σ' d)
    (hfresh : ∀ q, PoolMem p wp T d q → (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q)
    (hfix : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨ q = it ∨
      (∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i) →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q) :
    PoolPre p wp T it cell σ' d := by
  have off : ∀ q, PoolMem p wp T d q → (m.dmem.get? q).isSome → ¬ σ.own q → False :=
    fun q hq hm ho ↦ by
      rcases (hfresh q hq).1 with h | h
      · exact ho h
      · rw [Option.isNone_iff_eq_none] at h
        rw [h] at hm
        cases hm
  have offF : ∀ q, PoolMem p wp T d q →
      (DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨ q = it ∨
        (∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i)) → False :=
    fun q hq hx ↦ off q hq (hfix q hx).1 (hfix q hx).2
  have hpw : ((p, poolBytes) : BitVec 64 × Nat) ≠ (wp, workerBytes * T) := fun e ↦ by
    have := (congrArg Prod.snd e : poolBytes = workerBytes * T)
    unfold poolBytes workerBytes at this
    omega
  refine ⟨halign, hclosed, hpool, pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) hla.2.1 hlive.1
      hlive.2.1 hpw, fun q hq ↦ ⟨fun hs ↦ offF q hq (.inl hs), fun hs ↦ offF q hq (.inr (.inl hs))⟩,
    fun hq ↦ offF it hq (.inr (.inr (.inl rfl))),
    fun i hi hq ↦ offF _ hq (.inl (.inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)))),
    fun q hq ↦ (hfresh q hq).2,
    fun l hl i hi hq ↦ offF _ hq (.inr (.inr (.inr ⟨l, hl, i, hi, rfl⟩))), fun i hi ho ↦ ?_,
    fun i h0 hi ho ↦ parker_aligned (by rw [(hlive.2.2.2 i h0 hi).2.2.1 ho]; exact (hlive.2.2.2 i h0 hi).2.2.2)⟩
  obtain ⟨hb, hbw⟩ := hlive.2.2.1 i hi ho
  have hbp : ((threadOf d wp i, threadBytes) : BitVec 64 × Nat) ≠ (p, poolBytes) := fun e ↦
    absurd (congrArg Prod.snd e : threadBytes = poolBytes) (show threadBytes ≠ poolBytes by decide)
  have hlt : (threadOf d wp i).toNat + threadBytes < 2 ^ 64 := (hla.2.2 _ hb).2.2.2.2.2
  refine ⟨?_, fun j hj ↦ ?_⟩
  · unfold NoWrap
    rw [show parkerOf d wp i = threadOf d wp i + BitVec.ofNat 64 threadParker from rfl,
      BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show threadParker < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (by unfold threadParker threadBytes at *; omega)]
    unfold threadParker threadBytes at *
    omega
  · have hqt : InRange (threadOf d wp i) threadBytes (parkerOf d wp i + BitVec.ofNat 64 j) :=
      inRange_parker (ProverX64V3Clmul.Runtime.inRange_add (n := 4) (by decide) hj)
    exact ⟨fun hqp ↦ live_not_both hla hb hlive.1 hbp hqt hqp,
      fun hqw ↦ live_not_both hla hb hlive.2.1 hbw hqt hqw⟩

end

#guard_axioms head_endsU
#guard_axioms disp_spec_atK
#guard_axioms poolPre_of_init

end ProverX64V3Clmul.DispKit
