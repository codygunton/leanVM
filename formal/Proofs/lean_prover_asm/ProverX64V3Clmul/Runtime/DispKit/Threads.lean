module

public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# Inline pool dispatches: a head without a task test, an inline path without a zero test (x86-64)

`parallel::map_collect` inlined in `segments::run`'s `dispatch` (directive `2006`, `ExecuteRunClosure0`
its trampoline) tests only the threads: with fewer than two (`num_threads() < 2`) it calls the closure
on `[0, n)` at once, else it publishes the job. Its head has no test of the task count and its inline
path no test of `n = 0`, which `HeadCode` and `inlOk` expect. This module adds, beside them, the kit's
pieces for such a site:

- `HeadCodeT` (its leaves checked, `headGoodT`/`headBadT`), `head_stepT`: from the head, `2 ≤ n`
  given by the site (`segments.rs:236`: a dispatch has two segments at least), to the inline path's
  head or `POOL`'s test (`AtPoolT`, `AtPool` at a directive `pool`);
- `lock_stepT`, `DispCodeT` (`DispCode` with `HeadCodeT`), `pool_drainT`, `pool_doneT`: `lock_step`,
  `pool_drain` and `pool_done` from `AtPoolT`;
- `inlOkT`, `InlCodeT`, `inl_stepT`, `inl_doneT`: the inline path's walk to the trampoline's call
  with no zero test (`0 < n` given), then `inl_done`'s trampoline branch;
- `disp_specT`: a dispatch, from the head to a stop in `Stp` or the dispatch's end (`AtDoneK`).

The proofs are those of the kit's (`Lock`, `Spec`, `Inl`, `Pub`) with the head's leaf list replaced by
its check; the kit's existing statements are unchanged.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubOff keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCode WakeCodeG)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero add_ofInt_zero writesIn get?_of_unwritten
  apart_of_not_inRange apart_symm)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)

@[expose] public section

/-! ## The head, the inline path: their checks -/

/-- **A head leaf without a task test, checked**: at the inline path's head under the threads' test
`cP` false (`leafOk`), or at `POOL`'s test (`pool`) under `cP` true (`leafOk`, `dataROk`). -/
def headGoodT (K : DispSite) (rs : List (Reg64 × Sym)) (pool : Nat) (cP : SBool) (lf : Leaf) : Bool :=
  (decide (lf.stop = .at K.inl) && decide ((cP, false) ∈ lf.conds) && leafOk K rs lf.S) ||
    (decide (lf.stop = .at pool) && decide ((cP, true) ∈ lf.conds) && leafOk K rs lf.S &&
      dataROk K lf.S)

/-- The head's slow paths: `IN_TASK` set, `TOPOLOGY` not initialized. -/
def headBadT : List (SBool × Bool) := [(cIT, true), (cTopo, true)]

/-- **The inline path's leaves without a zero test**: each the trampoline's call on `[0, n)` (RDI
the environment, RSI `0`, RDX the count `nC`), returning to `tback`, the return address pushed at
region `0`'s `8`, `callRegs` and `tr` kept (`inlOk`'s call leaf without its `cI` condition). -/
def inlOkT (K : DispSite) (tr : List (Reg64 × DVal)) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦
    decide (lf.stop = .call K.tramp K.tback) &&
      decide (lf.S.reg .rdi = some (.ptr 0 K.data)) && decide (lf.S.reg .rsi = some (.lit 0)) &&
      decide (lf.S.reg .rdx = some K.nC) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
      decide (lf.S.mem = [⟨0, 8, 8, .retAddr⟩]) && writesIn [0] lf.S &&
      keepsAll lf.S (K.callRegs.map Prod.fst ++ tr.map Prod.fst)

section
variable [Kraken.Labels]

/-- **A site's head walk without a task test**, from `K.head` (`headS`), its leaves `lv` checked
(`headGoodT`, `headBadT`): `IN_TASK` set or `TOPOLOGY` not initialized refuted; to the inline path,
or to `POOL`'s test (`pool`) under `cP`, which the site proves true exactly with two threads or more. -/
structure HeadCodeT (code : List Directive) (K : DispSite) (rs : List (Reg64 × Sym)) where
  jt : List (Nat × Nat)
  cuts : List Nat
  pool : Nat
  cP : SBool
  lv : List Leaf
  wH : run code jt cuts K.head K.headS = some lv
  cP_eval : ∀ (env : Env) (perf eff : Nat), env.load 2 0 8 = BitVec.ofNat 64 perf →
    env.load 2 8 8 = BitVec.ofNat 64 eff → cP.eval env = decide (2 ≤ (eff + perf) % 2 ^ 64)
  ok : leavesOk (headGoodT K rs pool cP) headBadT lv = true

end

section
variable [Host]

/-- **At `POOL`'s test** (directive `pool`), two tasks and two threads at least: `AtPool` without a
`HeadCode`. -/
structure AtPoolT (K : DispSite) (pool : Nat) (rs : List (Reg64 × Sym)) (k : Nat) (c : DispCtx)
    (n : Nat) (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + pool)
  n2 : 2 ≤ n
  T2 : 2 ≤ c.X.T
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : PubKeep K c K.hslots d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ rs, reg st.data r.1 = r.2.eval (K.headEnv c d0)
  /-- The job's environment in `DispSite.dataR`. -/
  dat : ∀ r, K.dataR = some r → reg st.data r = K.e c

end

section
variable [Kraken.Labels]

/-- **A site's walks to the dispatch's end on the pool's path**, its head without a task test
(`HeadCodeT`): `DispCode`'s fields. -/
structure DispCodeT (code : List Directive) (K : DispSite) where
  rs : List (Reg64 × Sym)
  HT : HeadCodeT code K rs
  jt : List (Nat × Nat)
  cuts : List Nat
  pR : Reg64
  lim : Reg64
  kr : List Reg64
  /-- The register that holds `CLOSED` (`2^63`) for the join's `entry | CLOSED`. -/
  cR : Reg64 := .rdx
  /-- `cR` is set in the lock's walk and kept through the wake loop, `drain`'s call and
  `entry`'s read (else `entry`'s read sets it, or the join writes the literal). -/
  cSet : Bool := false
  wake0 : Nat
  lvL : List Leaf
  wL : run code jt cuts HT.pool (lockS K.fsz) = some lvL
  okL : leavesOk (lockGood K rs pR lim kr wake0 cR cSet) lockBad lvL = true
  R : WakeRegs
  Wk : DispWake code R
  lvS : List Leaf
  wS : run code jt cuts wake0 (wake0S pR) = some lvS
  okS : setupOk R pR lim (krW kr cR cSet) Wk.sysR Wk.head lvS = true
  okKr : krOk R pR (krW kr cR cSet) = true
  lvC : List Leaf
  wC : run code jt cuts Wk.done (callS K.fsz) = some lvC
  okC : callOk pR (krW kr cR cSet) K.back lvC = true
  cl : Nat
  un : Nat
  lockO : Nat
  /-- The release reads the lock's address from the frame word at `lockO` (else it computes it
  from `pR`). -/
  lk : Bool := true
  lvJ : List Leaf
  wJ : run code jt cuts K.back (joinS pR) = some lvJ
  okJ : j0Ok pR kr cl cR cSet lvJ = true
  lvCl : List Leaf
  wCl : run code jt cuts cl (joinS pR) = some lvCl
  okCl : leavesOk (closeGood pR kr un cR) (closeBad cR) lvCl = true
  lvU : List Leaf
  wU : run code jt cuts un (unS K.fsz K.itO lockO pR K.itRegs lk K.lockRegs) = some lvU
  okU : leavesOk (unlockGood K kr) unlockBad lvU = true
  okCR : callRegsOk K rs kr = true
  okData : dataOk K = true
  okN : nOk K rs = true
  okSl : slotsOk K = true
  okHs : hslotsOk K = true
  okIt : itOk K kr = true
  okLo : (!lk || decide ((lockO, 8, DVal.lock) ∈ K.slots)) = true
  okCs : (pR :: kr).all (fun r ↦ calleeSaved r) = true
  /-- With `cSet`, `cR` is callee-saved and none of the registers that the site knows after `drain`'s call. -/
  okCR2 : (!cSet || calleeSaved cR && K.callRegs.all fun q ↦ decide (q.1 ≠ cR)) = true := by decide
  /-- The registers that hold the lock (`DispSite.lockRegs`): each one `drain`'s return knows to
  hold it (`(r, .lock)` among `callRegs`, `r` among `kr`), none `cR` with `cSet`, none a register
  the head's walk names. -/
  okLR : (K.lockRegs.all fun x ↦ knDrain K kr x .lock && !(cSet && decide (x = cR)) &&
    rs.all fun q ↦ decide (q.1 ≠ x)) = true := by decide

/-- **A site's inline path without a zero test and its clear**, with their checks: the inline path
(`inlS` from `K.inl`, `inlOkT`), the clear from the trampoline's return (`K.tback`), the registers
`tr` the inline path keeps, those `itR` that hold `IN_TASK`'s address there (`InlCode` without the
walk from the clear, which no path without a task reaches). -/
structure InlCodeT (code : List Directive) (K : DispSite) (rs : List (Reg64 × Sym)) where
  jt : List (Nat × Nat)
  cuts : List Nat
  /-- The cuts of the clear's walk from `K.tback`. -/
  cutsT : List Nat := cuts
  tr : List (Reg64 × DVal)
  itR : List Reg64
  lvI : List Leaf
  wI : run code jt cuts K.inl (inlS K.fsz) = some lvI
  okI : inlOkT K tr lvI = true
  lvT : List Leaf
  wT : run code jt cutsT K.tback (clrS K itR) = some lvT
  okT : clrOk K tr lvT = true
  okItR : itROk K tr itR = true
  okRs : rsOk K tr rs = true
  okSv : savedOk tr = true
  /-- No register holds the lock (`DispSite.lockRegs`). -/
  okLR : K.lockRegs = [] := by rfl

end

end

/-! ## The proofs -/

public section

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {n : Nat} {sh : MachineState}

/-- **The head without a task test**: from `AtHeadK`, `IN_TASK` clear and `TOPOLOGY` initialized,
with `2 ≤ n` (the site's), to the inline path (fewer than two threads) or `POOL`'s test. -/
theorem head_stepT (H : HeadCodeT code K rs) (hp : Placed code k) {st : MachineState}
    (h : AtHeadK K k c σc lines n st) (hn2 : 2 ≤ n) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtInl K k c rs st.data st' ∧ c.X.T % 2 ^ 64 < 2) ∨
      AtPoolT K H.pool rs k c n st.data st') st := by
  have hI := h.inv
  have hf := hI.fr
  have hpub := hI.pub
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts hpub.topo
  set env := K.headEnv c st.data with henv
  have hS0 : ∀ q, InRange c.base K.fsz q → ¬ c.X.Shared lines st.data.dmem q := fun q hq ↦
    hI.stackX q (hf.frame_stk hq)
  have hitS : c.X.Shared lines st.data.dmem c.X.it :=
    .inr (.inr (.inl (inRange_self _)))
  have hstS : ∀ i < topoBytes,
      c.X.Shared lines st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)))
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨fun i hi' ↦ hI.stkMapped _ (hf.frame_stack hi'), hf.frame_nw⟩,
        ⟨hpub.inTask.1, c.X.it.isLt⟩,
        ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped hpub.topo, hpub.topoNw⟩, trivial⟩ ?_
    have h01 : Apart c.base K.fsz c.X.it 1 := apart_of_not_inRange (by have := hf.f24; omega)
      (by decide) fun i hi hin ↦ by
        obtain rfl : i = 0 := by omega
        rw [add_ofNat_zero] at hin
        exact hS0 _ hin hitS
    have h02 : Apart c.base K.fsz (addrOf topologyLabel) topoBytes :=
      apart_of_not_inRange (by have := hf.f24; omega) (by decide) fun i hi hin ↦ hS0 _ hin (hstS i hi)
    have h12 : Apart c.X.it 1 (addrOf topologyLabel) topoBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
        have e := ProverX64V3Clmul.Runtime.eq_of_inRange_one hin
        exact hpub.itStatics (e ▸ .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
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
    rw [add_ofNat_zero]; exact hpub.inTask)
  have hL2 : env.load 2 16 4 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0
    exact ProverX64V3Clmul.Runtime.TopologyAt.once hpub.topo)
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
  have c_P := H.cP_eval env perf eff hLp hLe
  have hit := h.it
  have hdf := h.df
  have hbad : ∀ x ∈ headBadT, x.1.eval env = !x.2 := by
    intro x hx
    simp only [headBadT, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact c_it
    · exact c_topo
  refine walk_cases hp H.wH hwf (leavesOk_retOk H.ok) h.pc hm0 fun lf hlf st' h' ↦ ?_
  obtain ⟨hm', hcs, hpc'⟩ := h'
  have hg := leaf_good H.ok hbad hlf hcs
  simp only [headGoodT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
  rcases hg with ⟨⟨hst, hc⟩, hok⟩ | ⟨⟨⟨hst, hc⟩, hok⟩, hokD⟩
  · rw [hst] at hpc'
    have hz := mem_of_allOf hcs hc
    rw [c_P] at hz
    have h1 := of_decide_eq_false hz
    obtain ⟨g1, g2, g3, g4, g5⟩ := leaf_post hI hdf hit hwf hok hm'
    refine .done _ (.inl ⟨⟨hpc', g1, g2, g3, g4, g5⟩, ?_⟩)
    rw [hTT, Nat.add_comm perf eff]
    exact Nat.lt_of_not_le h1
  · rw [hst] at hpc'
    have hz := mem_of_allOf hcs hc
    rw [c_P] at hz
    have h2 := of_decide_eq_true hz
    obtain ⟨g1, g2, g3, g4, g5⟩ := leaf_post hI hdf hit hwf hok hm'
    have hle : (eff + perf) % 2 ^ 64 ≤ eff + perf := Nat.mod_le _ _
    exact .done _ (.inr ⟨hpc', hn2, by omega, g1, g2, g3, g4, g5, dat_of_dataROk h hokD hm'⟩)

/-- **The dispatch lock and the job's words** (`lock_step` from `AtPoolT`): from `POOL`'s test at `pool`
with two tasks and two threads, to the wake loop's setup. -/
theorem lock_stepT {pool : Nat} (hp : Placed code k)
    {sh : MachineState} (hh : AtHeadK K k c σc lines n sh)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} {pR lim : Reg64} {kr : List Reg64}
    {wake0 : Nat} {cR : Reg64} {cSet : Bool} (hw : run code jt cuts pool (lockS K.fsz) = some lv)
    (hok : leavesOk (lockGood K rs pR lim kr wake0 cR cSet) lockBad lv = true)
    (hn : nOk K rs = true)
    (hsl : slotsOk K = true) {st : MachineState} (h : AtPoolT K pool rs k c n sh.data st) :
    Eventually (step1 Host.exe)
      (AtLockK K k c pR lim (krW kr cR cSet) wake0 n sh.data
        (lockV (fun r ↦ reg st.data r) cR cSet K.lockRegs
          (c.X.p + BitVec.ofNat 64 poolDispatchLock))) st := by
  have hI := hh.inv
  have hT := h.T2
  have PP := hI.pool hT
  have hpa := PP.pool
  set d0 := sh.data with hd0
  have hf := hI.fr
  have htop := hf.top
  have hS0 : ∀ q, InRange c.base K.fsz q → ¬ c.X.Shared lines d0.dmem q := fun q hq ↦
    hI.stackX q ((hI.fr.frame_stk hq))
  have hpool : ∀ q, PoolMem c.X.p c.X.wp c.X.T d0.dmem q → st.data.dmem.get? q = d0.dmem.get? q :=
    fun q hq ↦ h.pool q hT hq
  have hstat : ∀ q, ProverX64V3Clmul.Runtime.Statics q → st.data.dmem.get? q = d0.dmem.get? q :=
    fun q hq ↦ by
      obtain ⟨a, b, e⟩ := statics_shared hI hT hq
      exact h.keep.shared hI a b e
  have inR : ∀ {a : BitVec 64} {N o i : Nat}, o + i < N → N < 2 ^ 64 →
      InRange a N (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun h1 h2 ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ProverX64V3Clmul.Runtime.inRange_add h2 h1
  have hPSt : ∀ {o i : Nat}, o + i < 12 →
      ProverX64V3Clmul.Runtime.Statics (addrOf poolLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h1 ↦ .inr (.inl (inR h1 (by decide)))
  have hGS : ∀ i < 8, ProverX64V3Clmul.Runtime.Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
  have hPm : ∀ i < poolBytes, InRange c.X.p poolBytes (c.X.p + BitVec.ofNat 64 i) := fun i hi ↦
    ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  have wPool : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d0.dmem (c.X.p + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 o) n v := fun hon hw ↦
    hw.of_agree fun i hi ↦ hpool _ ⟨hT, .inl (inR (by omega) (by decide))⟩
  -- The lock's environment.
  set env := lockEnv K c st.data with henv
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨fun i hi ↦ h.keep.kept _ (hI.stkMapped _ (hf.frame_stack hi)), hf.frame_nw⟩,
        ⟨fun i hi ↦ h.keep.kept _ (ProverX64V3Clmul.Runtime.PoolAt.staticMapped hpa i hi), hI.pub.poolNw⟩,
        ⟨fun i hi ↦ h.keep.kept _ ((ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa).1 i hi), hI.pub.panicNw⟩,
        ⟨fun i hi ↦ h.keep.kept _ ((ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).1 i hi), (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    have h01 : Apart c.base K.fsz (addrOf poolLabel) 12 :=
      apart_of_not_inRange (by have := hf.f24; omega) (by decide) fun i hi hin ↦
        hS0 _ hin (.inr (.inl (by
          have := hPSt (o := 0) (i := i) (by omega); rwa [BitVec.add_zero] at this)))
    have h02 : Apart c.base K.fsz (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by have := hf.f24; omega) (by decide) fun i hi hin ↦
        hS0 _ hin (.inr (.inl (hGS i hi)))
    have h03 : Apart c.base K.fsz c.X.p 640 :=
      apart_of_not_inRange (by have := hf.f24; omega) (by decide) fun i hi hin ↦
        hS0 _ hin (.inl (.inl ⟨hT, hT, .inl (hPm i hi)⟩))
    have h31 : Apart c.X.p 640 (addrOf poolLabel) 12 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        PP.not_statics ⟨hT, .inl hin⟩ (by
          have := hPSt (o := 0) (i := i) (by omega); rwa [BitVec.add_zero] at this)
    have h32 : Apart c.X.p 640 (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        PP.not_statics ⟨hT, .inl hin⟩ (hGS i hi)
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, lockEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr03 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h2
      · exact apart_symm h03
      · exact h31
      · exact h32
  have hLp : env.load 1 0 8 = c.X.p := by
    rw [eval_load (v := c.X.p.toNat) (by
      show WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 0) 8 c.X.p.toNat
      rw [BitVec.add_zero]
      refine hpa.1.of_agree fun i hi ↦ ?_
      have := hstat _ (hPSt (o := 0) (i := i) (by omega))
      rwa [BitVec.add_zero] at this), ProverX64V3Clmul.Trace.ofNat_toNat']
  have hm0 : Match env (lockS K.fsz) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = c.base + BitVec.ofInt 64 16
      exact h.rsp
    · show env.load 1 0 8 = c.X.p + BitVec.ofInt 64 0
      rw [hLp, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 :=
    eval_load (hpa.2.1.of_agree fun i hi ↦ hstat _ (hPSt (o := 8) (by omega)))
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact (ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa).of_agree fun i hi ↦ hstat _ (hGS i hi))
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (wPool (by decide) (ProverX64V3Clmul.Runtime.PoolAt.lock hpa))
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 :=
    eval_load (wPool (by decide) (ProverX64V3Clmul.Runtime.PoolAt.poison hpa))
  have hLlen : env.load 3 584 8 = BitVec.ofNat 64 c.X.T :=
    eval_load (wPool (by decide) (ProverX64V3Clmul.Runtime.PoolAt.workers hpa).2)
  have h24 : 24 * c.X.T < 2 ^ 64 := ProverX64V3Clmul.Runtime.mul24_lt (by
    have := (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  have hTlt : c.X.T < 2 ^ 64 := by omega
  have e24 : wBytes.eval env = BitVec.ofNat 64 (24 * c.X.T) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 2)) = _
    rw [hLlen, ProverX64V3Clmul.Trace.shl_apply _ _ (by decide), ProverX64V3Clmul.Trace.mul_apply,
      ProverX64V3Clmul.Trace.add_ofNat_apply]
    congr 1
    omega
  have and64 : ∀ a : BitVec 64, BinOp.apply .and .W64 a a = a := fun a ↦ by
    apply BitVec.eq_of_toNat_eq
    simp [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  have hbad : ∀ cc ∈ lockBad, cc.1.eval env = !cc.2 := by
    intro cc hcc
    simp only [lockBad, List.mem_cons, List.not_mem_nil, or_false] at hcc
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl
    · show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4))
        (BitVec.ofNat 64 0)) = false
      rw [hLonce]; decide
    · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))
        (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
      rw [hLpanic]; decide
    · show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))
        (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))) (BitVec.ofNat 64 0)) = false
      rw [hLpoison]; decide
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 3 584 8) (env.load 3 584 8))
        (BitVec.ofNat 64 0) = false
      rw [hLlen, and64, ProverX64V3Clmul.Trace.eq_apply hTlt (by decide)]
      simp only [decide_eq_false_iff_not]; omega
    · show (!CmpOp.apply .eq .W64 (wBytes.eval env) (BitVec.ofNat 64 24)) = true
      rw [e24, ProverX64V3Clmul.Trace.eq_apply h24 (by decide)]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 3 536 4) = true
      rw [hLlock]; decide
  -- The good leaf.
  refine walk_cases hp hw hwf (leavesOk_retOk hok) h.pc hm0 fun lf hlf st' h' ↦ ?_
  obtain ⟨hm', hcs, hpc'⟩ := h'
  have hg := leaf_good hok hbad hlf hcs
  simp only [lockGood, lockCore, lockRest, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hsp⟩, hpR⟩, hwi⟩, hpw⟩, w512⟩, w520⟩, w528⟩, w128⟩, w384⟩, w536⟩, hfw⟩, hls⟩, hhs⟩,
    ⟨⟨⟨hlim, w256⟩, hkr⟩, hlr⟩, hcl⟩ := hg
  rw [hstop] at hpc'
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  have hb3 : env.regions[3]? = some (c.X.p, 640) := rfl
  -- A byte of a region no write covers is as before.
  have rbyte : ∀ {r : Nat} {b : BitVec 64} {sz : Nat}, env.regions[r]? = some (b, sz) →
      ∀ {i : Nat}, i < sz → findWrite r i lf.S.mem = none →
        st'.data.dmem.get? (b + BitVec.ofNat 64 i) = st.data.dmem.get? (b + BitVec.ofNat 64 i) :=
    fun hb i hi hn ↦ by
      have := hm'.mem _ _ _ hb i hi
      unfold memByte at this
      rw [hn] at this
      exact this
  have hout : ∀ q, ¬ InRange c.base K.fsz q → ¬ InRange c.X.p 640 q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q h0 h3 ↦
    get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hb0] at hb; cases hb; exact h0 hin
      · rw [hb3] at hb; cases hb; exact h3 hin
  have hw8 : ∀ {o : Nat} {v : Sym} {rr : Nat} {b : BitVec 64} {sz : Nat},
      env.regions[rr]? = some (b, sz) → o + 8 ≤ sz → wroteAt rr o 8 v lf.S.mem = true →
      WordAt st'.data.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
    fun hb ho hw ↦ ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm'.bytesAt_write hb ho (wroteAt_get hw))
  have hkd' : Kept d0.dmem st'.data.dmem := fun q hq ↦ hm'.kept_ro hwf q (h.keep.kept q hq)
  -- The task count.
  have hnS : K.nC.eval env = BitVec.ofNat 64 n :=
    (headSym_eval hI hsl ((Bool.and_eq_true _ _).mp hn).1 h.keep h.regs (fun _ ↦ rfl)
      (Env.base_eq hb0) rfl).trans hh.cnt
  have hnLt := hh.nLt
  refine .done _ ⟨hpc', (hm'.regs .rsp _ hsp).trans (by
      show c.base + BitVec.ofInt 64 16 = c.base + 16#64
      rfl), hm'.df.trans h.df, (hm'.regs pR _ hpR).trans hLp, (hm'.regs lim _ hlim).trans e24,
    fun r hr ↦ ?_, ?_⟩
  · -- `kr` kept but the lock's registers, which hold the lock; with `cSet`, `cR` `CLOSED`
    unfold lockV
    by_cases hc : (cSet && decide (r = cR)) = true
    · rw [hc, Bool.cond_true]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hs, rfl⟩ := hc
      simp only [hs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcl
      exact hm'.regs _ _ hcl
    · rw [Bool.eq_false_iff.mpr hc, Bool.cond_false]
      by_cases hl : r ∈ K.lockRegs
      · rw [regIn_iff.mpr hl, Bool.cond_true]
        have hrl : lf.S.reg r = some (.bin .add .W64 (.load 1 0 8) (.lit 536)) :=
          of_decide_eq_true (List.all_eq_true.mp hlr r hl)
        refine (hm'.regs r _ hrl).trans ?_
        show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
        rw [ProverX64V3Clmul.Trace.add_apply, hLp]; rfl
      · rw [regIn_false hl, Bool.cond_false]
        refine reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkr
          (List.mem_filter.mpr ⟨?_, by rw [regIn_false hl]; rfl⟩)
        unfold krW at hr
        split at hr
        · rcases List.mem_cons.mp hr with rfl | hr
          · simp_all
          · exact hr
        · exact hr
  -- Memory.
  have hitF : ¬ InRange c.base K.fsz c.X.it := fun hin ↦ hS0 _ hin (shared_it rfl)
  have hitP : ¬ InRange c.X.p 640 c.X.it := fun hin ↦ PP.itApart ⟨hT, .inl hin⟩
  refine ⟨⟨hkd', fun q hq ↦ ?_, (hout _ hitF hitP).trans h.keep.it, fun q hq hin ↦ ?_,
    fun s hs ↦ ?_⟩, fun i hi hn ↦ ?_, fun q hq ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- same
    refine (hout q (fun h0 ↦ hq (.inr (.inl h0))) fun h3 ↦ hq (.inr (.inr (.inl ⟨hT, hT, .inl h3⟩)))).trans
      (h.keep.same q hq)
  · -- the frame off `DispW`
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    refine (rbyte hb0 hj (keepsOff_none hfw hj ?_)).trans (h.keep.frame _ hq hin)
    intro ab hab hj'
    simp only [List.mem_cons, List.mem_map] at hab
    rcases hab with rfl | ⟨s, hs, rfl⟩
    · exact hq (.inr (.inl (inRange_of_lt _ hj'.2)))
    · exact hq (.inr (.inr (.inl ⟨s, (List.mem_filter.mp hs).1,
        inRange_of_off hj'.1 hj'.2 (by omega)⟩)))
  · -- the slots
    have hsl' := List.all_eq_true.mp hsl s hs
    simp only [decide_eq_true_eq] at hsl'
    by_cases hh' : s ∈ K.hslots
    · have hun := List.all_eq_true.mp hhs s hh'
      refine (h.keep.slots s hh').of_agree fun i hi ↦ ?_
      rw [add_add_ofNat]
      refine rbyte hb0 (by omega) ?_
      have := List.all_eq_true.mp hun i (List.mem_range.mpr hi)
      exact Option.isNone_iff_eq_none.mp this
    · have hls' := List.all_eq_true.mp hls s (List.mem_filter.mpr ⟨hs, by simp [hh']⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hls'
      obtain ⟨hw8z, hwr⟩ := hls'
      unfold lockSlotOk at hwr
      cases hv : s.2.2.lockSym with
      | none =>
        rw [hv] at hwr
        simp only [Bool.or_eq_true] at hwr
        rcases hwr with hwr | hwr
        · -- `IN_TASK`'s address, from a register that holds it at `POOL`'s test
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hwr
          obtain ⟨hit, q, hq, hqS, hwq⟩ := hwr
          have h8 : s.2.1 = 8 := hw8z.resolve_right (by rw [hit]; decide)
          have hb := hm'.bytesAt_write hb0 (o := s.1) (n := s.2.1) (by omega) (wroteAt_get hwq)
          have hval : (Sym.reg q.1).eval env = s.2.2.eval c d0 := by
            rw [hit]
            show reg st.data q.1 = c.X.it
            rw [h.regs q hq, hqS]
            exact hh.it
          have := wordAt_of_bytesAt' hb (by rw [h8]; exact ((Sym.reg q.1).eval env).isLt)
          rwa [hval] at this
        · -- a register kept from the head, which `POOL`'s test still holds
          cases hk : s.2.2.keptReg with
          | none => rw [hk] at hwr; simp at hwr
          | some r =>
            rw [hk] at hwr
            simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hwr
            obtain ⟨⟨q, hr, hq⟩, hwq⟩ := hwr
            subst hq
            have hd : s.2.2 = .kept r := DVal.keptReg_eq hk
            have h8 : s.2.1 = 8 := hw8z.resolve_right (by rw [hd]; intro hz; cases hz)
            have hb := hm'.bytesAt_write hb0 (o := s.1) (n := s.2.1) (by omega) (wroteAt_get hwq)
            have hval : (Sym.reg r).eval env = s.2.2.eval c d0 := by
              rw [hd]
              show reg st.data r = reg d0 r
              exact h.regs _ hr
            have := wordAt_of_bytesAt' hb (by rw [h8]; exact ((Sym.reg r).eval env).isLt)
            rwa [hval] at this
      | some v =>
        rw [hv] at hwr
        have hb := hm'.bytesAt_write hb0 (o := s.1) (n := s.2.1) (by omega) (wroteAt_get hwr)
        have hval : v.eval env = s.2.2.eval c d0 := by
          cases hd : s.2.2 <;> rw [hd] at hv <;> simp only [DVal.lockSym, Option.some.injEq,
            reduceCtorEq] at hv <;> subst hv
          · show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
            rw [ProverX64V3Clmul.Trace.add_apply, hLp]; rfl
          · rfl
        have := wordAt_of_bytesAt' hb (by
          rcases hw8z with h8 | hz
          · rw [h8]; exact (v.eval env).isLt
          · rw [hz] at hv; simp only [DVal.lockSym, Option.some.injEq] at hv; subst hv
            show (BitVec.ofNat 64 0).toNat < _
            simp)
        rwa [hval] at this
  · -- the `Pool` off the publication's offsets
    refine (rbyte hb3 hi (keepsOff_none hpw hi ?_)).trans (hpool _ ⟨hT, .inl (hPm i hi)⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    unfold PubOff at hn
    rintro ab (rfl | rfl | rfl | rfl | rfl) <;> simp only <;> omega
  · -- the workers' array
    have hnP : ¬ InRange c.X.p 640 q := fun hin ↦
      ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2
        (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2 hq hin
    exact (hout q (fun h0 ↦ hS0 q h0 (.inl (.inl ⟨hT, hT, .inr (.inl hq)⟩))) hnP).trans
      (hpool q ⟨hT, .inr (.inl hq)⟩)
  · have hd : K.dataSym.eval env = K.e c := by
      unfold DispSite.dataSym
      cases hr : K.dataR with
      | some r => exact h.dat r hr
      | none =>
        show c.base + BitVec.ofInt 64 (K.data : Int) = c.base + BitVec.ofNat 64 K.data
        rw [BitVec.ofInt_natCast]
    have := hw8 (o := 512) (v := K.dataSym) hb3 (by decide) w512
    rwa [hd] at this
  · exact hw8 (o := 520) (v := .label K.vt) hb3 (by decide) w520
  · have := hw8 (o := 528) (v := K.nC) hb3 (by decide) w528
    rwa [hnS, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt] at this
  · exact hw8 (o := 128) (v := .lit 0) hb3 (by decide) w128
  · exact hw8 (o := 256) (v := .lit 0) hb3 (by decide) w256
  · exact hw8 (o := 384) (v := .lit 0) hb3 (by decide) w384
  · exact wordAt_of_bytesAt' (x := BitVec.ofNat 64 1) (n := 4)
      (hm'.bytesAt_write hb3 (o := 536) (v := .lit 1) (by decide) (wroteAt_get w536)) (by decide)

/-- **The inline path without a zero test** (`inl_step`'s call leaf), `0 < n`: from its head to
the trampoline's entry on `[0, n)`, `tr` kept. -/
theorem inl_stepT (hp : Placed code k) (hh : AtHeadK K k c σc lines n sh) (hn0 : 0 < n)
    (hsl : slotsOk K = true) (hhs : hslotsOk K = true) (hn : nOk K rs = true)
    (hcr : rsOk K K.callRegs rs = true) {tr : List (Reg64 × DVal)} (htr : rsOk K tr rs = true)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts K.inl (inlS K.fsz) = some lv) (hok : inlOkT K tr lv = true) {st : MachineState}
    (h : AtInl K k c rs sh.data st) :
    Eventually (step1 Host.exe) (fun st' ↦
      AtTramp K k c n sh.data st' ∧ ∀ r ∈ tr, reg st'.data r.1 = r.2.eval c sh.data) st := by
  have hI := hh.inv
  have hf := hI.fr
  have := hf.top; have := hf.f24
  have hkd : ∀ q, K.Stk c q → (st.data.dmem.get? q).isSome := fun q hq ↦
    h.keep.kept _ (hI.stkMapped q hq)
  let env : Env := Env.ofMachine st.data [(c.base, K.fsz)] (fun _ ↦ 0)
    (Host.addrOf (k + K.tback)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦ hkd _ (hf.frame_stack hi), hf.frame_nw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match env (inlS K.fsz) st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st.data .rsp = c.base + BitVec.ofInt 64 16
    exact h.rsp, trivial⟩ trivial trivial trivial
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  simp only [nOk, Bool.and_eq_true, List.all_eq_true] at hn
  have hnS : K.nC.eval env = BitVec.ofNat 64 n :=
    (headSym_eval hI hsl hn.1 h.keep h.regs (fun _ ↦ rfl) (Env.base_eq hb0) rfl).trans hh.cnt
  have hcv := rs_val hcr hh.it h.regs
  have htv := rs_val htr hh.it h.regs
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) h.pc hm0 fun lf hlf st' h' ↦ ?_
  · have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm', -, hpc'⟩ := h'
  have hl := List.all_eq_true.mp hok lf hlf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨hst, hdi⟩, hsi⟩, hdx⟩, hsp⟩, hmem⟩, hwi⟩, hkeep⟩ := hl
  rw [hst] at hpc'
  obtain ⟨hpc1, hret1⟩ := hpc'
  have hs : SameOutside st.data.dmem st'.data.dmem (InRange c.base 16) := fun q hq ↦ by
    by_cases hin : InRange c.base K.fsz q
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
      have := hm'.mem 0 c.base K.fsz hb0 j hj
      unfold memByte at this
      rw [hmem] at this
      have hj16 : ¬ (8 ≤ j ∧ j < 8 + 8) := fun h' ↦ hq (inRange_of_lt _ (by omega))
      simp only [findWrite, true_and, hj16, ite_false] at this
      exact this
    · exact get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin' ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hin hin'
  have hret := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
    (hm'.bytesAt_write hb0 (o := 8) (n := 8) (v := .retAddr) (by have := hf.f24; omega)
      (wroteAt_get (by rw [hmem]; decide)))
  have kp : ∀ r ∈ K.callRegs.map Prod.fst ++ tr.map Prod.fst, reg st'.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr
  refine .done _ ⟨⟨hpc1, (hm'.regs .rsp _ hsp).trans (by
      show c.base + BitVec.ofInt 64 8 = c.base + 8#64; rfl),
    hret, hret1, (hm'.regs .rdi _ hdi).trans (by
      show c.base + BitVec.ofInt 64 (K.data : Int) = c.base + BitVec.ofNat 64 K.data
      rw [BitVec.ofInt_natCast]), (hm'.regs .rsi _ hsi).trans rfl,
    (hm'.regs .rdx _ hdx).trans hnS, hn0,
    hm'.df.trans h.df,
    h.keep.of_low hI hsl (fun s hs' ↦ of_decide_eq_true (List.all_eq_true.mp hhs s hs'))
      (hm'.kept_ro hwf) hs,
    fun q hT hq ↦ (hs q fun h16 ↦ hI.stackX q ((hI.fr.frame_stk (low_frame hI.fr h16)))
      (.inl (.inl ⟨hT, hq⟩))).trans (h.pool q hT hq),
    fun r hr ↦ (kp r.1 (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).trans (hcv r hr)⟩,
    fun r hr ↦ (kp r.1 (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).trans (htv r hr)⟩

/-- The lock registers' checks (`DispCodeT.okLR`), one register at a time. -/
theorem DispCodeT.lockR (D : DispCodeT code K) {x : Reg64} (hx : x ∈ K.lockRegs) :
    knDrain K D.kr x .lock = true ∧ ¬ (D.cSet = true ∧ x = D.cR) ∧ ∀ q ∈ D.rs, q.1 ≠ x := by
  have h := List.all_eq_true.mp D.okLR x hx
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, fun ⟨h1, h2⟩ ↦ ?_, h.2⟩
  have h3 := h.1.2
  rw [h1, h2] at h3
  simp at h3

/-- **From `POOL`'s test to `drain`'s entry** (`pool_drain` for `DispCodeT`), with `D.cSet` `CLOSED` in `D.cR`. -/
theorem pool_drainT (D : DispCodeT code K) (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh)
    {Sd Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSw : Sw + 8 ≤ c.S) (hwake : FutexWakeSpec Sw)
    {st : MachineState} (h : AtPoolT K D.HT.pool D.rs k c n sh.data st) :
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
  refine Eventually.bind (lock_stepT hp hh D.wL D.okL D.okN D.okSl h) fun s1 h1 ↦ ?_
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

/-- **The pool's path after the publication** (`pool_done` for `DispCodeT`): from `drain`'s entry, under `drain`'s contract with
its stops in `Stp`, to a stop in `Stp` or the dispatch's end. -/
theorem pool_doneT {Stp : MachineState → Prop} (D : DispCodeT code K) (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} {Sd : Nat}
    (hSd : Sd + drainFrame + 8 ≤ c.S)
    (hdrain : CallOrStop Stp (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m'))
    (hpre : ∀ st', AtDrain K k c n Sd sh.data st' → PreD σc lines st'.data) {md : MachineState}
    (hd : AtDrain K k c n Sd sh.data md) (hpR : reg md.data D.pR = c.X.p)
    (hcR : D.cSet = true → reg md.data D.cR = BitVec.ofNat 64 9223372036854775808) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val sh.data σ' lines' st') md := by
  have hI := hh.inv
  have hT := hd.T2
  have PP := hI.pool hT
  have hsl := D.okSl
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f24; have := hf.S8
  have hPre := hpre md hd
  obtain ⟨dm, pcm⟩ := md
  have hpc0 : pcm = Kraken.label! drainLabel := hd.pc
  subst hpc0
  refine Eventually.bind (hdrain dm ⟨hd.pre, hPre⟩) fun st h ↦ ?_
  rcases h with ⟨hpc, hrsp, hpost⟩ | hstop
  swap
  · exact .done _ (.inl hstop)
  obtain ⟨hsv, hdf, σ', lines', hst, hso, hval⟩ := hpost
  have hrdi : reg dm .rdi = c.X.p := hd.rdi
  rw [hrdi] at hso
  refine Eventually.bind (join_step hp hh hT D.okSl D.okIt
    (fun hl ↦ by simpa [hl] using D.okLo) (fun r hr ↦ (D.lockR hr).1) D.okCs D.wJ
    D.okJ D.wCl D.okCl D.wU D.okU hSd hd hpR hcR (fun hs ↦ by
      have h2 := D.okCR2
      simp only [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
      exact h2.1) hBf hpc hrsp hsv hdf hso) fun st' h' ↦
      .done _ (.inr ⟨σ', lines', ?_⟩)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := h'
  have hS0 : ∀ q, K.Stk c q → ¬ c.X.Shared lines sh.data.dmem q := hI.stackX
  have hjoin : ∀ q, q ≠ c.X.it → ¬ InRange c.X.p poolBytes q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦
    e6 q fun hx ↦ hx.elim h1 h2
  have hstk : ∀ q, K.Stk c q → q ≠ c.X.it ∧ ¬ InRange c.X.p poolBytes q := fun q hq ↦
    ⟨fun e ↦ hS0 q hq (shared_it e), fun hp ↦ hS0 q hq (.inl (.inl ⟨hT, hT, .inl hp⟩))⟩
  have hdrainK : ∀ {q : BitVec 64},
      (c.X.Fixed sh.data.dmem q ∧ ¬ InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q) ∨
        (K.Stk c q ∧ c.base.toNat + 8 ≤ q.toNat) →
        st.data.dmem.get? q = dm.dmem.get? q :=
    fun hq ↦ drain_keeps hh hT hSd hd.rsp hd.keep.kept hBf hso hq
  refine done_of (sh := sh) hd.keep.kept hd.keep.same hd.keep.frame hst hsv.2 hso
    (fun q hq ↦ callee_low hf hd.rsp hSd hq) (fun q hq ↦ ⟨hT, counter_pool hq⟩) hval e5 e6
    (fun q hq ↦ hq.elim (fun e ↦ .inl e) fun hp ↦ .inr (.inr (.inl ⟨hT, hT, .inl hp⟩)))
    (fun q hq _ ↦ e6 q fun hx ↦ hx.elim (fun e ↦ hq (.inl e))
      fun hp ↦ hq (.inr (.inr (.inr (.inl ⟨hT, hT, .inl hp⟩))))) (fun s hs ↦ ?_) e7 (fun _ ↦ e8)
    (fun _ q hq ↦ ?_) e1 e2 e3 e4
  · have hs' := of_decide_eq_true (List.all_eq_true.mp D.okHs s hs)
    have hsl8 := of_decide_eq_true (List.all_eq_true.mp hsl s hs')
    refine (hd.keep.slots s hs').of_agree fun i hi ↦ ?_
    rw [add_add_ofNat]
    obtain ⟨f1, f2, f3⟩ := frame_hi hf (o := s.1 + i) (by omega) (by omega)
    exact (hjoin _ (hstk _ f1).1 (hstk _ f1).2).trans
      (call_keeps hh hBf hd.keep.kept hso (fun q hq ↦ callee_low hf hd.rsp hSd hq)
        (fun q hq ↦ ⟨hT, counter_pool hq⟩) f1 f2 f3)
  · have hnp : ¬ InRange c.X.p poolBytes q := fun hin ↦
      ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers
        (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
        (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hq hin
    have hni : q ≠ c.X.it := fun he' ↦ PP.itApart ⟨hT, .inr (.inl (he' ▸ hq))⟩
    rw [hjoin q hni hnp, hdrainK (.inl ⟨.inl ⟨hT, hT, .inr (.inl hq)⟩, fun hc ↦ hnp (counter_pool hc)⟩)]
    exact hd.arr q hq
/-- **The inline path without a zero test** (`InlCodeT`), `0 < n`: from its head, under the
trampoline's contract with its stops in `Stp`, to a stop in `Stp` or the dispatch's end. -/
theorem inl_doneT {Stp : MachineState → Prop} (D : DispCodeT code K) (I : InlCodeT code K D.rs)
    (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh) (hn0 : 0 < n)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} {Si : Nat}
    (hSi : Si + 8 ≤ c.S)
    (htr : CallOrStop Stp (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val))
    (hpre : ∀ st', AtTramp K k c n sh.data st' → PreI σc lines st'.data)
    {st : MachineState}
    (h : AtInl K k c D.rs sh.data st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val sh.data σ' lines' st') st := by
  have hI := hh.inv
  have hsl := D.okSl
  have hf := hI.fr
  have hrs : rsOk K K.callRegs D.rs = true := List.all_eq_true.mpr fun r hr ↦ by
    have := List.all_eq_true.mp D.okCR r hr
    simp only [Bool.and_eq_true] at this
    have h2 := this.2
    revert h2
    cases r.2.headSym K with
    | some s => exact id
    | none =>
      intro h2
      have h3 : (decide (r.2 = DVal.lock) && regIn K.lockRegs r.1) = true := h2
      rw [I.okLR] at h3
      simp [regIn] at h3
  have := hf.lo; have := hf.top; have := hf.f24; have := hf.S8; have := hf.al
  have hS0 : ∀ q, K.Stk c q → ¬ c.X.Shared lines sh.data.dmem q := hI.stackX
  have hhs : ∀ s ∈ K.hslots, s ∈ K.slots := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp D.okHs s hs)
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8 := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp hsl s hs)
  have hfrIt : ∀ {o : Nat}, o < K.fsz → c.base + BitVec.ofNat 64 o ≠ c.X.it := fun ho e ↦
    hS0 _ (hI.fr.frame_stack ho) (shared_it e)
  have hstat : ∀ {d : DataMem} {sl : List (Nat × Nat × DVal)}, PubKeep K c sl sh.data d →
      ∀ {q : BitVec 64}, 2 ≤ c.X.T → ProverX64V3Clmul.Runtime.Statics q →
        d.get? q = sh.data.dmem.get? q := fun hk _ hT hq ↦ by
    obtain ⟨a, b, e⟩ := statics_shared hI hT hq
    exact hk.shared hI a b e
  refine Eventually.bind (inl_stepT hp hh hn0 hsl D.okHs D.okN hrs I.okRs I.wI I.okI h) fun s1 h1 ↦ ?_
  obtain ⟨ht, htr1⟩ := h1
  have hPre := hpre s1 ht
  obtain ⟨dm, pcm⟩ := s1
  have hpc0 : pcm = Kraken.label! K.tramp := ht.pc
  subst hpc0
  have hkm : Kept sh.data.dmem dm.dmem := ht.keep.kept
  have hcell : WordAt dm.dmem c.X.cell 8 c.X.w0 := hI.pub.cellW.of_agree fun i hi ↦ by
    have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) :=
      ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
    exact ht.keep.shared hI (.inr (.inr (.inr hin)))
      (fun hm ↦ (hI.pool hm.1).cellApart i hi hm.2) fun he' ↦ hI.pub.itCell (he' ▸ hin)
  have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  refine Eventually.bind (htr dm ⟨ht.rdi, ht.rsi, ht.rdx, ht.pos,
    stackOk_of hf ht.rsp hSi (fun q hq ↦ hkm q (hI.stkMapped q hq)),
    by rw [ht.rsp, hbase]; omega, ht.df, hcell, hI.pub.w0, hPre⟩)
    fun s2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hstop
  swap
  · exact .done _ (.inl hstop)
  obtain ⟨hsv, hdf2, σ', lines', hst, hso, hval⟩ := hpost
  have hcallS : ∀ q, scratch dm Si q → K.Stk c q := fun q hq ↦
    (callee_low hf ht.rsp hSi hq).elim (fun h ↦ hf.frame_stk (low_frame hf h))
      fun h ↦ (hf.out_stack h).1
  have hfr2 : ∀ {o : Nat}, 16 ≤ o → o < K.fsz →
      s2.data.dmem.get? (c.base + BitVec.ofNat 64 o) = dm.dmem.get? (c.base + BitVec.ofNat 64 o) :=
    fun h16 ho ↦ by
      obtain ⟨f1, f2, f3⟩ := frame_hi hf h16 ho
      exact call_keeps hh hBf hkm hso (fun q hq ↦ callee_low hf ht.rsp hSi hq)
        (fun _ hq ↦ hq.elim) f1 f2 f3
  have hsl2 : ∀ s ∈ K.hslots, WordAt s2.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1
      (s.2.2.eval c sh.data).toNat := fun s hs ↦ (ht.keep.slots s hs).of_agree fun i hi ↦ by
    rw [add_add_ofNat]
    have := hsl8 s (hhs s hs)
    exact hfr2 (by omega) (by omega)
  have hff2 : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      s2.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
        sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := fun o hf i hi ↦ by
    have hf' := hf
    simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
    rw [hfr2 (by omega) (by omega)]
    exact frame_same hI ht.keep (by omega) (by omega) (offSlots_of_free hI.fr hsl hf hi)
  have hsl2' : ∀ s ∈ K.hslots, s.2.1 = 8 → WordAt s2.data.dmem (c.base + BitVec.ofNat 64 s.1) 8
      (s.2.2.eval c sh.data).toNat := fun s hs h8 ↦ by rw [← h8]; exact hsl2 s hs
  have hregs2 : ∀ r ∈ I.tr, reg s2.data r.1 = r.2.eval c sh.data := fun r hr ↦
    (hsv.1 r.1 (List.all_eq_true.mp I.okSv r hr)).trans (htr1 r hr)
  have hrsp2' : rspOf s2.data = c.base + 16#64 := by
    rw [hrsp2, ht.rsp, BitVec.add_assoc]
    rfl
  refine Eventually.bind (clear_step hp hh I.okItR I.wT I.okT (hpc2.trans ht.retA) hrsp2'
    (fun hq ↦ call_mapped hh hkm hsv.2 hq) (fun h ↦ itW_of hh h hsl2' hff2) hregs2 hsl2' hff2)
    fun s3 h3 ↦ .done _ (.inr ⟨σ', lines', ?_⟩)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h3
  have hpa : 2 ≤ c.X.T → (PoolAt c.X.p c.X.wp c.X.T s3.data.dmem ∧
      ∃ v, entryClosed ≤ v ∧ WordAt s3.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
      ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → s3.data.dmem.get? q = sh.data.dmem.get? q :=
    fun hT ↦ pool_of_agree hh hT fun q hq ↦ by
      have PP := hI.pool hT
      rcases hq with hq | hq
      · rw [e6 q fun e ↦ PP.itApart (e ▸ hq),
          call_keeps_fixed hh hBf hkm hso hcallS (.inl ⟨hT, hq⟩) (fun h ↦ h)]
        exact ht.pool q hT hq
      · rw [e6 q fun e ↦ hI.pub.itStatics (e ▸ hq),
          call_keeps_fixed hh hBf hkm hso hcallS (.inr (.inr (.inl hq))) (fun h ↦ h)]
        exact hstat ht.keep hT hq
  exact done_of (sh := sh) hkm ht.keep.same ht.keep.frame hst hsv.2 hso
    (fun q hq ↦ callee_low hf ht.rsp hSi hq) (fun _ hq ↦ hq.elim) hval e5 e6 (fun q hq ↦ .inl hq)
    (fun q hq _ ↦ e6 q fun e ↦ hq (.inl e))
    (fun s hs ↦ (hsl2 s hs).of_agree fun i hi ↦ by
      have := hsl8 s (hhs s hs)
      rw [add_add_ofNat]
      exact e6 _ (hfrIt (by omega)))
    e7 (fun hT ↦ (hpa hT).1) (fun hT ↦ (hpa hT).2) e1 e2 (e3.trans hdf2) e4

/-- **A dispatch with a head without a task test and an inline path without a zero test**, `2 ≤ n`
(the site's): from the head, under `drain`'s contract on the published job and the trampoline's, each
in `DispPost`'s shape and stopping only in `Stp`, to a stop in `Stp` or the dispatch's end (as
`DispSpecKIn`). -/
theorem disp_specT {Stp : MachineState → Prop} (D : DispCodeT code K) (I : InlCodeT code K D.rs)
    (hp : Placed code k) {Sd Si Sw : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S)
    (hSw : Sw + 8 ≤ c.S) (hwake : FutexWakeSpec Sw) {st : MachineState}
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines st.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hdrain : CallOrStop Stp (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m'))
    (hpreD : ∀ st', AtDrain K k c n Sd st.data st' → PreD σc lines st'.data)
    (htr : CallOrStop Stp (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val))
    (hpreI : ∀ st', AtTramp K k c n st.data st' → PreI σc lines st'.data)
    (hn2 : 2 ≤ n) (hh : AtHeadK K k c σc lines n st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val st.data σ' lines' st') st := by
  refine Eventually.bind (head_stepT D.HT hp hh hn2) fun s1 h1 ↦ ?_
  rcases h1 with ⟨hi, -⟩ | hpl
  · exact inl_doneT D I hp hh (by omega) hBf hSi htr hpreI hi
  · exact Eventually.bind (pool_drainT D hp hh hSd hSw hwake hpl) fun s2 h2 ↦
      pool_doneT D hp hh hBf hSd hdrain hpreD h2.1 h2.2.1 h2.2.2

end

#guard_axioms head_stepT
#guard_axioms inl_doneT
#guard_axioms disp_specT

end ProverX64V3Clmul.DispKit
