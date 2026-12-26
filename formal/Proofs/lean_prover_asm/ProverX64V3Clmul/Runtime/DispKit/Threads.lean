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
  head or `POOL`'s test;
- `DispCodeT` (`DispCode` with `HeadCodeT`);
- `inlOkT`, `InlCodeT`, `inl_stepT`, `inl_doneT`: the inline path's walk to the trampoline's call
  with no zero test (`0 < n` given), then `inl_done`'s trampoline branch;
- `disp_specT`: a dispatch, from the head to a stop in `Stp` or the dispatch's end (`AtDoneK`).

The proofs are those of the kit's (`Spec`, `Inl`, `Pub`) with the head's leaf list replaced by
its check; the kit's existing statements are unchanged.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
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
variable [Kraken.Labels]

/-- **A site's walks on the pool's path**, its head without a task test (`HeadCodeT`): `DispCode`'s fields. -/
structure DispCodeT (code : List Directive) (K : DispSite) where
  rs : List (Reg64 × Sym)
  HT : HeadCodeT code K rs
  O : OpenCode code K rs HT.pool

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
      AtPool K H.pool rs k c n st.data st') st := by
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
    have h01 : Apart c.base K.fsz c.X.it 1 := apart_of_not_inRange (by have := hf.f16; omega)
      (by decide) fun i hi hin ↦ by
        obtain rfl : i = 0 := by omega
        rw [add_ofNat_zero] at hin
        exact hS0 _ hin hitS
    have h02 : Apart c.base K.fsz (addrOf topologyLabel) topoBytes :=
      apart_of_not_inRange (by have := hf.f16; omega) (by decide) fun i hi hin ↦ hS0 _ hin (hstS i hi)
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
  have := hf.top; have := hf.f16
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
    (hm'.bytesAt_write hb0 (o := 8) (n := 8) (v := .retAddr) (by have := hf.f16; omega)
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
  have hsl := D.O.okSl
  have hf := hI.fr
  have hrs : rsOk K K.callRegs D.rs = true := List.all_eq_true.mpr fun r hr ↦ by
    have := List.all_eq_true.mp D.O.okCR r hr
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
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8; have := hf.al
  have hS0 : ∀ q, K.Stk c q → ¬ c.X.Shared lines sh.data.dmem q := hI.stackX
  have hhs : ∀ s ∈ K.hslots, s ∈ K.slots := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp D.O.okHs s hs)
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) ∧ 0 < s.2.1 ∧ s.2.1 ≤ 8 := fun s hs ↦
    of_decide_eq_true (List.all_eq_true.mp hsl s hs)
  have hfrIt : ∀ {o : Nat}, o < K.fsz → c.base + BitVec.ofNat 64 o ≠ c.X.it := fun ho e ↦
    hS0 _ (hI.fr.frame_stack ho) (shared_it e)
  have hstat : ∀ {d : DataMem} {sl : List (Nat × Nat × DVal)}, PubKeep K c sl sh.data d →
      ∀ {q : BitVec 64}, 2 ≤ c.X.T → ProverX64V3Clmul.Runtime.Statics q →
        d.get? q = sh.data.dmem.get? q := fun hk _ hT hq ↦ by
    obtain ⟨a, b, e⟩ := statics_shared hI hT hq
    exact hk.shared hI a b e
  refine Eventually.bind (inl_stepT hp hh hn0 hsl D.O.okHs D.O.okN hrs I.okRs I.wI I.okI h) fun s1 h1 ↦ ?_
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
    (fun q hq hm ↦ hsv.2 q (not_rt_of_head hI hkm (hq.imp_right fun e ↦ .inr (.inl (by rw [e]; exact DispKit.inRange_self _))))
      (hkm q hm)) (fun h ↦ itW_of hh h hsl2' hff2) hregs2 hsl2' hff2)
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
  exact done_of hh hkm ht.keep.same ht.keep.frame hst hsv.2 hso
    (fun q hq ↦ callee_low hf ht.rsp hSi hq) (fun _ hq ↦ hq.elim) hval e5 e6 (fun q hq ↦ .inl hq)
    (fun q hq _ ↦ e6 q fun e ↦ hq (.inl e))
    (fun s hs ↦ (hsl2 s hs).of_agree fun i hi ↦ by
      have := hsl8 s (hhs s hs)
      rw [add_add_ofNat]
      exact e6 _ (hfrIt (by omega)))
    e7 (fun hT ↦ (hpa hT).1) (fun hT ↦ (hpa hT).2) e1 e2 (e3.trans hdf2) e4

/-- **A dispatch with a head without a task test and an inline path without a zero test**, `2 ≤ n`
(the site's): from the head, under the pool's part (`PoolRun`, for two threads or more) and the trampoline's contract, each
stopping only in `Stp`, to a stop in `Stp` or the dispatch's end (as `DispSpecKIn`). -/
theorem disp_specT {Stp : MachineState → Prop} (D : DispCodeT code K) (I : InlCodeT code K D.rs)
    (hp : Placed code k) {Sd Si : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S) {st : MachineState}
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines st.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hrun : 2 ≤ c.X.T → HeadThere K c σc lines st.data ∧ PoolRun Stp D.O k c n Sd σc lines Bf Val st.data)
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
  · obtain ⟨H, hr⟩ := hrun hpl.T2
    exact pool_end D.O hp hh H hSd hBf hr D.O.wO D.O.okO hpl

end

#guard_axioms head_stepT
#guard_axioms inl_doneT
#guard_axioms disp_specT

end ProverX64V3Clmul.DispKit
