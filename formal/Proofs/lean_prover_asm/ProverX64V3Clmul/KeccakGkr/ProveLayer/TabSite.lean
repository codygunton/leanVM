module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1

/-!
# `prove_layer`'s dispatch of `Layer::table`: the kit's walks (x86-64)

`map_reduce_with_state` is inlined in `prove_layer`; it dispatches `Round::pass`' claim closure as `Layer::table` calls it (`KeccakGkr.Layer.TablePass`). The head is the `IN_TASK` test at directive `5188`; the pool's path calls
`drain` at `5246`, the inline path calls the closure at `5324`; both clear `IN_TASK` at `5325`. The frame is as in `SkipSite`.

`tabK` is the site's numbers; `tabD` and `tabI` are the kit's `DispCode` and `InlCode` of the pinned code; `tabC` is the site's window and wait for the pool's contract (`SiteCert`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCodeG)

set_option Elab.async false

public section

/-- The walks' cuts: the site's, the call of `resume_unwind`, the slow paths. -/
abbrev tabCuts (l : List Nat) : List Nat := l ++ [5313] ++ (jumpTargets.map Prod.snd).filter (9900 ≤ ·)

/-- The site's numbers. The head makes the count: the segments times the tasks of a segment. -/
@[expose] def tabK : DispSite where
  head := 5188
  inl := 5318
  back := 5247
  tback := 5325
  clear := 5325
  done := 5327
  fsz := 74480
  itS := .reg .r15
  nS := .bin .mul .W64 (.reg .r13) (.load 0 112 8)
  nC := .reg .r13
  data := 1024
  vt := ".Lanon.1c3fde9392cb6b7d548c96c127253740.8"
  tramp := ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1.entryLabel
  slots := [(368, 8, .kept .r9), (400, 8, .kept .rdi), (80, 8, .kept .r8), (48, 8, .lock), (208, 4, .zero)]
  hslots := [(368, 8, .kept .r9), (400, 8, .kept .rdi), (80, 8, .kept .r8)]
  callRegs := [(.rbp, .kept .rbp), (.r12, .kept .r12)]
  outRegs := [(.rbp, .kept .rbp), (.r12, .kept .r12), (.r14, .word 24)]
  headRegs := []
  itO := 40

/-- The head's registers at the inline path and the pool. -/
@[expose] def tabRs : List (Reg64 × Sym) := [(.r13, tabK.nS), (.r15, tabK.itS), (.rbp, .reg .rbp), (.r12, .reg .r12), (.r14, .load 0 24 8)]

/-- The wake loop's registers. -/
@[expose] def tabR : WakeRegs := ⟨.r13, .rbx, .r14, .rbp, [.r15, .rbp, .r12]⟩

/-- The pool's path's cuts. -/
abbrev tabPool : List Nat := tabCuts [5481, 5244, 5491, 5250, 5261, 5266, 5327]

sym_walk ktabHead := run code jumpTargets (tabCuts [5318, 5206]) 5188 tabK.headS
sym_walk ktabLock := run code jumpTargets (tabPool) 5206 (lockS 74480)
sym_walk ktabSetup := run code jumpTargets (tabPool) 5481 (wake0S .r15)
sym_walk ktabCall := run code jumpTargets (tabPool) 5244 (callS 74480)
sym_walk ktabJ0 := run code jumpTargets (tabPool) 5247 (joinS .r15)
sym_walk ktabClose := run code jumpTargets (tabPool) 5250 (joinS .r15)
sym_walk ktabUn := run code jumpTargets (tabPool) 5266 (unS 74480 40 48 .r15)
sym_walk ktabWHead := run code jumpTargets (tabCuts [5491, 5244, 5498]) 5491 tabR.wakeS
sym_walk ktabWPark := run code jumpTargets (tabCuts [5491, 5244, 5498]) 5498 tabR.parkSG
sym_walk ktabWBack := run code jumpTargets (tabCuts [5491, 5244, 5498]) 5509 (init [])
sym_walk ktabInl := run code jumpTargets (tabCuts [5325, 5327]) 5318 (inlS 74480)
sym_walk ktabClr := run code jumpTargets (tabCuts [5325, 5327]) 5325 (clrS tabK [.r15])
sym_walk ktabOpen := run code jumpTargets (tabCuts [5235]) 5206 (lockS 74480)

variable [Kraken.Labels]

/-! Each check of the site's walks is a theorem of its own, so that no definition needs all of them at once. -/

theorem tabH_cN (env : Env) (n : Nat) (hn : n < 2 ^ 64) (h : tabK.nS.eval env = BitVec.ofNat 64 n) :
    (SBool.cmp .ult .W64 tabK.nS (.lit 2)).eval env = decide (n < 2) := by
  show CmpOp.apply .ult .W64 (tabK.nS.eval env) (BitVec.ofNat 64 2) = _
  rw [h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]

omit [Kraken.Labels] in
theorem tabH_ok : leafOk tabK tabRs ktabHead.S2 = true ∧ leafOk tabK tabRs ktabHead.S3 = true ∧ leafOk tabK tabRs ktabHead.S3 = true := by
  heavy_decide

/-- The head's walk. -/
@[expose] def tabH : HeadCode code tabK tabRs where
  jt := jumpTargets
  cuts := tabCuts [5318, 5206]
  sIT := 10252
  sTopo := 10258
  pool := 5206
  cN := .cmp .ult .W64 tabK.nS (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := ktabHead.S0
  s1 := ktabHead.S1
  s2 := ktabHead.S2
  s3 := ktabHead.S3
  s4 := ktabHead.S3
  wH := ktabHead
  cN_eval := fun _ ↦ tabH_cN
  cT_eval := partH_cT
  ok := tabH_ok

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def tabW : WakeCodeG code tabR where
  jt := jumpTargets
  cuts := tabCuts [5491, 5244, 5498]
  head := 5491
  park := 5498
  back := 5509
  done := 5244
  h0 := ktabWHead.S0
  h1 := ktabWHead.S1
  h2 := ktabWHead.S2
  wH_eq := ktabWHead
  h0_S := by heavy_decide
  h1_S := by heavy_decide
  h2_S := by heavy_decide
  p0 := ktabWPark.S0
  p1 := ktabWPark.S1
  wP_eq := ktabWPark
  p0_S := by heavy_decide
  p1_S := by heavy_decide
  o0 := ktabWBack.S0
  wO_eq := ktabWBack
  o0_S := by heavy_decide
  saved := by decide

omit [Kraken.Labels] in
theorem tabD_okL : leavesOk (lockGood tabK tabRs .r15 .rbx [.rbp, .r12] 5481 .rdx false) lockBad
    (leavesOf (run code jumpTargets tabPool 5206 (lockS 74480))) = true := by
  rw [ktabLock]; heavy_decide

omit [Kraken.Labels] in
theorem tabD_okS : setupOk tabR .r15 .rbx (krW [.rbp, .r12] .rdx false) (DispWake.got tabW).sysR (DispWake.got tabW).head
    (leavesOf (run code jumpTargets tabPool 5481 (wake0S .r15))) = true := by
  rw [ktabSetup]; heavy_decide

omit [Kraken.Labels] in
theorem tabD_okC : callOk .r15 (krW [.rbp, .r12] .rdx false) tabK.back (leavesOf (run code jumpTargets tabPool 5244 (callS 74480))) = true := by
  rw [ktabCall]; heavy_decide

omit [Kraken.Labels] in
theorem tabD_okJ : j0Ok .r15 [.rbp, .r12] 5250 .rdx false (leavesOf (run code jumpTargets tabPool 5247 (joinS .r15))) = true := by
  rw [ktabJ0]; heavy_decide

omit [Kraken.Labels] in
theorem tabD_okCl : leavesOk (closeGood .r15 [.rbp, .r12] 5266 .rdx) (closeBad .rdx) (leavesOf (run code jumpTargets tabPool 5250 (joinS .r15))) = true := by
  rw [ktabClose]; heavy_decide

omit [Kraken.Labels] in
theorem tabD_okU : leavesOk (unlockGood tabK [.rbp, .r12]) unlockBad
    (leavesOf (run code jumpTargets tabPool 5266 (unS 74480 40 48 .r15))) = true := by
  rw [ktabUn]; heavy_decide

/-- **The site's walks on the pool's path.** -/
@[expose] def tabD : DispCode code tabK where
  rs := tabRs
  H := tabH
  jt := jumpTargets
  cuts := tabPool
  pR := .r15
  lim := .rbx
  kr := [.rbp, .r12]
  wake0 := 5481
  lvL := leavesOf (run code jumpTargets tabPool 5206 (lockS 74480))
  wL := ktabLock.trans (by rw [ktabLock]; rfl)
  okL := tabD_okL
  R := tabR
  Wk := .got tabW
  lvS := leavesOf (run code jumpTargets tabPool 5481 (wake0S .r15))
  wS := ktabSetup.trans (by rw [ktabSetup]; rfl)
  okS := tabD_okS
  okKr := by decide
  lvC := leavesOf (run code jumpTargets tabPool 5244 (callS 74480))
  wC := ktabCall.trans (by rw [ktabCall]; rfl)
  okC := tabD_okC
  cl := 5250
  un := 5266
  lockO := 48
  lvJ := leavesOf (run code jumpTargets tabPool 5247 (joinS .r15))
  wJ := ktabJ0.trans (by rw [ktabJ0]; rfl)
  okJ := tabD_okJ
  lvCl := leavesOf (run code jumpTargets tabPool 5250 (joinS .r15))
  wCl := ktabClose.trans (by rw [ktabClose]; rfl)
  okCl := tabD_okCl
  lvU := leavesOf (run code jumpTargets tabPool 5266 (unS 74480 40 48 .r15))
  wU := ktabUn.trans (by rw [ktabUn]; rfl)
  okU := tabD_okU
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

omit [Kraken.Labels] in
theorem tabI_okI : inlOk tabK [(.r15, .it), (.rbp, .kept .rbp), (.r12, .kept .r12), (.r14, .word 24)]
    (leavesOf (run code jumpTargets (tabCuts [5325, 5327]) 5318 (inlS 74480))) = true := by
  rw [ktabInl]; heavy_decide

omit [Kraken.Labels] in
theorem tabI_okT : clrOk tabK [(.r15, .it), (.rbp, .kept .rbp), (.r12, .kept .r12), (.r14, .word 24)]
    (leavesOf (run code jumpTargets (tabCuts [5325, 5327]) 5325 (clrS tabK [.r15]))) = true := by
  rw [ktabClr]; heavy_decide

/-- **The site's inline path and clear.** -/
@[expose] def tabI : InlCode code tabK tabRs where
  jt := jumpTargets
  cuts := tabCuts [5325, 5327]
  tr := [(.r15, .it), (.rbp, .kept .rbp), (.r12, .kept .r12), (.r14, .word 24)]
  itR := [.r15]
  lvI := leavesOf (run code jumpTargets (tabCuts [5325, 5327]) 5318 (inlS 74480))
  wI := ktabInl.trans (by rw [ktabInl]; rfl)
  okI := tabI_okI
  lvT := leavesOf (run code jumpTargets (tabCuts [5325, 5327]) 5325 (clrS tabK [.r15]))
  wT := ktabClr.trans (by rw [ktabClr]; rfl)
  okT := tabI_okT
  lvE := leavesOf (run code jumpTargets (tabCuts [5325, 5327]) 5325 (clrS tabK [.r15]))
  wE := ktabClr.trans (by rw [ktabClr]; rfl)
  okE := tabI_okT
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-! ## The window and the wait -/

/-- **The lock's walk to the opening** (directive `5235`): the job's words written, `Pool::entry` unwritten. -/
theorem tabOpen : run code jumpTargets (tabCuts [5235]) tabH.pool (lockS 74480) = some (leavesOf (run code jumpTargets (tabCuts [5235]) 5206 (lockS 74480))) :=
  ktabOpen.trans (by rw [ktabOpen]; rfl)

omit [Kraken.Labels] in
theorem tabOpen_ok : leavesOk (fun lf ↦ lockCore tabK tabRs .r15 5235 lf && (openRest lf && [Reg64.rbp, .r12].all fun r ↦ decide (lf.S.reg r = some (.reg r)))) lockBad
    (leavesOf (run code jumpTargets (tabCuts [5235]) 5206 (lockS 74480))) = true := by
  rw [ktabOpen]; heavy_decide

/-- The site's window, from `Pool::entry`'s store to `drain`'s call, and its wait. The wake loop reads a worker's flag at `5492` and steps R13 by 24. -/
@[expose] def tabC : SiteCert where
  cert := ⟨5246, 5492, [.r13], [], [], [(".LProverProveLayer_523", 5481), (".LProverProveLayer_524", 5487), (".LProverProveLayer_525", 5491), (".LProverProveLayer_490", 5244), (".LProverProveLayer_930", 10322)]⟩
  opn := 5235
  fuel := 60
  pR := .r15
  keep := [.rbp, .r12]
  len := 20
  over := 19

omit [Kraken.Labels] in
theorem tabC_check : Open.check tabC.cert (tabC.fin code) code (tabC.head code) tabC.fuel tabC.opn (Open.openSt tabC.pR [] tabC.cert) = true := by decide +kernel

omit [Kraken.Labels] in
theorem tabC_regs : (tabC.table code).all (fun x ↦ decide (x.1 ≤ tabC.over) && (decide (x.1 ≠ tabC.over) || (decide (x.2.ph = .waited) &&
    tabC.waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem tabC_kept : (tabC.keep.all fun r ↦ decide ((tabC.fin code).regs.lookup r = some (.var (20 + r.idx)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem tabC_wait : Quiet.check tabC.pR [] (tabC.waitCode code) tabC.over (Quiet.start []) = true := by decide +kernel

omit [Kraken.Labels] in
theorem tabC_ok : tabC.Ok code where
  own := ⟨rfl, rfl⟩
  check := tabC_check
  fixed := by decide +kernel
  pool := by decide +kernel
  callee := by simp [tabC, Open.callee]
  kept := tabC_kept
  wait := tabC_wait
  regs := tabC_regs
  last := by decide +kernel

end

#guard_axioms tabD
#guard_axioms tabI
#guard_axioms tabOpen_ok
#guard_axioms tabC_ok

end ProverX64V3Clmul.KeccakGkr.ProveLayer
