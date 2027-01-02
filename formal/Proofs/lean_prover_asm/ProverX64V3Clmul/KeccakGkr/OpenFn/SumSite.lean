module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.JobSite
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure03
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure03
public import ProverX64V3Clmul.KeccakGkr.OpenFn.FoldSite

/-!
# `open`'s dispatch of the step sums: the kit's walks (x86-64)

`for_each_chunks_mut` is inlined in `open`; it dispatches the claim closure of the inputs' sums (`KeccakGkr.StepSums`). The head is the `IN_TASK` test at directive `559`; the pool's path calls `drain` at `613`, the
inline path calls the closure at `689`; both clear `IN_TASK` at `690`. The code after the wait reads `open`'s two arguments on the stack again, so that the site's region reaches up to them.

`sumK` is the site's numbers; `sumD` and `sumI` are the kit's `DispCode` and `InlCode` of the pinned code; `sumC` is the site's window and wait for the pool's contract (`SiteCert`); `sumKit` is all of them.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.ProveLayer (leavesOf)
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCodeG)

set_option Elab.async false

public section

/-- The walks' cuts: the site's, the call of `resume_unwind`, the slow paths. -/
abbrev sumCuts (l : List Nat) : List Nat := l ++ [681] ++ (jumpTargets.map Prod.snd).filter (3210 ≤ ·)

/-- The site's numbers. -/
@[expose] def sumK : DispSite where
  head := 559
  inl := 683
  back := 614
  tback := 690
  clear := 690
  done := 692
  fsz := 920
  itS := .reg .r15
  nS := .reg .r14
  data := 416
  vt := ".Lanon.1c3fde9392cb6b7d548c96c127253740.17"
  tramp := ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure03.entryLabel
  slots := [(504, 8, .lock), (152, 4, .zero)]
  hslots := []
  callRegs := [(.rbx, .kept .rbx)]
  outRegs := [(.rbx, .kept .rbx), (.r13, .word 904), (.rbp, .word 912)]
  headRegs := [(.r13, .word 904), (.rbp, .word 912)]
  itO := 64

/-- The head's registers at the inline path and the pool. -/
@[expose] def sumRs : List (Reg64 × Sym) := [(.rbx, .reg .rbx), (.r14, sumK.nS), (.r15, sumK.itS), (.r13, .reg .r13), (.rbp, .reg .rbp)]

/-- The wake loop's registers. -/
@[expose] def sumR : WakeRegs := ⟨.rbp, .r14, .r13, .rbx, [.r12, .rbx, .r15]⟩

/-- The pool's path's cuts. -/
abbrev sumPool : List Nat := sumCuts [849, 611, 859, 616, 627, 631, 692]

sym_walk ksumHead := run code jumpTargets (sumCuts [683, 572]) 559 sumK.headS
sym_walk ksumLock := run code jumpTargets (sumPool) 572 (lockS 920)
sym_walk ksumSetup := run code jumpTargets (sumPool) 849 (wake0S .r12)
sym_walk ksumCall := run code jumpTargets (sumPool) 611 (callS 920)
sym_walk ksumJ0 := run code jumpTargets (sumPool) 614 (joinS .r12)
sym_walk ksumClose := run code jumpTargets (sumPool) 616 (joinS .r12)
sym_walk ksumUn := run code jumpTargets (sumPool) 631 (unS 920 64 504 .r12)
sym_walk ksumWHead := run code jumpTargets (sumCuts [859, 611, 866]) 859 sumR.wakeS
sym_walk ksumWPark := run code jumpTargets (sumCuts [859, 611, 866]) 866 sumR.parkSG
sym_walk ksumWBack := run code jumpTargets (sumCuts [859, 611, 866]) 877 (init [])
sym_walk ksumInl := run code jumpTargets (sumCuts [690, 692]) 683 (inlS 920)
sym_walk ksumClr := run code jumpTargets (sumCuts [690, 692]) 690 (clrS sumK [.r15])
sym_walk ksumOpen := run code jumpTargets (sumCuts [601]) 572 (lockS 920)

variable [Kraken.Labels]

/-! Each check of the site's walks is a theorem of its own, so that no definition needs all of them at once. -/

omit [Kraken.Labels] in
theorem sumH_ok : leafOk sumK sumRs ksumHead.S2 = true ∧ leafOk sumK sumRs ksumHead.S3 = true ∧ leafOk sumK sumRs ksumHead.S3 = true := by
  heavy_decide

/-- The head's walk. -/
@[expose] def sumH : HeadCode code sumK sumRs where
  jt := jumpTargets
  cuts := sumCuts [683, 572]
  sIT := 3333
  sTopo := 3340
  pool := 572
  cN := .cmp .ult .W64 (.reg .r14) (.lit 2)
  cT := foldT
  s0 := ksumHead.S0
  s1 := ksumHead.S1
  s2 := ksumHead.S2
  s3 := ksumHead.S3
  s4 := ksumHead.S3
  wH := ksumHead
  cN_eval := fun _ env n hn h ↦ by
    show CmpOp.apply .ult .W64 ((Sym.reg .r14).eval env) (BitVec.ofNat 64 2) = _
    rw [show (Sym.reg .r14).eval env = _ from h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]
  cT_eval := fold_cT
  ok := sumH_ok

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def sumW : WakeCodeG code sumR where
  jt := jumpTargets
  cuts := sumCuts [859, 611, 866]
  head := 859
  park := 866
  back := 877
  done := 611
  h0 := ksumWHead.S0
  h1 := ksumWHead.S1
  h2 := ksumWHead.S2
  wH_eq := ksumWHead
  h0_S := by heavy_decide
  h1_S := by heavy_decide
  h2_S := by heavy_decide
  p0 := ksumWPark.S0
  p1 := ksumWPark.S1
  wP_eq := ksumWPark
  p0_S := by heavy_decide
  p1_S := by heavy_decide
  o0 := ksumWBack.S0
  wO_eq := ksumWBack
  o0_S := by heavy_decide
  saved := by decide

omit [Kraken.Labels] in
theorem sumD_okL : leavesOk (lockGood sumK sumRs .r12 .r14 [.rbx] 849 .r15 true) lockBad
    (leavesOf (run code jumpTargets sumPool 572 (lockS 920))) = true := by
  rw [ksumLock]; heavy_decide

omit [Kraken.Labels] in
theorem sumD_okS : setupOk sumR .r12 .r14 (krW [.rbx] .r15 true) (DispWake.got sumW).sysR (DispWake.got sumW).head
    (leavesOf (run code jumpTargets sumPool 849 (wake0S .r12))) = true := by
  rw [ksumSetup]; heavy_decide

omit [Kraken.Labels] in
theorem sumD_okC : callOk .r12 (krW [.rbx] .r15 true) sumK.back (leavesOf (run code jumpTargets sumPool 611 (callS 920))) = true := by
  rw [ksumCall]; heavy_decide

omit [Kraken.Labels] in
theorem sumD_okJ : j0Ok .r12 [.rbx] 616 .r15 true (leavesOf (run code jumpTargets sumPool 614 (joinS .r12))) = true := by
  rw [ksumJ0]; heavy_decide

omit [Kraken.Labels] in
theorem sumD_okCl : leavesOk (closeGood .r12 [.rbx] 631 .r15) (closeBad .r15) (leavesOf (run code jumpTargets sumPool 616 (joinS .r12))) = true := by
  rw [ksumClose]; heavy_decide

omit [Kraken.Labels] in
theorem sumD_okU : leavesOk (unlockGood sumK [.rbx]) unlockBad
    (leavesOf (run code jumpTargets sumPool 631 (unS 920 64 504 .r12))) = true := by
  rw [ksumUn]; heavy_decide

/-- **The site's walks on the pool's path.** -/
@[expose] def sumD : DispCode code sumK where
  rs := sumRs
  H := sumH
  jt := jumpTargets
  cuts := sumPool
  pR := .r12
  lim := .r14
  kr := [.rbx]
  cR := .r15
  cSet := true
  wake0 := 849
  lvL := leavesOf (run code jumpTargets sumPool 572 (lockS 920))
  wL := ksumLock.trans (by rw [ksumLock]; rfl)
  okL := sumD_okL
  R := sumR
  Wk := .got sumW
  lvS := leavesOf (run code jumpTargets sumPool 849 (wake0S .r12))
  wS := ksumSetup.trans (by rw [ksumSetup]; rfl)
  okS := sumD_okS
  okKr := by decide
  lvC := leavesOf (run code jumpTargets sumPool 611 (callS 920))
  wC := ksumCall.trans (by rw [ksumCall]; rfl)
  okC := sumD_okC
  cl := 616
  un := 631
  lockO := 504
  lvJ := leavesOf (run code jumpTargets sumPool 614 (joinS .r12))
  wJ := ksumJ0.trans (by rw [ksumJ0]; rfl)
  okJ := sumD_okJ
  lvCl := leavesOf (run code jumpTargets sumPool 616 (joinS .r12))
  wCl := ksumClose.trans (by rw [ksumClose]; rfl)
  okCl := sumD_okCl
  lvU := leavesOf (run code jumpTargets sumPool 631 (unS 920 64 504 .r12))
  wU := ksumUn.trans (by rw [ksumUn]; rfl)
  okU := sumD_okU
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

omit [Kraken.Labels] in
theorem sumI_okI : inlOk sumK [(.r15, .it), (.rbx, .kept .rbx), (.r13, .kept .r13), (.rbp, .kept .rbp)]
    (leavesOf (run code jumpTargets (sumCuts [690, 692]) 683 (inlS 920))) = true := by
  rw [ksumInl]; heavy_decide

omit [Kraken.Labels] in
theorem sumI_okT : clrOk sumK [(.r15, .it), (.rbx, .kept .rbx), (.r13, .kept .r13), (.rbp, .kept .rbp)]
    (leavesOf (run code jumpTargets (sumCuts [690, 692]) 690 (clrS sumK [.r15]))) = true := by
  rw [ksumClr]; heavy_decide

/-- **The site's inline path and clear.** -/
@[expose] def sumI : InlCode code sumK sumRs where
  jt := jumpTargets
  cuts := sumCuts [690, 692]
  tr := [(.r15, .it), (.rbx, .kept .rbx), (.r13, .kept .r13), (.rbp, .kept .rbp)]
  itR := [.r15]
  lvI := leavesOf (run code jumpTargets (sumCuts [690, 692]) 683 (inlS 920))
  wI := ksumInl.trans (by rw [ksumInl]; rfl)
  okI := sumI_okI
  lvT := leavesOf (run code jumpTargets (sumCuts [690, 692]) 690 (clrS sumK [.r15]))
  wT := ksumClr.trans (by rw [ksumClr]; rfl)
  okT := sumI_okT
  lvE := leavesOf (run code jumpTargets (sumCuts [690, 692]) 690 (clrS sumK [.r15]))
  wE := ksumClr.trans (by rw [ksumClr]; rfl)
  okE := sumI_okT
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-! ## The window and the wait -/

/-- **The lock's walk to the opening** (directive `601`): the job's words written, `Pool::entry` unwritten. -/
theorem sumOpen : run code jumpTargets (sumCuts [601]) sumH.pool (lockS 920) = some (leavesOf (run code jumpTargets (sumCuts [601]) 572 (lockS 920))) :=
  ksumOpen.trans (by rw [ksumOpen]; rfl)

omit [Kraken.Labels] in
theorem sumOpen_ok : leavesOk (fun lf ↦ lockCore sumK sumRs .r12 601 lf && (openRest lf && [Reg64.rbx].all fun r ↦ decide (lf.S.reg r = some (.reg r)))) lockBad
    (leavesOf (run code jumpTargets (sumCuts [601]) 572 (lockS 920))) = true := by
  rw [ksumOpen]; heavy_decide

/-- The site's window, from `Pool::entry`'s store to `drain`'s call, and its wait. -/
@[expose] def sumC : SiteCert where
  cert := ⟨613, 860, [.rbp], [], [], [(".LOpenOpen_149", 849), (".LOpenOpen_150", 855), (".LOpenOpen_151", 859), (".LOpenOpen_104", 611), (".LOpenOpen_505", 3388)]⟩
  opn := 601
  fuel := 60
  pR := .r12
  keep := [.rbx]
  len := 18
  over := 17
  kn := [(.r15, 9223372036854775808)]

omit [Kraken.Labels] in
theorem sumC_check : Open.check sumC.cert (sumC.fin code) code (sumC.head code) sumC.fuel sumC.opn (Open.openSt sumC.pR [] sumC.cert) = true := by decide +kernel

omit [Kraken.Labels] in
theorem sumC_regs : (sumC.table code).all (fun x ↦ decide (x.1 ≤ sumC.over) && (decide (x.1 ≠ sumC.over) || (decide (x.2.ph = .waited) &&
    sumC.waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem sumC_kept : (sumC.keep.all fun r ↦ decide ((sumC.fin code).regs.lookup r = some (.var (20 + r.idx)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem sumC_wait : Quiet.check sumC.pR [] (sumC.waitCode code) sumC.over (Quiet.start sumC.kn) = true := by decide +kernel

omit [Kraken.Labels] in
theorem sumC_ok : sumC.Ok code where
  own := ⟨rfl, rfl⟩
  check := sumC_check
  fixed := by decide +kernel
  pool := by decide +kernel
  callee := by simp [sumC, Open.callee]
  kept := sumC_kept
  wait := sumC_wait
  regs := sumC_regs
  known := by decide +kernel
  last := by decide +kernel

/-- **The site.** -/
@[expose] def sumKit : SiteKit sumK := ⟨sumD, .inl sumI, sumC, sumC_ok, jumpTargets, sumCuts [601], _, sumOpen, sumOpen_ok, rfl, rfl, rfl, rfl, rfl⟩

end

#guard_axioms sumD
#guard_axioms sumI
#guard_axioms sumOpen_ok
#guard_axioms sumC_ok

end ProverX64V3Clmul.KeccakGkr.OpenFn
