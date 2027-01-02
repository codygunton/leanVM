module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12

/-!
# `prove_layer`'s dispatch of `Round::fold`: the kit's walks (x86-64)

`map_reduce_with_state` is inlined in `prove_layer`; it dispatches `Round::pass`' claim closure as `Round::fold` calls it (`KeccakGkr.Layer.FoldPass`). The head is the `IN_TASK` test at directive `7094`; the pool's path calls
`drain` at `7153`, the inline path calls the closure at `7228`; both clear `IN_TASK` at `7229`. The frame is as in `SkipSite`.

`foldK` is the site's numbers; `foldD` and `foldI` are the kit's `DispCode` and `InlCode` of the pinned code; `foldC` is the site's window and wait for the pool's contract (`SiteCert`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCodeG)

set_option Elab.async false

public section

/-- The walks' cuts: the site's and the slow paths. -/
abbrev foldCuts (l : List Nat) : List Nat := l ++ (jumpTargets.map Prod.snd).filter (8000 ≤ ·)

/-- The site's numbers. The head makes the count: the segments times the tasks of a segment. -/
@[expose] def foldK : DispSite where
  head := 7094
  inl := 7222
  back := 7154
  tback := 7229
  clear := 7229
  done := 7231
  fsz := 74480
  itS := .reg .r15
  nS := .bin .mul .W64 (.reg .rbx) (.load 0 208 8)
  nC := .reg .rbx
  data := 1136
  vt := ".Lanon.1c3fde9392cb6b7d548c96c127253740.9"
  tramp := ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12.entryLabel
  slots := [(496, 8, .kept .r9), (528, 8, .kept .r8), (112, 8, .kept .r12), (720, 8, .lock), (1488, 4, .zero)]
  hslots := [(496, 8, .kept .r9), (528, 8, .kept .r8)]
  callRegs := [(.rbp, .kept .rbp), (.r13, .kept .r10)]
  outRegs := [(.rbp, .kept .rbp), (.r12, .kept .r12), (.r13, .kept .r10), (.r14, .word 24)]
  headRegs := []
  itO := 40

/-- The head's registers at the inline path and the pool. -/
@[expose] def foldRs : List (Reg64 × Sym) := [(.rbx, foldK.nS), (.r15, foldK.itS), (.rbp, .reg .rbp), (.r12, .reg .r12), (.r13, .reg .r10), (.r14, .load 0 24 8)]

/-- The wake loop's registers. -/
@[expose] def foldR : WakeRegs := ⟨.r12, .rbx, .r14, .rbp, [.r15, .rbp, .r13]⟩

/-- The pool's path's cuts. -/
abbrev foldPool : List Nat := foldCuts [7371, 7151, 7381, 7157, 7168, 7173, 7231]

sym_walk kfoldHead := run code jumpTargets (foldCuts [7222, 7112]) 7094 foldK.headS
sym_walk kfoldLock := run code jumpTargets (foldPool) 7112 (lockS 74480)
sym_walk kfoldSetup := run code jumpTargets (foldPool) 7371 (wake0S .r15)
sym_walk kfoldCall := run code jumpTargets (foldPool) 7151 (callS 74480)
sym_walk kfoldJ0 := run code jumpTargets (foldPool) 7154 (joinS .r15)
sym_walk kfoldClose := run code jumpTargets (foldPool) 7157 (joinS .r15)
sym_walk kfoldUn := run code jumpTargets (foldPool) 7173 (unS 74480 40 720 .r15)
sym_walk kfoldWHead := run code jumpTargets (foldCuts [7381, 7151, 7388]) 7381 foldR.wakeS
sym_walk kfoldWPark := run code jumpTargets (foldCuts [7381, 7151, 7388]) 7388 foldR.parkSG
sym_walk kfoldWBack := run code jumpTargets (foldCuts [7381, 7151, 7388]) 7399 (init [])
sym_walk kfoldInl := run code jumpTargets (foldCuts [7229, 7231]) 7222 (inlS 74480)
sym_walk kfoldClr := run code jumpTargets (foldCuts [7229, 7231]) 7229 (clrS foldK [.r15])
sym_walk kfoldOpen := run code jumpTargets (foldCuts [7142]) 7112 (lockS 74480)

variable [Kraken.Labels]

/-! Each check of the site's walks is a theorem of its own, so that no definition needs all of them at once. -/

theorem foldH_cN (env : Env) (n : Nat) (hn : n < 2 ^ 64) (h : foldK.nS.eval env = BitVec.ofNat 64 n) :
    (SBool.cmp .ult .W64 foldK.nS (.lit 2)).eval env = decide (n < 2) := by
  show CmpOp.apply .ult .W64 (foldK.nS.eval env) (BitVec.ofNat 64 2) = _
  rw [h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]

omit [Kraken.Labels] in
theorem foldH_ok : leafOk foldK foldRs kfoldHead.S2 = true ∧ leafOk foldK foldRs kfoldHead.S3 = true ∧ leafOk foldK foldRs kfoldHead.S3 = true := by
  heavy_decide

/-- The head's walk. -/
@[expose] def foldH : HeadCode code foldK foldRs where
  jt := jumpTargets
  cuts := foldCuts [7222, 7112]
  sIT := 10268
  sTopo := 8062
  pool := 7112
  cN := .cmp .ult .W64 foldK.nS (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := kfoldHead.S0
  s1 := kfoldHead.S1
  s2 := kfoldHead.S2
  s3 := kfoldHead.S3
  s4 := kfoldHead.S3
  wH := kfoldHead
  cN_eval := fun _ ↦ foldH_cN
  cT_eval := partH_cT
  ok := foldH_ok

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def foldW : WakeCodeG code foldR where
  jt := jumpTargets
  cuts := foldCuts [7381, 7151, 7388]
  head := 7381
  park := 7388
  back := 7399
  done := 7151
  h0 := kfoldWHead.S0
  h1 := kfoldWHead.S1
  h2 := kfoldWHead.S2
  wH_eq := kfoldWHead
  h0_S := by heavy_decide
  h1_S := by heavy_decide
  h2_S := by heavy_decide
  p0 := kfoldWPark.S0
  p1 := kfoldWPark.S1
  wP_eq := kfoldWPark
  p0_S := by heavy_decide
  p1_S := by heavy_decide
  o0 := kfoldWBack.S0
  wO_eq := kfoldWBack
  o0_S := by heavy_decide
  saved := by decide

omit [Kraken.Labels] in
theorem foldD_okL : leavesOk (lockGood foldK foldRs .r15 .rbx [.rbp, .r13] 7371 .rdx false) lockBad
    (leavesOf (run code jumpTargets foldPool 7112 (lockS 74480))) = true := by
  rw [kfoldLock]; heavy_decide

omit [Kraken.Labels] in
theorem foldD_okS : setupOk foldR .r15 .rbx (krW [.rbp, .r13] .rdx false) (DispWake.got foldW).sysR (DispWake.got foldW).head
    (leavesOf (run code jumpTargets foldPool 7371 (wake0S .r15))) = true := by
  rw [kfoldSetup]; heavy_decide

omit [Kraken.Labels] in
theorem foldD_okC : callOk .r15 (krW [.rbp, .r13] .rdx false) foldK.back (leavesOf (run code jumpTargets foldPool 7151 (callS 74480))) = true := by
  rw [kfoldCall]; heavy_decide

omit [Kraken.Labels] in
theorem foldD_okJ : j0Ok .r15 [.rbp, .r13] 7157 .rdx false (leavesOf (run code jumpTargets foldPool 7154 (joinS .r15))) = true := by
  rw [kfoldJ0]; heavy_decide

omit [Kraken.Labels] in
theorem foldD_okCl : leavesOk (closeGood .r15 [.rbp, .r13] 7173 .rdx) (closeBad .rdx) (leavesOf (run code jumpTargets foldPool 7157 (joinS .r15))) = true := by
  rw [kfoldClose]; heavy_decide

omit [Kraken.Labels] in
theorem foldD_okU : leavesOk (unlockGood foldK [.rbp, .r13]) unlockBad
    (leavesOf (run code jumpTargets foldPool 7173 (unS 74480 40 720 .r15))) = true := by
  rw [kfoldUn]; heavy_decide

/-- **The site's walks on the pool's path.** -/
@[expose] def foldD : DispCode code foldK where
  rs := foldRs
  H := foldH
  jt := jumpTargets
  cuts := foldPool
  pR := .r15
  lim := .rbx
  kr := [.rbp, .r13]
  wake0 := 7371
  lvL := leavesOf (run code jumpTargets foldPool 7112 (lockS 74480))
  wL := kfoldLock.trans (by rw [kfoldLock]; rfl)
  okL := foldD_okL
  R := foldR
  Wk := .got foldW
  lvS := leavesOf (run code jumpTargets foldPool 7371 (wake0S .r15))
  wS := kfoldSetup.trans (by rw [kfoldSetup]; rfl)
  okS := foldD_okS
  okKr := by decide
  lvC := leavesOf (run code jumpTargets foldPool 7151 (callS 74480))
  wC := kfoldCall.trans (by rw [kfoldCall]; rfl)
  okC := foldD_okC
  cl := 7157
  un := 7173
  lockO := 720
  lvJ := leavesOf (run code jumpTargets foldPool 7154 (joinS .r15))
  wJ := kfoldJ0.trans (by rw [kfoldJ0]; rfl)
  okJ := foldD_okJ
  lvCl := leavesOf (run code jumpTargets foldPool 7157 (joinS .r15))
  wCl := kfoldClose.trans (by rw [kfoldClose]; rfl)
  okCl := foldD_okCl
  lvU := leavesOf (run code jumpTargets foldPool 7173 (unS 74480 40 720 .r15))
  wU := kfoldUn.trans (by rw [kfoldUn]; rfl)
  okU := foldD_okU
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

omit [Kraken.Labels] in
theorem foldI_okI : inlOk foldK [(.r15, .it), (.rbp, .kept .rbp), (.r12, .kept .r12), (.r13, .kept .r10), (.r14, .word 24)]
    (leavesOf (run code jumpTargets (foldCuts [7229, 7231]) 7222 (inlS 74480))) = true := by
  rw [kfoldInl]; heavy_decide

omit [Kraken.Labels] in
theorem foldI_okT : clrOk foldK [(.r15, .it), (.rbp, .kept .rbp), (.r12, .kept .r12), (.r13, .kept .r10), (.r14, .word 24)]
    (leavesOf (run code jumpTargets (foldCuts [7229, 7231]) 7229 (clrS foldK [.r15]))) = true := by
  rw [kfoldClr]; heavy_decide

/-- **The site's inline path and clear.** -/
@[expose] def foldI : InlCode code foldK foldRs where
  jt := jumpTargets
  cuts := foldCuts [7229, 7231]
  tr := [(.r15, .it), (.rbp, .kept .rbp), (.r12, .kept .r12), (.r13, .kept .r10), (.r14, .word 24)]
  itR := [.r15]
  lvI := leavesOf (run code jumpTargets (foldCuts [7229, 7231]) 7222 (inlS 74480))
  wI := kfoldInl.trans (by rw [kfoldInl]; rfl)
  okI := foldI_okI
  lvT := leavesOf (run code jumpTargets (foldCuts [7229, 7231]) 7229 (clrS foldK [.r15]))
  wT := kfoldClr.trans (by rw [kfoldClr]; rfl)
  okT := foldI_okT
  lvE := leavesOf (run code jumpTargets (foldCuts [7229, 7231]) 7229 (clrS foldK [.r15]))
  wE := kfoldClr.trans (by rw [kfoldClr]; rfl)
  okE := foldI_okT
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-! ## The window and the wait -/

/-- **The lock's walk to the opening** (directive `7142`): the job's words written, `Pool::entry` unwritten. -/
theorem foldOpen : run code jumpTargets (foldCuts [7142]) foldH.pool (lockS 74480) = some (leavesOf (run code jumpTargets (foldCuts [7142]) 7112 (lockS 74480))) :=
  kfoldOpen.trans (by rw [kfoldOpen]; rfl)

omit [Kraken.Labels] in
theorem foldOpen_ok : leavesOk (fun lf ↦ lockCore foldK foldRs .r15 7142 lf && (openRest lf && [Reg64.rbp, .r13].all fun r ↦ decide (lf.S.reg r = some (.reg r)))) lockBad
    (leavesOf (run code jumpTargets (foldCuts [7142]) 7112 (lockS 74480))) = true := by
  rw [kfoldOpen]; heavy_decide

/-- The site's window, from `Pool::entry`'s store to `drain`'s call, and its wait. The wake loop reads a worker's flag at `7382` and steps R12 by 24. -/
@[expose] def foldC : SiteCert where
  cert := ⟨7153, 7382, [.r12], [], [], [(".LProverProveLayer_693", 7371), (".LProverProveLayer_694", 7377), (".LProverProveLayer_695", 7381), (".LProverProveLayer_663", 7151), (".LProverProveLayer_940", 10402)]⟩
  opn := 7142
  fuel := 60
  pR := .r15
  keep := [.rbp, .r13]
  len := 20
  over := 19

omit [Kraken.Labels] in
theorem foldC_check : Open.check foldC.cert (foldC.fin code) code (foldC.head code) foldC.fuel foldC.opn (Open.openSt foldC.pR [] foldC.cert) = true := by decide +kernel

omit [Kraken.Labels] in
theorem foldC_regs : (foldC.table code).all (fun x ↦ decide (x.1 ≤ foldC.over) && (decide (x.1 ≠ foldC.over) || (decide (x.2.ph = .waited) &&
    foldC.waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem foldC_kept : (foldC.keep.all fun r ↦ decide ((foldC.fin code).regs.lookup r = some (.var (20 + r.idx)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem foldC_wait : Quiet.check foldC.pR [] (foldC.waitCode code) foldC.over (Quiet.start []) = true := by decide +kernel

omit [Kraken.Labels] in
theorem foldC_ok : foldC.Ok code where
  own := ⟨rfl, rfl⟩
  check := foldC_check
  fixed := by decide +kernel
  pool := by decide +kernel
  callee := by simp [foldC, Open.callee]
  kept := foldC_kept
  wait := foldC_wait
  regs := foldC_regs
  last := by decide +kernel

end

#guard_axioms foldD
#guard_axioms foldI
#guard_axioms foldOpen_ok
#guard_axioms foldC_ok

end ProverX64V3Clmul.KeccakGkr.ProveLayer
