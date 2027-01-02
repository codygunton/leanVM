module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.JobSite
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure0
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure0
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextSite

/-!
# `open`'s dispatch of the folds: the kit's walks (x86-64)

`map_collect` is inlined in `open`; it dispatches the claim closure of the groups' folds (`KeccakGkr.OpenFolds`). The head is the `IN_TASK` test at directive `123`; the pool's path calls `drain` at `179`, the inline
path calls the closure at `427`; both clear `IN_TASK` at `428`. The code after the wait reads `open`'s two arguments on the stack again, so that the site's region reaches up to them.

`foldK` is the site's numbers; `foldD` and `foldI` are the kit's `DispCode` and `InlCode` of the pinned code; `foldC` is the site's window and wait for the pool's contract (`SiteCert`); `foldKit` is all of them.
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
abbrev foldCuts (l : List Nat) : List Nat := l ++ [248] ++ (jumpTargets.map Prod.snd).filter (3210 ≤ ·)

/-- The head's test of fewer than two threads. -/
@[expose] def foldT : SBool := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))

/-- The site's numbers. -/
@[expose] def foldK : DispSite where
  head := 123
  inl := 421
  back := 180
  tback := 428
  clear := 428
  done := 431
  fsz := 920
  itS := .bin .add .W64 (.reg .rax) (.label ProverAsm.Runtime.inTaskDtpoffLabel)
  nS := .reg .rbx
  data := 416
  vt := ".Lanon.1c3fde9392cb6b7d548c96c127253740.15"
  tramp := ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure0.entryLabel
  slots := [(64, 8, .it), (144, 8, .lock), (56, 4, .zero)]
  hslots := [(64, 8, .it)]
  callRegs := [(.rbx, .kept .rbx)]
  outRegs := [(.rbx, .kept .rbx), (.r15, .it), (.r13, .word 904), (.rbp, .word 912), (.rcx, .sym (.lit 384307168202282326))]
  headRegs := [(.r13, .word 904), (.rbp, .word 912)]
  itO := 64

/-- The head's registers at the inline path and the pool. -/
@[expose] def foldRs : List (Reg64 × Sym) := [(.rbx, .reg .rbx), (.r15, foldK.itS), (.r13, .reg .r13), (.rbp, .reg .rbp)]

/-- The wake loop's registers. -/
@[expose] def foldR : WakeRegs := ⟨.r13, .r14, .r12, .rbx, [.rbp, .rbx, .r15]⟩

/-- The pool's path's cuts. -/
abbrev foldPool : List Nat := foldCuts [470, 177, 480, 183, 194, 198, 431]

sym_walk kfoldHead := run code jumpTargets (foldCuts [421, 138]) 123 foldK.headS
sym_walk kfoldLock := run code jumpTargets (foldPool) 138 (lockS 920)
sym_walk kfoldSetup := run code jumpTargets (foldPool) 470 (wake0S .rbp)
sym_walk kfoldCall := run code jumpTargets (foldPool) 177 (callS 920)
sym_walk kfoldJ0 := run code jumpTargets (foldPool) 180 (joinS .rbp)
sym_walk kfoldClose := run code jumpTargets (foldPool) 183 (joinS .rbp)
sym_walk kfoldUn := run code jumpTargets (foldPool) 198 (unS 920 64 144 .rbp)
sym_walk kfoldWHead := run code jumpTargets (foldCuts [480, 177, 487]) 480 foldR.wakeS
sym_walk kfoldWPark := run code jumpTargets (foldCuts [480, 177, 487]) 487 foldR.parkSG
sym_walk kfoldWBack := run code jumpTargets (foldCuts [480, 177, 487]) 498 (init [])
sym_walk kfoldInl := run code jumpTargets (foldCuts [428, 431]) 421 (inlS 920)
sym_walk kfoldClr := run code jumpTargets (foldCuts [428, 431]) 428 (clrS foldK [.r15])
sym_walk kfoldOpen := run code jumpTargets (foldCuts [167]) 138 (lockS 920)

variable [Kraken.Labels]

/-! Each check of the site's walks is a theorem of its own, so that no definition needs all of them at once. -/

theorem fold_cT (env : Env) (perf eff : Nat) (hp : env.load 2 0 8 = BitVec.ofNat 64 perf) (he : env.load 2 8 8 = BitVec.ofNat 64 eff) : foldT.eval env = decide ((eff + perf) % 2 ^ 64 < 2) := by
  have hx : (Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env = BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
    show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
    rw [he, hp, ProverX64V3Clmul.Trace.add_ofNat_apply]
    apply BitVec.eq_of_toNat_eq
    simp
  show (CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 _ (BitVec.ofNat 64 1)) = _
  rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide), ProverX64V3Clmul.Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

omit [Kraken.Labels] in
theorem foldH_ok : leafOk foldK foldRs kfoldHead.S2 = true ∧ leafOk foldK foldRs kfoldHead.S3 = true ∧ leafOk foldK foldRs kfoldHead.S3 = true := by
  heavy_decide

/-- The head's walk. -/
@[expose] def foldH : HeadCode code foldK foldRs where
  jt := jumpTargets
  cuts := foldCuts [421, 138]
  sIT := 3231
  sTopo := 3237
  pool := 138
  cN := .cmp .ult .W64 (.reg .rbx) (.lit 2)
  cT := foldT
  s0 := kfoldHead.S0
  s1 := kfoldHead.S1
  s2 := kfoldHead.S2
  s3 := kfoldHead.S3
  s4 := kfoldHead.S3
  wH := kfoldHead
  cN_eval := fun _ env n hn h ↦ by
    show CmpOp.apply .ult .W64 ((Sym.reg .rbx).eval env) (BitVec.ofNat 64 2) = _
    rw [show (Sym.reg .rbx).eval env = _ from h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]
  cT_eval := fold_cT
  ok := foldH_ok

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def foldW : WakeCodeG code foldR where
  jt := jumpTargets
  cuts := foldCuts [480, 177, 487]
  head := 480
  park := 487
  back := 498
  done := 177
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
theorem foldD_okL : leavesOk (lockGood foldK foldRs .rbp .r14 [.rbx] 470 .r15 true) lockBad
    (leavesOf (run code jumpTargets foldPool 138 (lockS 920))) = true := by
  rw [kfoldLock]; heavy_decide

omit [Kraken.Labels] in
theorem foldD_okS : setupOk foldR .rbp .r14 (krW [.rbx] .r15 true) (DispWake.got foldW).sysR (DispWake.got foldW).head
    (leavesOf (run code jumpTargets foldPool 470 (wake0S .rbp))) = true := by
  rw [kfoldSetup]; heavy_decide

omit [Kraken.Labels] in
theorem foldD_okC : callOk .rbp (krW [.rbx] .r15 true) foldK.back (leavesOf (run code jumpTargets foldPool 177 (callS 920))) = true := by
  rw [kfoldCall]; heavy_decide

omit [Kraken.Labels] in
theorem foldD_okJ : j0Ok .rbp [.rbx] 183 .r15 true (leavesOf (run code jumpTargets foldPool 180 (joinS .rbp))) = true := by
  rw [kfoldJ0]; heavy_decide

omit [Kraken.Labels] in
theorem foldD_okCl : leavesOk (closeGood .rbp [.rbx] 198 .r15) (closeBad .r15) (leavesOf (run code jumpTargets foldPool 183 (joinS .rbp))) = true := by
  rw [kfoldClose]; heavy_decide

omit [Kraken.Labels] in
theorem foldD_okU : leavesOk (unlockGood foldK [.rbx]) unlockBad
    (leavesOf (run code jumpTargets foldPool 198 (unS 920 64 144 .rbp))) = true := by
  rw [kfoldUn]; heavy_decide

/-- **The site's walks on the pool's path.** -/
@[expose] def foldD : DispCode code foldK where
  rs := foldRs
  H := foldH
  jt := jumpTargets
  cuts := foldPool
  pR := .rbp
  lim := .r14
  kr := [.rbx]
  cR := .r15
  cSet := true
  wake0 := 470
  lvL := leavesOf (run code jumpTargets foldPool 138 (lockS 920))
  wL := kfoldLock.trans (by rw [kfoldLock]; rfl)
  okL := foldD_okL
  R := foldR
  Wk := .got foldW
  lvS := leavesOf (run code jumpTargets foldPool 470 (wake0S .rbp))
  wS := kfoldSetup.trans (by rw [kfoldSetup]; rfl)
  okS := foldD_okS
  okKr := by decide
  lvC := leavesOf (run code jumpTargets foldPool 177 (callS 920))
  wC := kfoldCall.trans (by rw [kfoldCall]; rfl)
  okC := foldD_okC
  cl := 183
  un := 198
  lockO := 144
  lvJ := leavesOf (run code jumpTargets foldPool 180 (joinS .rbp))
  wJ := kfoldJ0.trans (by rw [kfoldJ0]; rfl)
  okJ := foldD_okJ
  lvCl := leavesOf (run code jumpTargets foldPool 183 (joinS .rbp))
  wCl := kfoldClose.trans (by rw [kfoldClose]; rfl)
  okCl := foldD_okCl
  lvU := leavesOf (run code jumpTargets foldPool 198 (unS 920 64 144 .rbp))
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
theorem foldI_okI : inlOk foldK [(.r15, .it), (.rbx, .kept .rbx), (.r13, .kept .r13), (.rbp, .kept .rbp)]
    (leavesOf (run code jumpTargets (foldCuts [428, 431]) 421 (inlS 920))) = true := by
  rw [kfoldInl]; heavy_decide

omit [Kraken.Labels] in
theorem foldI_okT : clrOk foldK [(.r15, .it), (.rbx, .kept .rbx), (.r13, .kept .r13), (.rbp, .kept .rbp)]
    (leavesOf (run code jumpTargets (foldCuts [428, 431]) 428 (clrS foldK [.r15]))) = true := by
  rw [kfoldClr]; heavy_decide

/-- **The site's inline path and clear.** -/
@[expose] def foldI : InlCode code foldK foldRs where
  jt := jumpTargets
  cuts := foldCuts [428, 431]
  tr := [(.r15, .it), (.rbx, .kept .rbx), (.r13, .kept .r13), (.rbp, .kept .rbp)]
  itR := [.r15]
  lvI := leavesOf (run code jumpTargets (foldCuts [428, 431]) 421 (inlS 920))
  wI := kfoldInl.trans (by rw [kfoldInl]; rfl)
  okI := foldI_okI
  lvT := leavesOf (run code jumpTargets (foldCuts [428, 431]) 428 (clrS foldK [.r15]))
  wT := kfoldClr.trans (by rw [kfoldClr]; rfl)
  okT := foldI_okT
  lvE := leavesOf (run code jumpTargets (foldCuts [428, 431]) 428 (clrS foldK [.r15]))
  wE := kfoldClr.trans (by rw [kfoldClr]; rfl)
  okE := foldI_okT
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-! ## The window and the wait -/

/-- **The lock's walk to the opening** (directive `167`): the job's words written, `Pool::entry` unwritten. -/
theorem foldOpen : run code jumpTargets (foldCuts [167]) foldH.pool (lockS 920) = some (leavesOf (run code jumpTargets (foldCuts [167]) 138 (lockS 920))) :=
  kfoldOpen.trans (by rw [kfoldOpen]; rfl)

omit [Kraken.Labels] in
theorem foldOpen_ok : leavesOk (fun lf ↦ lockCore foldK foldRs .rbp 167 lf && (openRest lf && [Reg64.rbx].all fun r ↦ decide (lf.S.reg r = some (.reg r)))) lockBad
    (leavesOf (run code jumpTargets (foldCuts [167]) 138 (lockS 920))) = true := by
  rw [kfoldOpen]; heavy_decide

/-- The site's window, from `Pool::entry`'s store to `drain`'s call, and its wait. -/
@[expose] def foldC : SiteCert where
  cert := ⟨179, 481, [.r13], [], [], [(".LOpenOpen_81", 470), (".LOpenOpen_82", 476), (".LOpenOpen_83", 480), (".LOpenOpen_25", 177), (".LOpenOpen_487", 3272)]⟩
  opn := 167
  fuel := 60
  pR := .rbp
  keep := [.rbx]
  len := 19
  over := 18
  kn := [(.r15, 9223372036854775808)]

omit [Kraken.Labels] in
theorem foldC_check : Open.check foldC.cert (foldC.fin code) code (foldC.head code) foldC.fuel foldC.opn (Open.openSt foldC.pR [] foldC.cert) = true := by decide +kernel

omit [Kraken.Labels] in
theorem foldC_regs : (foldC.table code).all (fun x ↦ decide (x.1 ≤ foldC.over) && (decide (x.1 ≠ foldC.over) || (decide (x.2.ph = .waited) &&
    foldC.waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem foldC_kept : (foldC.keep.all fun r ↦ decide ((foldC.fin code).regs.lookup r = some (.var (20 + r.idx)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem foldC_wait : Quiet.check foldC.pR [] (foldC.waitCode code) foldC.over (Quiet.start foldC.kn) = true := by decide +kernel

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
  known := by decide +kernel
  last := by decide +kernel

/-- **The site.** -/
@[expose] def foldKit : SiteKit foldK := ⟨foldD, .inl foldI, foldC, foldC_ok, jumpTargets, foldCuts [167], _, foldOpen, foldOpen_ok, rfl, rfl, rfl, rfl, rfl⟩

end

#guard_axioms foldD
#guard_axioms foldI
#guard_axioms foldOpen_ok
#guard_axioms foldC_ok

end ProverX64V3Clmul.KeccakGkr.OpenFn
