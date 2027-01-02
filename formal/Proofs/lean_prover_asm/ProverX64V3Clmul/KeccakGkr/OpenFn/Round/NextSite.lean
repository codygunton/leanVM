module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.JobSite
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1

/-!
# `open`'s dispatch of the fold of the step rows: the kit's walks (x86-64)

`map_reduce_with_state` is inlined in `open`; it dispatches `rows_and_sums`' claim closure (`KeccakGkr.RowsSums`) as `step_sumcheck` calls it. The head is the `IN_TASK` test at directive `1407`; the pool's path calls
`drain` at `1464`, the inline path calls the closure at `1536`; both clear `IN_TASK` at `1537`.

`nextK` is the site's numbers; `nextD` and `nextI` are the kit's `DispCode` and `InlCodeT` of the pinned code; `nextC` is the site's window and wait for the pool's contract (`SiteCert`); `nextKit` is all of them.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.ProveLayer (leavesOf)
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCodeG)

set_option Elab.async false

public section

/-- Fewer than two threads, as `TOPOLOGY` counts them. -/
@[expose] def topoC : SBool := .cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 2)

theorem topo_cT [Kraken.Labels] (env : Env) (perf eff : Nat) (hp : env.load 2 0 8 = BitVec.ofNat 64 perf) (he : env.load 2 8 8 = BitVec.ofNat 64 eff) : topoC.eval env = decide ((eff + perf) % 2 ^ 64 < 2) := by
  have hx : (Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env = BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
    show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
    rw [he, hp, ProverX64V3Clmul.Trace.add_ofNat_apply]
    apply BitVec.eq_of_toNat_eq
    simp
  show CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env) (BitVec.ofNat 64 2) = _
  rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide)]

/-- The walks' cuts: the site's and the slow paths. -/
abbrev nextCuts (l : List Nat) : List Nat := l ++ (jumpTargets.map Prod.snd).filter fun t ↦ (1753 ≤ t && t ≤ 1833) || 3210 ≤ t

/-- The head's test of fewer than two tasks is one of the old rows' number. -/
@[expose] def nextN : SBool := .cmp .ult .W64 (.load 0 24 8) (.lit 2050)

/-- The site's numbers. The head makes the count, the chunks of the new rows. -/
@[expose] def nextK : DispSite where
  head := 1407
  inl := 1532
  back := 1465
  tback := 1537
  clear := 1537
  done := 1539
  fsz := 840
  itS := .reg .r15
  nS := .bin .shr .W64 (.bin .add .W64 (.reg .r12) (.lit 1023)) (.lit 10)
  nC := .reg .r14
  data := 416
  vt := ".Lanon.1c3fde9392cb6b7d548c96c127253740.13"
  tramp := ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1.entryLabel
  slots := [(80, 8, .kept .rdi), (784, 8, .kept .r12), (256, 8, .lock), (384, 4, .zero)]
  hslots := [(80, 8, .kept .rdi), (784, 8, .kept .r12)]
  callRegs := [(.rbp, .kept .rbp), (.r13, .kept .r13)]
  outRegs := [(.rbx, .kept .r13), (.rbp, .kept .rbp)]
  headRegs := [(.rbx, .kept .r13)]
  itO := 64
  nt := some nextN

/-- The head's registers at the inline path and the pool. -/
@[expose] def nextRs : List (Reg64 × Sym) := [(.r14, nextK.nS), (.r15, nextK.itS), (.rbx, .reg .rbx), (.rbp, .reg .rbp), (.r13, .reg .r13)]

/-- The wake loop's registers. -/
@[expose] def nextR : WakeRegs := ⟨.r15, .rbx, .r14, .rbp, [.r12, .rbp, .r13]⟩

/-- The pool's path's cuts. -/
abbrev nextPool : List Nat := nextCuts [1724, 1462, 1734, 1468, 1479, 1484, 1539]

sym_walk knextHead := run code jumpTargets (nextCuts [1532, 1424]) 1407 nextK.headS
sym_walk knextLock := run code jumpTargets (nextPool) 1424 (lockS 840)
sym_walk knextSetup := run code jumpTargets (nextPool) 1724 (wake0S .r12)
sym_walk knextCall := run code jumpTargets (nextPool) 1462 (callS 840)
sym_walk knextJ0 := run code jumpTargets (nextPool) 1465 (joinS .r12)
sym_walk knextClose := run code jumpTargets (nextPool) 1468 (joinS .r12)
sym_walk knextUn := run code jumpTargets (nextPool) 1484 (unS 840 64 256 .r12)
sym_walk knextWHead := run code jumpTargets (nextCuts [1734, 1462, 1741]) 1734 nextR.wakeS
sym_walk knextWPark := run code jumpTargets (nextCuts [1734, 1462, 1741]) 1741 nextR.parkSG
sym_walk knextWBack := run code jumpTargets (nextCuts [1734, 1462, 1741]) 1752 (init [])
sym_walk knextInl := run code jumpTargets (nextCuts [1537, 1539]) 1532 (inlS 840)
sym_walk knextClr := run code jumpTargets (nextCuts [1537, 1539]) 1537 (clrS nextK [.r15])
sym_walk knextOpen := run code jumpTargets (nextCuts [1453]) 1424 (lockS 840)

variable [Kraken.Labels]

/-! Each check of the site's walks is a theorem of its own, so that no definition needs all of them at once. -/

omit [Kraken.Labels] in
theorem nextH_ok : leafOk nextK nextRs knextHead.S2 = true ∧ leafOk nextK nextRs knextHead.S3 = true ∧ leafOk nextK nextRs knextHead.S3 = true := by
  heavy_decide

/-- The head's walk. -/
@[expose] def nextH : HeadCode code nextK nextRs where
  jt := jumpTargets
  cuts := nextCuts [1532, 1424]
  sIT := 3471
  sTopo := 1756
  pool := 1424
  cN := nextN
  cT := topoC
  s0 := knextHead.S0
  s1 := knextHead.S1
  s2 := knextHead.S2
  s3 := knextHead.S3
  s4 := knextHead.S3
  wH := knextHead
  cN_eval := fun h ↦ by simp [nextK] at h
  cT_eval := topo_cT
  ok := nextH_ok
  okNt := fun _ h ↦ Option.some.inj h

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def nextW : WakeCodeG code nextR where
  jt := jumpTargets
  cuts := nextCuts [1734, 1462, 1741]
  head := 1734
  park := 1741
  back := 1752
  done := 1462
  h0 := knextWHead.S0
  h1 := knextWHead.S1
  h2 := knextWHead.S2
  wH_eq := knextWHead
  h0_S := by heavy_decide
  h1_S := by heavy_decide
  h2_S := by heavy_decide
  p0 := knextWPark.S0
  p1 := knextWPark.S1
  wP_eq := knextWPark
  p0_S := by heavy_decide
  p1_S := by heavy_decide
  o0 := knextWBack.S0
  wO_eq := knextWBack
  o0_S := by heavy_decide
  saved := by decide

omit [Kraken.Labels] in
theorem nextD_okL : leavesOk (lockGood nextK nextRs .r12 .rbx [.rbp, .r13] 1724 .rdx false) lockBad
    (leavesOf (run code jumpTargets nextPool 1424 (lockS 840))) = true := by
  rw [knextLock]; heavy_decide

omit [Kraken.Labels] in
theorem nextD_okS : setupOk nextR .r12 .rbx (krW [.rbp, .r13] .rdx false) (DispWake.got nextW).sysR (DispWake.got nextW).head
    (leavesOf (run code jumpTargets nextPool 1724 (wake0S .r12))) = true := by
  rw [knextSetup]; heavy_decide

omit [Kraken.Labels] in
theorem nextD_okC : callOk .r12 (krW [.rbp, .r13] .rdx false) nextK.back (leavesOf (run code jumpTargets nextPool 1462 (callS 840))) = true := by
  rw [knextCall]; heavy_decide

omit [Kraken.Labels] in
theorem nextD_okJ : j0Ok .r12 [.rbp, .r13] 1468 .rdx false (leavesOf (run code jumpTargets nextPool 1465 (joinS .r12))) = true := by
  rw [knextJ0]; heavy_decide

omit [Kraken.Labels] in
theorem nextD_okCl : leavesOk (closeGood .r12 [.rbp, .r13] 1484 .rdx) (closeBad .rdx) (leavesOf (run code jumpTargets nextPool 1468 (joinS .r12))) = true := by
  rw [knextClose]; heavy_decide

omit [Kraken.Labels] in
theorem nextD_okU : leavesOk (unlockGood nextK [.rbp, .r13]) unlockBad
    (leavesOf (run code jumpTargets nextPool 1484 (unS 840 64 256 .r12))) = true := by
  rw [knextUn]; heavy_decide

/-- **The site's walks on the pool's path.** -/
@[expose] def nextD : DispCode code nextK where
  rs := nextRs
  H := nextH
  jt := jumpTargets
  cuts := nextPool
  pR := .r12
  lim := .rbx
  kr := [.rbp, .r13]
  wake0 := 1724
  lvL := leavesOf (run code jumpTargets nextPool 1424 (lockS 840))
  wL := knextLock.trans (by rw [knextLock]; rfl)
  okL := nextD_okL
  R := nextR
  Wk := .got nextW
  lvS := leavesOf (run code jumpTargets nextPool 1724 (wake0S .r12))
  wS := knextSetup.trans (by rw [knextSetup]; rfl)
  okS := nextD_okS
  okKr := by decide
  lvC := leavesOf (run code jumpTargets nextPool 1462 (callS 840))
  wC := knextCall.trans (by rw [knextCall]; rfl)
  okC := nextD_okC
  cl := 1468
  un := 1484
  lockO := 256
  lvJ := leavesOf (run code jumpTargets nextPool 1465 (joinS .r12))
  wJ := knextJ0.trans (by rw [knextJ0]; rfl)
  okJ := nextD_okJ
  lvCl := leavesOf (run code jumpTargets nextPool 1468 (joinS .r12))
  wCl := knextClose.trans (by rw [knextClose]; rfl)
  okCl := nextD_okCl
  lvU := leavesOf (run code jumpTargets nextPool 1484 (unS 840 64 256 .r12))
  wU := knextUn.trans (by rw [knextUn]; rfl)
  okU := nextD_okU
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

omit [Kraken.Labels] in
theorem nextI_okI : inlOkT nextK [(.r15, .it), (.rbx, .kept .rbx), (.rbp, .kept .rbp), (.r13, .kept .r13)]
    (leavesOf (run code jumpTargets (nextCuts [1537, 1539]) 1532 (inlS 840))) = true := by
  rw [knextInl]; heavy_decide

omit [Kraken.Labels] in
theorem nextI_okT : clrOk nextK [(.r15, .it), (.rbx, .kept .rbx), (.rbp, .kept .rbp), (.r13, .kept .r13)]
    (leavesOf (run code jumpTargets (nextCuts [1537, 1539]) 1537 (clrS nextK [.r15]))) = true := by
  rw [knextClr]; heavy_decide

/-- **The site's inline path and clear.** -/
@[expose] def nextI : InlCodeT code nextK nextRs where
  jt := jumpTargets
  cuts := nextCuts [1537, 1539]
  tr := [(.r15, .it), (.rbx, .kept .rbx), (.rbp, .kept .rbp), (.r13, .kept .r13)]
  itR := [.r15]
  lvI := leavesOf (run code jumpTargets (nextCuts [1537, 1539]) 1532 (inlS 840))
  wI := knextInl.trans (by rw [knextInl]; rfl)
  okI := nextI_okI
  lvT := leavesOf (run code jumpTargets (nextCuts [1537, 1539]) 1537 (clrS nextK [.r15]))
  wT := knextClr.trans (by rw [knextClr]; rfl)
  okT := nextI_okT
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-! ## The window and the wait -/

/-- **The lock's walk to the opening** (directive `1453`): the job's words written, `Pool::entry` unwritten. -/
theorem nextOpen : run code jumpTargets (nextCuts [1453]) nextH.pool (lockS 840) = some (leavesOf (run code jumpTargets (nextCuts [1453]) 1424 (lockS 840))) :=
  knextOpen.trans (by rw [knextOpen]; rfl)

omit [Kraken.Labels] in
theorem nextOpen_ok : leavesOk (fun lf ↦ lockCore nextK nextRs .r12 1453 lf && (openRest lf && [Reg64.rbp, .r13].all fun r ↦ decide (lf.S.reg r = some (.reg r)))) lockBad
    (leavesOf (run code jumpTargets (nextCuts [1453]) 1424 (lockS 840))) = true := by
  rw [knextOpen]; heavy_decide

/-- The site's window, from `Pool::entry`'s store to `drain`'s call, and its wait. -/
@[expose] def nextC : SiteCert where
  cert := ⟨1464, 1735, [.r15], [], [], [(".LOpenOpen_273", 1724), (".LOpenOpen_274", 1730), (".LOpenOpen_275", 1734), (".LOpenOpen_246", 1462), (".LOpenOpen_532", 3585)]⟩
  opn := 1453
  fuel := 60
  pR := .r12
  keep := [.rbp, .r13]
  len := 20
  over := 19

omit [Kraken.Labels] in
theorem nextC_check : Open.check nextC.cert (nextC.fin code) code (nextC.head code) nextC.fuel nextC.opn (Open.openSt nextC.pR [] nextC.cert) = true := by decide +kernel

omit [Kraken.Labels] in
theorem nextC_regs : (nextC.table code).all (fun x ↦ decide (x.1 ≤ nextC.over) && (decide (x.1 ≠ nextC.over) || (decide (x.2.ph = .waited) &&
    nextC.waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem nextC_kept : (nextC.keep.all fun r ↦ decide ((nextC.fin code).regs.lookup r = some (.var (20 + r.idx)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem nextC_wait : Quiet.check nextC.pR [] (nextC.waitCode code) nextC.over (Quiet.start []) = true := by decide +kernel

omit [Kraken.Labels] in
theorem nextC_ok : nextC.Ok code where
  own := ⟨rfl, rfl⟩
  check := nextC_check
  fixed := by decide +kernel
  pool := by decide +kernel
  callee := by simp [nextC, Open.callee]
  kept := nextC_kept
  wait := nextC_wait
  regs := nextC_regs
  last := by decide +kernel

/-- **The site.** -/
@[expose] def nextKit : SiteKit nextK := ⟨nextD, .inr nextI, nextC, nextC_ok, jumpTargets, nextCuts [1453], _, nextOpen, nextOpen_ok, rfl, rfl, rfl, rfl, rfl⟩

end

#guard_axioms nextD
#guard_axioms nextI
#guard_axioms nextOpen_ok
#guard_axioms nextC_ok

end ProverX64V3Clmul.KeccakGkr.OpenFn
