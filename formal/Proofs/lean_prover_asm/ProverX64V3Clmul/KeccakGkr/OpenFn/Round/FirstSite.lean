module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.JobSite
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextSite

/-!
# `open`'s dispatch of the first step rows: the kit's walks (x86-64)

`map_reduce_with_state` is inlined in `open`; it dispatches `rows_and_sums`' claim closure (`KeccakGkr.RowsSums`) as `open` calls it. The head is the `IN_TASK` test at directive `965`; the pool's path calls
`drain` at `1021`, the inline path calls the closure at `1096`; both clear `IN_TASK` at `1097`.

`firstK` is the site's numbers; `firstD` and `firstI` are the kit's `DispCode` and `InlCodeT` of the pinned code; `firstC` is the site's window and wait for the pool's contract (`SiteCert`); `firstKit` is all of them.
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
abbrev firstCuts (l : List Nat) : List Nat := l ++ [1089] ++ (jumpTargets.map Prod.snd).filter (3210 ≤ ·)

/-- The head's test of fewer than two tasks is one of the steps' variables. -/
@[expose] def firstN : SBool := .cmp .ult .W32 (.reg .rbp) (.lit 11)

/-- The site's numbers. The head makes the count, the chunks of the rows. -/
@[expose] def firstK : DispSite where
  head := 965
  inl := 1092
  back := 1022
  tback := 1097
  clear := 1097
  done := 1099
  fsz := 840
  itS := .reg .r15
  nS := .bin .shr .W64 (.bin .add .W64 (.load 0 560 8) (.lit 1023)) (.lit 10)
  nC := .reg .r14
  data := 456
  vt := ".Lanon.1c3fde9392cb6b7d548c96c127253740.14"
  tramp := ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12.entryLabel
  slots := [(256, 8, .lock), (384, 4, .zero)]
  hslots := []
  callRegs := [(.rbx, .kept .rbx), (.r13, .kept .r13)]
  outRegs := [(.rbx, .kept .rbx), (.r12, .word 80), (.r13, .kept .r13)]
  headRegs := [(.r12, .word 80)]
  itO := 64
  nt := some firstN

/-- The head's registers at the inline path and the pool. -/
@[expose] def firstRs : List (Reg64 × Sym) := [(.r14, firstK.nS), (.r15, firstK.itS), (.rbx, .reg .rbx), (.r12, .reg .r12), (.r13, .reg .r13)]

/-- The wake loop's registers. -/
@[expose] def firstR : WakeRegs := ⟨.rbp, .r14, .r15, .rbx, [.r12, .rbx, .r13]⟩

/-- The pool's path's cuts. -/
abbrev firstPool : List Nat := firstCuts [1891, 1019, 1901, 1025, 1036, 1041, 1099]

sym_walk kfirstHead := run code jumpTargets (firstCuts [1092, 981]) 965 firstK.headS
sym_walk kfirstLock := run code jumpTargets (firstPool) 981 (lockS 840)
sym_walk kfirstSetup := run code jumpTargets (firstPool) 1891 (wake0S .r12)
sym_walk kfirstCall := run code jumpTargets (firstPool) 1019 (callS 840)
sym_walk kfirstJ0 := run code jumpTargets (firstPool) 1022 (joinS .r12)
sym_walk kfirstClose := run code jumpTargets (firstPool) 1025 (joinS .r12)
sym_walk kfirstUn := run code jumpTargets (firstPool) 1041 (unS 840 64 256 .r12)
sym_walk kfirstWHead := run code jumpTargets (firstCuts [1901, 1019, 1908]) 1901 firstR.wakeS
sym_walk kfirstWPark := run code jumpTargets (firstCuts [1901, 1019, 1908]) 1908 firstR.parkSG
sym_walk kfirstWBack := run code jumpTargets (firstCuts [1901, 1019, 1908]) 1919 (init [])
sym_walk kfirstInl := run code jumpTargets (firstCuts [1097, 1099]) 1092 (inlS 840)
sym_walk kfirstClr := run code jumpTargets (firstCuts [1097, 1099]) 1097 (clrS firstK [.r15])
sym_walk kfirstOpen := run code jumpTargets (firstCuts [1010]) 981 (lockS 840)

variable [Kraken.Labels]

/-! Each check of the site's walks is a theorem of its own, so that no definition needs all of them at once. -/

omit [Kraken.Labels] in
theorem firstH_ok : leafOk firstK firstRs kfirstHead.S2 = true ∧ leafOk firstK firstRs kfirstHead.S3 = true ∧ leafOk firstK firstRs kfirstHead.S3 = true := by
  heavy_decide

/-- The head's walk. -/
@[expose] def firstH : HeadCode code firstK firstRs where
  jt := jumpTargets
  cuts := firstCuts [1092, 981]
  sIT := 3462
  sTopo := 3468
  pool := 981
  cN := firstN
  cT := topoC
  s0 := kfirstHead.S0
  s1 := kfirstHead.S1
  s2 := kfirstHead.S2
  s3 := kfirstHead.S3
  s4 := kfirstHead.S3
  wH := kfirstHead
  cN_eval := fun h ↦ by simp [firstK] at h
  cT_eval := topo_cT
  ok := firstH_ok
  okNt := fun _ h ↦ Option.some.inj h

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def firstW : WakeCodeG code firstR where
  jt := jumpTargets
  cuts := firstCuts [1901, 1019, 1908]
  head := 1901
  park := 1908
  back := 1919
  done := 1019
  h0 := kfirstWHead.S0
  h1 := kfirstWHead.S1
  h2 := kfirstWHead.S2
  wH_eq := kfirstWHead
  h0_S := by heavy_decide
  h1_S := by heavy_decide
  h2_S := by heavy_decide
  p0 := kfirstWPark.S0
  p1 := kfirstWPark.S1
  wP_eq := kfirstWPark
  p0_S := by heavy_decide
  p1_S := by heavy_decide
  o0 := kfirstWBack.S0
  wO_eq := kfirstWBack
  o0_S := by heavy_decide
  saved := by decide

omit [Kraken.Labels] in
theorem firstD_okL : leavesOk (lockGood firstK firstRs .r12 .r14 [.rbx, .r13] 1891 .rdx false) lockBad
    (leavesOf (run code jumpTargets firstPool 981 (lockS 840))) = true := by
  rw [kfirstLock]; heavy_decide

omit [Kraken.Labels] in
theorem firstD_okS : setupOk firstR .r12 .r14 (krW [.rbx, .r13] .rdx false) (DispWake.got firstW).sysR (DispWake.got firstW).head
    (leavesOf (run code jumpTargets firstPool 1891 (wake0S .r12))) = true := by
  rw [kfirstSetup]; heavy_decide

omit [Kraken.Labels] in
theorem firstD_okC : callOk .r12 (krW [.rbx, .r13] .rdx false) firstK.back (leavesOf (run code jumpTargets firstPool 1019 (callS 840))) = true := by
  rw [kfirstCall]; heavy_decide

omit [Kraken.Labels] in
theorem firstD_okJ : j0Ok .r12 [.rbx, .r13] 1025 .rdx false (leavesOf (run code jumpTargets firstPool 1022 (joinS .r12))) = true := by
  rw [kfirstJ0]; heavy_decide

omit [Kraken.Labels] in
theorem firstD_okCl : leavesOk (closeGood .r12 [.rbx, .r13] 1041 .rdx) (closeBad .rdx) (leavesOf (run code jumpTargets firstPool 1025 (joinS .r12))) = true := by
  rw [kfirstClose]; heavy_decide

omit [Kraken.Labels] in
theorem firstD_okU : leavesOk (unlockGood firstK [.rbx, .r13]) unlockBad
    (leavesOf (run code jumpTargets firstPool 1041 (unS 840 64 256 .r12))) = true := by
  rw [kfirstUn]; heavy_decide

/-- **The site's walks on the pool's path.** -/
@[expose] def firstD : DispCode code firstK where
  rs := firstRs
  H := firstH
  jt := jumpTargets
  cuts := firstPool
  pR := .r12
  lim := .r14
  kr := [.rbx, .r13]
  wake0 := 1891
  lvL := leavesOf (run code jumpTargets firstPool 981 (lockS 840))
  wL := kfirstLock.trans (by rw [kfirstLock]; rfl)
  okL := firstD_okL
  R := firstR
  Wk := .got firstW
  lvS := leavesOf (run code jumpTargets firstPool 1891 (wake0S .r12))
  wS := kfirstSetup.trans (by rw [kfirstSetup]; rfl)
  okS := firstD_okS
  okKr := by decide
  lvC := leavesOf (run code jumpTargets firstPool 1019 (callS 840))
  wC := kfirstCall.trans (by rw [kfirstCall]; rfl)
  okC := firstD_okC
  cl := 1025
  un := 1041
  lockO := 256
  lvJ := leavesOf (run code jumpTargets firstPool 1022 (joinS .r12))
  wJ := kfirstJ0.trans (by rw [kfirstJ0]; rfl)
  okJ := firstD_okJ
  lvCl := leavesOf (run code jumpTargets firstPool 1025 (joinS .r12))
  wCl := kfirstClose.trans (by rw [kfirstClose]; rfl)
  okCl := firstD_okCl
  lvU := leavesOf (run code jumpTargets firstPool 1041 (unS 840 64 256 .r12))
  wU := kfirstUn.trans (by rw [kfirstUn]; rfl)
  okU := firstD_okU
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

omit [Kraken.Labels] in
theorem firstI_okI : inlOkT firstK [(.r15, .it), (.rbx, .kept .rbx), (.r12, .kept .r12), (.r13, .kept .r13)]
    (leavesOf (run code jumpTargets (firstCuts [1097, 1099]) 1092 (inlS 840))) = true := by
  rw [kfirstInl]; heavy_decide

omit [Kraken.Labels] in
theorem firstI_okT : clrOk firstK [(.r15, .it), (.rbx, .kept .rbx), (.r12, .kept .r12), (.r13, .kept .r13)]
    (leavesOf (run code jumpTargets (firstCuts [1097, 1099]) 1097 (clrS firstK [.r15]))) = true := by
  rw [kfirstClr]; heavy_decide

/-- **The site's inline path and clear.** -/
@[expose] def firstI : InlCodeT code firstK firstRs where
  jt := jumpTargets
  cuts := firstCuts [1097, 1099]
  tr := [(.r15, .it), (.rbx, .kept .rbx), (.r12, .kept .r12), (.r13, .kept .r13)]
  itR := [.r15]
  lvI := leavesOf (run code jumpTargets (firstCuts [1097, 1099]) 1092 (inlS 840))
  wI := kfirstInl.trans (by rw [kfirstInl]; rfl)
  okI := firstI_okI
  lvT := leavesOf (run code jumpTargets (firstCuts [1097, 1099]) 1097 (clrS firstK [.r15]))
  wT := kfirstClr.trans (by rw [kfirstClr]; rfl)
  okT := firstI_okT
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-! ## The window and the wait -/

/-- **The lock's walk to the opening** (directive `1010`): the job's words written, `Pool::entry` unwritten. -/
theorem firstOpen : run code jumpTargets (firstCuts [1010]) firstH.pool (lockS 840) = some (leavesOf (run code jumpTargets (firstCuts [1010]) 981 (lockS 840))) :=
  kfirstOpen.trans (by rw [kfirstOpen]; rfl)

omit [Kraken.Labels] in
theorem firstOpen_ok : leavesOk (fun lf ↦ lockCore firstK firstRs .r12 1010 lf && (openRest lf && [Reg64.rbx, .r13].all fun r ↦ decide (lf.S.reg r = some (.reg r)))) lockBad
    (leavesOf (run code jumpTargets (firstCuts [1010]) 981 (lockS 840))) = true := by
  rw [kfirstOpen]; heavy_decide

/-- The site's window, from `Pool::entry`'s store to `drain`'s call, and its wait. -/
@[expose] def firstC : SiteCert where
  cert := ⟨1021, 1902, [.rbp], [], [], [(".LOpenOpen_305", 1891), (".LOpenOpen_306", 1897), (".LOpenOpen_307", 1901), (".LOpenOpen_181", 1019), (".LOpenOpen_523", 3504)]⟩
  opn := 1010
  fuel := 60
  pR := .r12
  keep := [.rbx, .r13]
  len := 20
  over := 19

omit [Kraken.Labels] in
theorem firstC_check : Open.check firstC.cert (firstC.fin code) code (firstC.head code) firstC.fuel firstC.opn (Open.openSt firstC.pR [] firstC.cert) = true := by decide +kernel

omit [Kraken.Labels] in
theorem firstC_regs : (firstC.table code).all (fun x ↦ decide (x.1 ≤ firstC.over) && (decide (x.1 ≠ firstC.over) || (decide (x.2.ph = .waited) &&
    firstC.waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem firstC_kept : (firstC.keep.all fun r ↦ decide ((firstC.fin code).regs.lookup r = some (.var (20 + r.idx)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem firstC_wait : Quiet.check firstC.pR [] (firstC.waitCode code) firstC.over (Quiet.start []) = true := by decide +kernel

omit [Kraken.Labels] in
theorem firstC_ok : firstC.Ok code where
  own := ⟨rfl, rfl⟩
  check := firstC_check
  fixed := by decide +kernel
  pool := by decide +kernel
  callee := by simp [firstC, Open.callee]
  kept := firstC_kept
  wait := firstC_wait
  regs := firstC_regs
  last := by decide +kernel

/-- **The site.** -/
@[expose] def firstKit : SiteKit firstK := ⟨firstD, .inr firstI, firstC, firstC_ok, jumpTargets, firstCuts [1010], _, firstOpen, firstOpen_ok, rfl, rfl, rfl, rfl, rfl⟩

end

#guard_axioms firstD
#guard_axioms firstI
#guard_axioms firstOpen_ok
#guard_axioms firstC_ok

end ProverX64V3Clmul.KeccakGkr.OpenFn
