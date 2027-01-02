module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.JobSite
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1

/-!
# `open`'s dispatch of the slices: the kit's walks (x86-64)

`map_reduce_with_state` is inlined in `open`; it dispatches `slot_slices`' claim closure (`KeccakGkr.SlotSlices`). The head is the `IN_TASK` test at directive `2099`; the pool's path calls `drain` at `2156`, the inline path
calls the closure at `2232`, or goes on with no task; both clear `IN_TASK` at `2234`.

`sliceK` is the site's numbers; `sliceD` and `sliceI` are the kit's `DispCode` and `InlCode` of the pinned code; `sliceC` is the site's window and wait for the pool's contract (`SiteCert`); `sliceKit` is all of them.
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
abbrev sliceCuts (l : List Nat) : List Nat := l ++ [2220] ++ (jumpTargets.map Prod.snd).filter (3210 ≤ ·)

/-- The site's numbers. The head makes the count, a task for each `256` steps of a slot. -/
@[expose] def sliceK : DispSite where
  head := 2099
  inl := 2225
  back := 2157
  tback := 2233
  clear := 2233
  done := 2235
  fsz := 840
  itS := .reg .r12
  nS := .bin .shl .W64 (.bin .shr .W64 (.load 0 560 8) (.lit 8)) (.reg .r13)
  nC := .reg .r14
  data := 640
  vt := ".Lanon.1c3fde9392cb6b7d548c96c127253740.10"
  tramp := ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.entryLabel
  slots := [(32, 8, .lock), (480, 4, .zero)]
  hslots := []
  callRegs := [(.rbx, .kept .rbx), (.r15, .kept .r15)]
  outRegs := [(.rbx, .kept .rbx), (.r15, .kept .r15)]
  headRegs := []
  itO := 64

/-- The head's registers at the inline path and the pool. -/
@[expose] def sliceRs : List (Reg64 × Sym) := [(.r14, sliceK.nS), (.r12, sliceK.itS), (.rbx, .reg .rbx), (.r15, .reg .r15)]

/-- The wake loop's registers. -/
@[expose] def sliceR : WakeRegs := ⟨.rbp, .r14, .r13, .rbx, [.r12, .rbx, .r15]⟩

/-- The pool's path's cuts. -/
abbrev slicePool : List Nat := sliceCuts [2264, 2153, 2273, 2159, 2169, 2174, 2235]

sym_walk ksliceHead := run code jumpTargets (sliceCuts [2225, 2115]) 2099 sliceK.headS
sym_walk ksliceLock := run code jumpTargets (slicePool) 2115 (lockS 840)
sym_walk ksliceSetup := run code jumpTargets (slicePool) 2264 (wake0S .r12)
sym_walk ksliceCall := run code jumpTargets (slicePool) 2153 (callS 840)
sym_walk ksliceJ0 := run code jumpTargets (slicePool) 2157 (joinS .r12)
sym_walk ksliceClose := run code jumpTargets (slicePool) 2159 (joinS .r12)
sym_walk ksliceUn := run code jumpTargets (slicePool) 2174 (unS 840 64 32 .r12)
sym_walk ksliceWHead := run code jumpTargets (sliceCuts [2273, 2153, 2280]) 2273 sliceR.wakeS
sym_walk ksliceWPark := run code jumpTargets (sliceCuts [2273, 2153, 2280]) 2280 sliceR.parkSG
sym_walk ksliceWBack := run code jumpTargets (sliceCuts [2273, 2153, 2280]) 2292 (init [])
sym_walk ksliceInl := run code jumpTargets (sliceCuts [2233, 2235]) 2225 (inlS 840)
sym_walk ksliceClr := run code jumpTargets (sliceCuts [2233, 2235]) 2233 (clrS sliceK [.r12])
sym_walk ksliceOpen := run code jumpTargets (sliceCuts [2144]) 2115 (lockS 840)

variable [Kraken.Labels]

/-! Each check of the site's walks is a theorem of its own, so that no definition needs all of them at once. -/

theorem sliceH_cN (env : Env) (n : Nat) (hn : n < 2 ^ 64) (h : sliceK.nS.eval env = BitVec.ofNat 64 n) : (SBool.cmp .ult .W64 sliceK.nS (.lit 2)).eval env = decide (n < 2) := by
  show CmpOp.apply .ult .W64 (sliceK.nS.eval env) (BitVec.ofNat 64 2) = _
  rw [h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]

omit [Kraken.Labels] in
theorem sliceH_ok : leafOk sliceK sliceRs ksliceHead.S2 = true ∧ leafOk sliceK sliceRs ksliceHead.S3 = true ∧ leafOk sliceK sliceRs ksliceHead.S3 = true := by
  heavy_decide

/-- The head's walk. -/
@[expose] def sliceH : HeadCode code sliceK sliceRs where
  jt := jumpTargets
  cuts := sliceCuts [2225, 2115]
  sIT := 3624
  sTopo := 3631
  pool := 2115
  cN := .cmp .ult .W64 sliceK.nS (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := ksliceHead.S0
  s1 := ksliceHead.S1
  s2 := ksliceHead.S2
  s3 := ksliceHead.S3
  s4 := ksliceHead.S3
  wH := ksliceHead
  cN_eval := fun _ ↦ sliceH_cN
  cT_eval := ProverX64V3Clmul.KeccakGkr.ProveLayer.partH_cT
  ok := sliceH_ok

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def sliceW : WakeCodeG code sliceR where
  jt := jumpTargets
  cuts := sliceCuts [2273, 2153, 2280]
  head := 2273
  park := 2280
  back := 2292
  done := 2153
  h0 := ksliceWHead.S0
  h1 := ksliceWHead.S1
  h2 := ksliceWHead.S2
  wH_eq := ksliceWHead
  h0_S := by heavy_decide
  h1_S := by heavy_decide
  h2_S := by heavy_decide
  p0 := ksliceWPark.S0
  p1 := ksliceWPark.S1
  wP_eq := ksliceWPark
  p0_S := by heavy_decide
  p1_S := by heavy_decide
  o0 := ksliceWBack.S0
  wO_eq := ksliceWBack
  o0_S := by heavy_decide
  saved := by decide

omit [Kraken.Labels] in
theorem sliceD_okL : leavesOk (lockGood sliceK sliceRs .r12 .r14 [.rbx, .r15] 2264 .rdx false) lockBad
    (leavesOf (run code jumpTargets slicePool 2115 (lockS 840))) = true := by
  rw [ksliceLock]; heavy_decide

omit [Kraken.Labels] in
theorem sliceD_okS : setupOk sliceR .r12 .r14 (krW [.rbx, .r15] .rdx false) (DispWake.got sliceW).sysR (DispWake.got sliceW).head
    (leavesOf (run code jumpTargets slicePool 2264 (wake0S .r12))) = true := by
  rw [ksliceSetup]; heavy_decide

omit [Kraken.Labels] in
theorem sliceD_okC : callOk .r12 (krW [.rbx, .r15] .rdx false) sliceK.back (leavesOf (run code jumpTargets slicePool 2153 (callS 840))) = true := by
  rw [ksliceCall]; heavy_decide

omit [Kraken.Labels] in
theorem sliceD_okJ : j0Ok .r12 [.rbx, .r15] 2159 .rdx false (leavesOf (run code jumpTargets slicePool 2157 (joinS .r12))) = true := by
  rw [ksliceJ0]; heavy_decide

omit [Kraken.Labels] in
theorem sliceD_okCl : leavesOk (closeGood .r12 [.rbx, .r15] 2174 .rdx) (closeBad .rdx) (leavesOf (run code jumpTargets slicePool 2159 (joinS .r12))) = true := by
  rw [ksliceClose]; heavy_decide

omit [Kraken.Labels] in
theorem sliceD_okU : leavesOk (unlockGood sliceK [.rbx, .r15]) unlockBad
    (leavesOf (run code jumpTargets slicePool 2174 (unS 840 64 32 .r12))) = true := by
  rw [ksliceUn]; heavy_decide

/-- **The site's walks on the pool's path.** -/
@[expose] def sliceD : DispCode code sliceK where
  rs := sliceRs
  H := sliceH
  jt := jumpTargets
  cuts := slicePool
  pR := .r12
  lim := .r14
  kr := [.rbx, .r15]
  wake0 := 2264
  lvL := leavesOf (run code jumpTargets slicePool 2115 (lockS 840))
  wL := ksliceLock.trans (by rw [ksliceLock]; rfl)
  okL := sliceD_okL
  R := sliceR
  Wk := .got sliceW
  lvS := leavesOf (run code jumpTargets slicePool 2264 (wake0S .r12))
  wS := ksliceSetup.trans (by rw [ksliceSetup]; rfl)
  okS := sliceD_okS
  okKr := by decide
  lvC := leavesOf (run code jumpTargets slicePool 2153 (callS 840))
  wC := ksliceCall.trans (by rw [ksliceCall]; rfl)
  okC := sliceD_okC
  cl := 2159
  un := 2174
  lockO := 32
  lvJ := leavesOf (run code jumpTargets slicePool 2157 (joinS .r12))
  wJ := ksliceJ0.trans (by rw [ksliceJ0]; rfl)
  okJ := sliceD_okJ
  lvCl := leavesOf (run code jumpTargets slicePool 2159 (joinS .r12))
  wCl := ksliceClose.trans (by rw [ksliceClose]; rfl)
  okCl := sliceD_okCl
  lvU := leavesOf (run code jumpTargets slicePool 2174 (unS 840 64 32 .r12))
  wU := ksliceUn.trans (by rw [ksliceUn]; rfl)
  okU := sliceD_okU
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

omit [Kraken.Labels] in
theorem sliceI_okI : inlOk sliceK [(.r12, .it), (.rbx, .kept .rbx), (.r15, .kept .r15)]
    (leavesOf (run code jumpTargets (sliceCuts [2233, 2235]) 2225 (inlS 840))) = true := by
  rw [ksliceInl]; heavy_decide

omit [Kraken.Labels] in
theorem sliceI_okT : clrOk sliceK [(.r12, .it), (.rbx, .kept .rbx), (.r15, .kept .r15)]
    (leavesOf (run code jumpTargets (sliceCuts [2233, 2235]) 2233 (clrS sliceK [.r12]))) = true := by
  rw [ksliceClr]; heavy_decide

/-- **The site's inline path and clear.** -/
@[expose] def sliceI : InlCode code sliceK sliceRs where
  jt := jumpTargets
  cuts := sliceCuts [2233, 2235]
  tr := [(.r12, .it), (.rbx, .kept .rbx), (.r15, .kept .r15)]
  itR := [.r12]
  lvI := leavesOf (run code jumpTargets (sliceCuts [2233, 2235]) 2225 (inlS 840))
  wI := ksliceInl.trans (by rw [ksliceInl]; rfl)
  okI := sliceI_okI
  lvT := leavesOf (run code jumpTargets (sliceCuts [2233, 2235]) 2233 (clrS sliceK [.r12]))
  wT := ksliceClr.trans (by rw [ksliceClr]; rfl)
  okT := sliceI_okT
  lvE := leavesOf (run code jumpTargets (sliceCuts [2233, 2235]) 2233 (clrS sliceK [.r12]))
  wE := ksliceClr.trans (by rw [ksliceClr]; rfl)
  okE := sliceI_okT
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-! ## The window and the wait -/

/-- **The lock's walk to the opening** (directive `2144`): the job's words written, `Pool::entry` unwritten. -/
theorem sliceOpen : run code jumpTargets (sliceCuts [2144]) sliceH.pool (lockS 840) = some (leavesOf (run code jumpTargets (sliceCuts [2144]) 2115 (lockS 840))) :=
  ksliceOpen.trans (by rw [ksliceOpen]; rfl)

omit [Kraken.Labels] in
theorem sliceOpen_ok : leavesOk (fun lf ↦ lockCore sliceK sliceRs .r12 2144 lf && (openRest lf && [Reg64.rbx, .r15].all fun r ↦ decide (lf.S.reg r = some (.reg r)))) lockBad
    (leavesOf (run code jumpTargets (sliceCuts [2144]) 2115 (lockS 840))) = true := by
  rw [ksliceOpen]; heavy_decide

/-- The site's window, from `Pool::entry`'s store to `drain`'s call, and its wait. -/
@[expose] def sliceC : SiteCert where
  cert := ⟨2156, 2274, [.rbp], [], [], [(".LOpenOpen_370", 2264), (".LOpenOpen_371", 2269), (".LOpenOpen_372", 2273), (".LOpenOpen_347", 2153), (".LOpenOpen_544", 3665)]⟩
  opn := 2144
  fuel := 60
  pR := .r12
  keep := [.rbx, .r15]
  len := 18
  over := 17

omit [Kraken.Labels] in
theorem sliceC_check : Open.check sliceC.cert (sliceC.fin code) code (sliceC.head code) sliceC.fuel sliceC.opn (Open.openSt sliceC.pR [] sliceC.cert) = true := by decide +kernel

omit [Kraken.Labels] in
theorem sliceC_regs : (sliceC.table code).all (fun x ↦ decide (x.1 ≤ sliceC.over) && (decide (x.1 ≠ sliceC.over) || (decide (x.2.ph = .waited) &&
    sliceC.waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem sliceC_kept : (sliceC.keep.all fun r ↦ decide ((sliceC.fin code).regs.lookup r = some (.var (20 + r.idx)))) = true := by decide +kernel

omit [Kraken.Labels] in
theorem sliceC_wait : Quiet.check sliceC.pR [] (sliceC.waitCode code) sliceC.over (Quiet.start []) = true := by decide +kernel

omit [Kraken.Labels] in
theorem sliceC_ok : sliceC.Ok code where
  own := ⟨rfl, rfl⟩
  check := sliceC_check
  fixed := by decide +kernel
  pool := by decide +kernel
  callee := by simp [sliceC, Open.callee]
  kept := sliceC_kept
  wait := sliceC_wait
  regs := sliceC_regs
  last := by decide +kernel

/-- **The site.** -/
@[expose] def sliceKit : SiteKit sliceK := ⟨sliceD, .inl sliceI, sliceC, sliceC_ok, jumpTargets, sliceCuts [2144], _, sliceOpen, sliceOpen_ok, rfl, rfl, rfl, rfl, rfl⟩

end

#guard_axioms sliceD
#guard_axioms sliceI
#guard_axioms sliceOpen_ok
#guard_axioms sliceC_ok

end ProverX64V3Clmul.KeccakGkr.OpenFn
