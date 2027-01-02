module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipSite
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipSite
public import ProverX64V3Clmul.Runtime.DispKit.SiteCert

/-!
# `prove_layer`'s dispatch of `pack_products_buckets`: the kit's walks (x86-64)

`map_reduce_with_state` is inlined in `prove_layer`; it dispatches `drain_into_slots`' closure (`KeccakGkr.Layer.Buckets`). The head is the `IN_TASK` test at directive `603`; the pool's path calls
`drain` at `660`, the inline path calls the closure at `738`; both clear `IN_TASK` at `739`. The frame is as in `SkipSite`.

`partK` is the site's numbers; `partD` and `partI` are the kit's `DispCode` and `InlCode` of the pinned code; `partC` is the site's window and wait for the pool's contract (`SiteCert`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCodeG)

set_option Elab.async false

public section

/-- The walks' cuts: the site's, the call of `resume_unwind`, the slow paths. -/
abbrev partCuts (l : List Nat) : List Nat := l ++ [730] ++ (jumpTargets.map Prod.snd).filter (9900 ≤ ·)

/-- The site's numbers. The head makes the count: the rounds times the blocks. -/
@[expose] def partK : DispSite where
  head := 603
  inl := 732
  back := 661
  tback := 739
  clear := 739
  done := 741
  fsz := 74480
  itS := .bin .add .W64 (.reg .rax) (.label ProverAsm.Runtime.inTaskDtpoffLabel)
  nS := .bin .mul .W64 (.reg .r13) (.load 0 528 8)
  nC := .reg .r13
  data := 4944
  vt := ".Lanon.1c3fde9392cb6b7d548c96c127253740.7"
  tramp := "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaOk65H_5alloc3vec3VecANtNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover4Partj640_EIBM_AB1j_jc0_EEIBM_NtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192UnreducedEENCINvB4_21map_reduce_with_stateBK_B2v_NCNvMs0_B1l_NtB1l_5Layer21pack_products_buckets0NCB4q_s_0NCB4q_s0_0NCB4q_s1_0E0Es_0B1n_"
  slots := [(40, 8, .it), (80, 8, .lock), (176, 4, .zero)]
  hslots := [(40, 8, .it)]
  callRegs := [(.rbp, .kept .rbp), (.r14, .kept .r14)]
  outRegs := [(.r12, .word 272), (.rbp, .kept .rbp), (.r14, .kept .r14)]
  headRegs := [(.r12, .word 272)]
  itO := 40

/-- The head's registers at the inline path and the pool. -/
@[expose] def partRs : List (Reg64 × Sym) := [(.r13, partK.nS), (.rbx, partK.itS), (.r12, .reg .r12), (.rbp, .reg .rbp), (.r14, .reg .r14)]

/-- The wake loop's registers. -/
@[expose] def partR : WakeRegs := ⟨.r13, .rbx, .r15, .r14, [.r12, .rbp, .r14]⟩

/-- The pool's path's cuts. -/
abbrev partPool : List Nat := partCuts [2382, 658, 2392, 664, 675, 680, 741]

sym_walk kpHead := run code jumpTargets (partCuts [732, 620]) 603 partK.headS
sym_walk kpLock := run code jumpTargets partPool 620 (lockS 74480)
sym_walk kpSetup := run code jumpTargets partPool 2382 (wake0S .r12)
sym_walk kpCall := run code jumpTargets partPool 658 (callS 74480)
sym_walk kpJ0 := run code jumpTargets partPool 661 (joinS .r12)
sym_walk kpClose := run code jumpTargets partPool 664 (joinS .r12)
sym_walk kpUn := run code jumpTargets partPool 680 (unS 74480 40 80 .r12)
sym_walk kpWHead := run code jumpTargets (partCuts [2392, 658, 2399]) 2392 partR.wakeS
sym_walk kpWPark := run code jumpTargets (partCuts [2392, 658, 2399]) 2399 partR.parkSG
sym_walk kpWBack := run code jumpTargets (partCuts [2392, 658, 2399]) 2410 (init [])
sym_walk kpInl := run code jumpTargets (partCuts [739, 741]) 732 (inlS 74480)
sym_walk kpClr := run code jumpTargets (partCuts [739, 741]) 739 (clrS partK [.rbx])
sym_walk kpOpen := run code jumpTargets (partCuts [649]) 620 (lockS 74480)

/-- A walk's leaves. -/
@[expose] def leavesOf : Option (List Leaf) → List Leaf
  | some l => l
  | none => []

variable [Kraken.Labels]

/-! Each check of the site's walks is a theorem of its own, so that no definition needs all of them at once. -/

theorem partH_cN (env : Env) (n : Nat) (hn : n < 2 ^ 64) (h : partK.nS.eval env = BitVec.ofNat 64 n) :
    (SBool.cmp .ult .W64 partK.nS (.lit 2)).eval env = decide (n < 2) := by
  show CmpOp.apply .ult .W64 (partK.nS.eval env) (BitVec.ofNat 64 2) = _
  rw [h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]

theorem partH_cT (env : Env) (perf eff : Nat) (hp : env.load 2 0 8 = BitVec.ofNat 64 perf) (he : env.load 2 8 8 = BitVec.ofNat 64 eff) :
    ((SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
      (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))).eval env = decide ((eff + perf) % 2 ^ 64 < 2) := by
  have hx : (Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env =
      BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
    show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
    rw [he, hp, ProverX64V3Clmul.Trace.add_ofNat_apply]
    apply BitVec.eq_of_toNat_eq
    simp
  show (CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 _ (BitVec.ofNat 64 1)) = _
  rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide),
    ProverX64V3Clmul.Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

omit [Kraken.Labels] in
theorem partH_ok : leafOk partK partRs kpHead.S2 = true ∧ leafOk partK partRs kpHead.S3 = true ∧ leafOk partK partRs kpHead.S3 = true := by
  heavy_decide

/-- The head's walk. -/
@[expose] def partH : HeadCode code partK partRs where
  jt := jumpTargets
  cuts := partCuts [732, 620]
  sIT := 9973
  sTopo := 9979
  pool := 620
  cN := .cmp .ult .W64 partK.nS (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := kpHead.S0
  s1 := kpHead.S1
  s2 := kpHead.S2
  s3 := kpHead.S3
  s4 := kpHead.S3
  wH := kpHead
  cN_eval := fun _ ↦ partH_cN
  cT_eval := partH_cT
  ok := partH_ok

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def partW : WakeCodeG code partR where
  jt := jumpTargets
  cuts := partCuts [2392, 658, 2399]
  head := 2392
  park := 2399
  back := 2410
  done := 658
  h0 := kpWHead.S0
  h1 := kpWHead.S1
  h2 := kpWHead.S2
  wH_eq := kpWHead
  h0_S := by heavy_decide
  h1_S := by heavy_decide
  h2_S := by heavy_decide
  p0 := kpWPark.S0
  p1 := kpWPark.S1
  wP_eq := kpWPark
  p0_S := by heavy_decide
  p1_S := by heavy_decide
  o0 := kpWBack.S0
  wO_eq := kpWBack
  o0_S := by heavy_decide
  saved := by decide

omit [Kraken.Labels] in
theorem partD_okL : leavesOk (lockGood partK partRs .r12 .rbx [.rbp, .r14] 2382 .rdx false) lockBad
    (leavesOf (run code jumpTargets partPool 620 (lockS 74480))) = true := by
  rw [kpLock]; heavy_decide

omit [Kraken.Labels] in
theorem partD_okS : setupOk partR .r12 .rbx (krW [.rbp, .r14] .rdx false) (DispWake.got partW).sysR (DispWake.got partW).head
    (leavesOf (run code jumpTargets partPool 2382 (wake0S .r12))) = true := by
  rw [kpSetup]; heavy_decide

omit [Kraken.Labels] in
theorem partD_okC : callOk .r12 (krW [.rbp, .r14] .rdx false) partK.back (leavesOf (run code jumpTargets partPool 658 (callS 74480))) = true := by
  rw [kpCall]; heavy_decide

omit [Kraken.Labels] in
theorem partD_okJ : j0Ok .r12 [.rbp, .r14] 664 .rdx false (leavesOf (run code jumpTargets partPool 661 (joinS .r12))) = true := by
  rw [kpJ0]; heavy_decide

omit [Kraken.Labels] in
theorem partD_okCl : leavesOk (closeGood .r12 [.rbp, .r14] 680 .rdx) (closeBad .rdx) (leavesOf (run code jumpTargets partPool 664 (joinS .r12))) = true := by
  rw [kpClose]; heavy_decide

omit [Kraken.Labels] in
theorem partD_okU : leavesOk (unlockGood partK [.rbp, .r14]) unlockBad
    (leavesOf (run code jumpTargets partPool 680 (unS 74480 40 80 .r12))) = true := by
  rw [kpUn]; heavy_decide

/-- **The site's walks on the pool's path.** -/
@[expose] def partD : DispCode code partK where
  rs := partRs
  H := partH
  jt := jumpTargets
  cuts := partPool
  pR := .r12
  lim := .rbx
  kr := [.rbp, .r14]
  wake0 := 2382
  lvL := leavesOf (run code jumpTargets partPool 620 (lockS 74480))
  wL := kpLock.trans (by rw [kpLock]; rfl)
  okL := partD_okL
  R := partR
  Wk := .got partW
  lvS := leavesOf (run code jumpTargets partPool 2382 (wake0S .r12))
  wS := kpSetup.trans (by rw [kpSetup]; rfl)
  okS := partD_okS
  okKr := by decide
  lvC := leavesOf (run code jumpTargets partPool 658 (callS 74480))
  wC := kpCall.trans (by rw [kpCall]; rfl)
  okC := partD_okC
  cl := 664
  un := 680
  lockO := 80
  lvJ := leavesOf (run code jumpTargets partPool 661 (joinS .r12))
  wJ := kpJ0.trans (by rw [kpJ0]; rfl)
  okJ := partD_okJ
  lvCl := leavesOf (run code jumpTargets partPool 664 (joinS .r12))
  wCl := kpClose.trans (by rw [kpClose]; rfl)
  okCl := partD_okCl
  lvU := leavesOf (run code jumpTargets partPool 680 (unS 74480 40 80 .r12))
  wU := kpUn.trans (by rw [kpUn]; rfl)
  okU := partD_okU
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

omit [Kraken.Labels] in
theorem partI_okI : inlOk partK [(.rbx, .it), (.r12, .kept .r12), (.rbp, .kept .rbp), (.r14, .kept .r14)]
    (leavesOf (run code jumpTargets (partCuts [739, 741]) 732 (inlS 74480))) = true := by
  rw [kpInl]; heavy_decide

omit [Kraken.Labels] in
theorem partI_okT : clrOk partK [(.rbx, .it), (.r12, .kept .r12), (.rbp, .kept .rbp), (.r14, .kept .r14)]
    (leavesOf (run code jumpTargets (partCuts [739, 741]) 739 (clrS partK [.rbx]))) = true := by
  rw [kpClr]; heavy_decide

/-- **The site's inline path and clear.** -/
@[expose] def partI : InlCode code partK partRs where
  jt := jumpTargets
  cuts := partCuts [739, 741]
  tr := [(.rbx, .it), (.r12, .kept .r12), (.rbp, .kept .rbp), (.r14, .kept .r14)]
  itR := [.rbx]
  lvI := leavesOf (run code jumpTargets (partCuts [739, 741]) 732 (inlS 74480))
  wI := kpInl.trans (by rw [kpInl]; rfl)
  okI := partI_okI
  lvT := leavesOf (run code jumpTargets (partCuts [739, 741]) 739 (clrS partK [.rbx]))
  wT := kpClr.trans (by rw [kpClr]; rfl)
  okT := partI_okT
  lvE := leavesOf (run code jumpTargets (partCuts [739, 741]) 739 (clrS partK [.rbx]))
  wE := kpClr.trans (by rw [kpClr]; rfl)
  okE := partI_okT
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-! ## The window and the wait -/

/-- **The lock's walk to the opening** (directive `649`): the job's words written, `Pool::entry` unwritten. -/
theorem partOpen : run code jumpTargets (partCuts [649]) partH.pool (lockS 74480) = some (leavesOf (run code jumpTargets (partCuts [649]) 620 (lockS 74480))) :=
  kpOpen.trans (by rw [kpOpen]; rfl)

omit [Kraken.Labels] in
theorem partOpen_ok : leavesOk (fun lf ↦ lockCore partK partRs .r12 649 lf && (openRest lf && [Reg64.rbp, .r14].all fun r ↦ decide (lf.S.reg r = some (.reg r)))) lockBad
    (leavesOf (run code jumpTargets (partCuts [649]) 620 (lockS 74480))) = true := by
  rw [kpOpen]; heavy_decide

/-- The site's window, from `Pool::entry`'s store to `drain`'s call, and its wait. The wake loop reads a worker's flag at `2393` and steps R13 by 24. -/
@[expose] def partC : SiteCert where
  cert := ⟨660, 2393, [.r13], [], [], [(".LProverProveLayer_257", 2382), (".LProverProveLayer_258", 2388), (".LProverProveLayer_259", 2392), (".LProverProveLayer_95", 658), (".LProverProveLayer_889", 10051)]⟩
  opn := 649
  fuel := 60
  pR := .r12
  keep := [.rbp, .r14]
  len := 20
  over := 19

omit [Kraken.Labels] in
theorem partC_ok : partC.Ok code where
  own := ⟨rfl, rfl⟩
  check := by decide +kernel
  fixed := by decide +kernel
  pool := by decide +kernel
  callee := by simp [partC, Open.callee]
  kept := by decide +kernel
  wait := by decide +kernel
  regs := by decide +kernel
  last := by decide +kernel

end

#guard_axioms partD
#guard_axioms partI
#guard_axioms partOpen_ok
#guard_axioms partC_ok

end ProverX64V3Clmul.KeccakGkr.ProveLayer
