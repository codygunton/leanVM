module

public import ProverX64V3Clmul.Runtime.DispKit.Spec
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Runtime.DispKit.Spec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1

/-!
# `prove_layer`'s dispatch of `skip_sums`: the kit's walks (x86-64)

`skip_sums` is inlined in `prove_layer`; its `map_reduce_with_state` dispatches Closure1
(`KeccakGkr.Skip`). The head is the `IN_TASK` test at directive `2557`; the pool's path calls
`drain` at `2610`, the inline path calls Closure1 at `2686`; both clear `IN_TASK` at `2687`. The
frame is `prove_layer`'s local area: `74480` bytes, RSP its `16`, so the word at `o(%rsp)` is at
region offset `o + 16`.

`skipK` is the site's numbers; `skipD` and `skipI` are the kit's `DispCode` and `InlCode` of the
pinned code.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCodeG)

set_option Elab.async false

public section

/-- The walks' cuts: the site's, the call of `resume_unwind`, the slow paths. -/
abbrev skipCuts (l : List Nat) : List Nat := l ++ [2678] ++ (jumpTargets.map Prod.snd).filter (9900 ≤ ·)

/-- The site's numbers. -/
@[expose] def skipK : DispSite where
  head := 2557
  inl := 2680
  back := 2611
  tback := 2687
  clear := 2687
  done := 2689
  fsz := 74480
  itS := .reg .r14
  nS := .reg .rbx
  data := 1152
  vt := ".Lanon.1c3fde9392cb6b7d548c96c127253740.2"
  tramp := ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.entryLabel
  slots := [(80, 8, .lock), (48, 4, .zero)]
  hslots := []
  callRegs := [(.r12, .kept .r12)]
  outRegs := [(.r12, .kept .r12), (.r13, .word 208)]
  headRegs := [(.r13, .word 208)]
  itO := 40

/-- The head's registers at the inline path and the pool. -/
@[expose] def skipRs : List (Reg64 × Sym) :=
  [(.rbx, .reg .rbx), (.r14, .reg .r14), (.r12, .reg .r12), (.r13, .reg .r13)]

/-- The wake loop's registers. -/
@[expose] def skipR : WakeRegs := ⟨.r15, .rbx, .r14, .rbp, [.r12, .r13]⟩

/-- The pool's path's cuts. -/
abbrev poolCuts : List Nat := skipCuts [5092, 2608, 5102, 2614, 2625, 2630, 2689]

sym_walk ksHead := run code jumpTargets (skipCuts [2680, 2570]) 2557 skipK.headS
sym_walk ksLock := run code jumpTargets poolCuts 2570 (lockS 74480)
sym_walk ksSetup := run code jumpTargets poolCuts 5092 (wake0S .r13)
sym_walk ksCall := run code jumpTargets poolCuts 2608 (callS 74480)
sym_walk ksJ0 := run code jumpTargets poolCuts 2611 (joinS .r13)
sym_walk ksClose := run code jumpTargets poolCuts 2614 (joinS .r13)
sym_walk ksUn := run code jumpTargets poolCuts 2630 (unS 74480 40 80 .r13 [] false)
sym_walk ksWHead := run code jumpTargets (skipCuts [5102, 2608, 5109]) 5102 skipR.wakeS
sym_walk ksWPark := run code jumpTargets (skipCuts [5102, 2608, 5109]) 5109 skipR.parkSG
sym_walk ksWBack := run code jumpTargets (skipCuts [5102, 2608, 5109]) 5120 (init [])
sym_walk ksInl := run code jumpTargets (skipCuts [2687, 2689]) 2680 (inlS 74480)
sym_walk ksClr := run code jumpTargets (skipCuts [2687, 2689]) 2687 (clrS skipK [.r14])

/-- A walk's leaves. -/
def lvOf : Option (List Leaf) → List Leaf
  | some l => l
  | none => []

variable [Host]

/-! Each check of the site's walks is a theorem of its own, so that no definition needs all of them at once. -/

theorem skipH_cN (env : Env) (n : Nat) (hn : n < 2 ^ 64) (h : skipK.nS.eval env = BitVec.ofNat 64 n) :
    (SBool.cmp .ult .W64 (.reg .rbx) (.lit 2)).eval env = decide (n < 2) := by
  show CmpOp.apply .ult .W64 ((Sym.reg .rbx).eval env) (BitVec.ofNat 64 2) = _
  rw [show (Sym.reg .rbx).eval env = _ from h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]

theorem skipH_cT (env : Env) (perf eff : Nat) (hp : env.load 2 0 8 = BitVec.ofNat 64 perf) (he : env.load 2 8 8 = BitVec.ofNat 64 eff) :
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

omit [Host] in
theorem skipH_ok : leafOk skipK skipRs ksHead.S2 = true ∧ leafOk skipK skipRs ksHead.S3 = true ∧ leafOk skipK skipRs ksHead.S3 = true := by
  heavy_decide

/-- The head's walk. -/
@[expose] def skipH : HeadCode code skipK skipRs where
  jt := jumpTargets
  cuts := skipCuts [2680, 2570]
  sIT := 10105
  sTopo := 10111
  pool := 2570
  cN := .cmp .ult .W64 (.reg .rbx) (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := ksHead.S0
  s1 := ksHead.S1
  s2 := ksHead.S2
  s3 := ksHead.S3
  s4 := ksHead.S3
  wH := ksHead
  cN_eval := fun _ ↦ skipH_cN
  cT_eval := skipH_cT
  ok := skipH_ok

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def skipW : WakeCodeG code skipR where
  jt := jumpTargets
  cuts := skipCuts [5102, 2608, 5109]
  head := 5102
  park := 5109
  back := 5120
  done := 2608
  h0 := ksWHead.S0
  h1 := ksWHead.S1
  h2 := ksWHead.S2
  wH_eq := ksWHead
  h0_S := by heavy_decide
  h1_S := by heavy_decide
  h2_S := by heavy_decide
  p0 := ksWPark.S0
  p1 := ksWPark.S1
  wP_eq := ksWPark
  p0_S := by heavy_decide
  p1_S := by heavy_decide
  o0 := ksWBack.S0
  wO_eq := ksWBack
  o0_S := by heavy_decide
  saved := by decide

local notation "skipOkL" => leavesOk (lockGood skipK skipRs .r13 .rbx [.r12] 5092 .rdx false) lockBad
local notation "skipLvL" => lvOf (run code jumpTargets poolCuts 2570 (lockS 74480))

/-! The lock's leaves, one declaration each: a check keeps what it evaluated until its declaration ends. -/

omit [Host] in
private theorem skipD_okL0 : skipOkL ((skipLvL.drop 0).take 1) = true := by rw [ksLock]; heavy_decide
omit [Host] in
private theorem skipD_okL1 : skipOkL ((skipLvL.drop 1).take 1) = true := by rw [ksLock]; heavy_decide
omit [Host] in
private theorem skipD_okL2 : skipOkL ((skipLvL.drop 2).take 1) = true := by rw [ksLock]; heavy_decide
omit [Host] in
private theorem skipD_okL3 : skipOkL ((skipLvL.drop 3).take 1) = true := by rw [ksLock]; heavy_decide
omit [Host] in
private theorem skipD_okL4 : skipOkL ((skipLvL.drop 4).take 1) = true := by rw [ksLock]; heavy_decide
omit [Host] in
private theorem skipD_okL5 : skipOkL ((skipLvL.drop 5).take 1) = true := by rw [ksLock]; heavy_decide
omit [Host] in
private theorem skipD_okL6 : skipOkL ((skipLvL.drop 6).take 1) = true := by rw [ksLock]; heavy_decide
omit [Host] in
private theorem skipD_okL7 : skipOkL (skipLvL.drop 7) = true := by rw [ksLock]; rfl

omit [Host] in
theorem skipD_okL : skipOkL skipLvL = true := by
  have h := ProverAsm.all_drop_of 0 1 skipD_okL0 <| ProverAsm.all_drop_of 1 1 skipD_okL1 <|
    ProverAsm.all_drop_of 2 1 skipD_okL2 <| ProverAsm.all_drop_of 3 1 skipD_okL3 <| ProverAsm.all_drop_of 4 1 skipD_okL4 <|
    ProverAsm.all_drop_of 5 1 skipD_okL5 <| ProverAsm.all_drop_of 6 1 skipD_okL6 skipD_okL7
  rwa [List.drop_zero] at h

omit [Host] in
theorem skipD_okS : setupOk skipR .r13 .rbx (krW [.r12] .rdx false) (DispWake.got skipW).sysR (DispWake.got skipW).head
    (lvOf (run code jumpTargets poolCuts 5092 (wake0S .r13))) = true := by
  rw [ksSetup]; heavy_decide

omit [Host] in
theorem skipD_okC : callOk .r13 (krW [.r12] .rdx false) skipK.back (lvOf (run code jumpTargets poolCuts 2608 (callS 74480))) = true := by
  rw [ksCall]; heavy_decide

omit [Host] in
theorem skipD_okJ : j0Ok .r13 [.r12] 2614 .rdx false (lvOf (run code jumpTargets poolCuts 2611 (joinS .r13))) = true := by
  rw [ksJ0]; heavy_decide

omit [Host] in
theorem skipD_okCl : leavesOk (closeGood .r13 [.r12] 2630 .rdx) (closeBad .rdx) (lvOf (run code jumpTargets poolCuts 2614 (joinS .r13))) = true := by
  rw [ksClose]; heavy_decide

omit [Host] in
theorem skipD_okU : leavesOk (unlockGood skipK [.r12]) unlockBad
    (lvOf (run code jumpTargets poolCuts 2630 (unS 74480 40 80 .r13 [] false))) = true := by
  rw [ksUn]; heavy_decide

/-- **The site's walks on the pool's path.** -/
@[expose] def skipD : DispCode code skipK where
  rs := skipRs
  H := skipH
  jt := jumpTargets
  cuts := poolCuts
  pR := .r13
  lim := .rbx
  kr := [.r12]
  wake0 := 5092
  lvL := lvOf (run code jumpTargets poolCuts 2570 (lockS 74480))
  wL := ksLock.trans (by rw [ksLock]; rfl)
  okL := skipD_okL
  R := skipR
  Wk := .got skipW
  lvS := lvOf (run code jumpTargets poolCuts 5092 (wake0S .r13))
  wS := ksSetup.trans (by rw [ksSetup]; rfl)
  okS := skipD_okS
  okKr := by decide
  lvC := lvOf (run code jumpTargets poolCuts 2608 (callS 74480))
  wC := ksCall.trans (by rw [ksCall]; rfl)
  okC := skipD_okC
  cl := 2614
  un := 2630
  lockO := 80
  lk := false
  lvJ := lvOf (run code jumpTargets poolCuts 2611 (joinS .r13))
  wJ := ksJ0.trans (by rw [ksJ0]; rfl)
  okJ := skipD_okJ
  lvCl := lvOf (run code jumpTargets poolCuts 2614 (joinS .r13))
  wCl := ksClose.trans (by rw [ksClose]; rfl)
  okCl := skipD_okCl
  lvU := lvOf (run code jumpTargets poolCuts 2630 (unS 74480 40 80 .r13 [] false))
  wU := ksUn.trans (by rw [ksUn]; rfl)
  okU := skipD_okU
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

omit [Host] in
theorem skipI_okI : inlOk skipK [(.r14, .it), (.r12, .kept .r12), (.r13, .kept .r13)]
    (lvOf (run code jumpTargets (skipCuts [2687, 2689]) 2680 (inlS 74480))) = true := by
  rw [ksInl]; heavy_decide

omit [Host] in
theorem skipI_okT : clrOk skipK [(.r14, .it), (.r12, .kept .r12), (.r13, .kept .r13)]
    (lvOf (run code jumpTargets (skipCuts [2687, 2689]) 2687 (clrS skipK [.r14]))) = true := by
  rw [ksClr]; heavy_decide

/-- **The site's inline path and clear.** -/
@[expose] def skipI : InlCode code skipK skipRs where
  jt := jumpTargets
  cuts := skipCuts [2687, 2689]
  tr := [(.r14, .it), (.r12, .kept .r12), (.r13, .kept .r13)]
  itR := [.r14]
  lvI := lvOf (run code jumpTargets (skipCuts [2687, 2689]) 2680 (inlS 74480))
  wI := ksInl.trans (by rw [ksInl]; rfl)
  okI := skipI_okI
  lvT := lvOf (run code jumpTargets (skipCuts [2687, 2689]) 2687 (clrS skipK [.r14]))
  wT := ksClr.trans (by rw [ksClr]; rfl)
  okT := skipI_okT
  lvE := lvOf (run code jumpTargets (skipCuts [2687, 2689]) 2687 (clrS skipK [.r14]))
  wE := ksClr.trans (by rw [ksClr]; rfl)
  okE := skipI_okT
  okItR := by decide
  okRs := by decide
  okSv := by decide

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
