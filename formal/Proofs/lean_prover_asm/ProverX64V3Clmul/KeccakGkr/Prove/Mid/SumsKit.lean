module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites
public import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites

/-!
# `Witness::prove`'s dispatches: the kit's walks for the sums' site (`1018 → 1153`) (x86-64)

`chunks_mut`'s dispatch of `step_sums`' closure, as `DispKitSites` has `map_collect`'s: the site's numbers (`kitK2`), the walks on the pool's path
(`kitD2`), the inline path and the clear (`kitI2`), and the lock's walk to the store that opens the dispatch (`open2`, directive `1059`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCodeG)

set_option Elab.async false

public section

/-- The site's numbers. The lock's address is in the frame (code `296`); the "was panicking" flag is in R14, which the release only tests. -/
@[expose] def kitK2 : DispSite where
  head := 1018
  inl := 1143
  back := 1072
  tback := 1151
  clear := 1151
  done := 1153
  itS := .reg .r13
  nS := .reg .rbx
  data := 184
  vt := sumsVt
  tramp := sumsTramp
  slots := [(312, 8, .lock)]
  hslots := []
  callRegs := []
  outRegs := [(.rbp, .word 16)]
  headRegs := [(.rbp, .word 16)]
  itO := 48

/-- The head's registers at the inline path and the pool. -/
@[expose] def kitRs2 : List (Reg64 × Sym) := [(.rbx, .reg .rbx), (.r13, .reg .r13), (.rbp, .reg .rbp)]

/-- The wake loop's registers. -/
@[expose] def kitR2 : WakeRegs := ⟨.r13, .rbx, .rbp, .r12, [.r15]⟩

/-- The pool path's cuts. -/
abbrev cuts2 : List Nat := sCuts [1313, 1068, 1322, 1075, 1086, 1091, 1153]

sym_walk k2Head := run code jt (sCuts [1143, 1031]) 1018 kitK2.headS
sym_walk k2Open := run code jt (sCuts [1059]) 1031 (lockS 2016)
sym_walk k2Lock := run code jt cuts2 1031 (lockS 2016)
sym_walk k2Setup := run code jt cuts2 1313 (wake0S .r15)
sym_walk k2Call := run code jt cuts2 1068 (callS 2016)
sym_walk k2J0 := run code jt cuts2 1072 (joinS .r15)
sym_walk k2Close := run code jt cuts2 1075 (joinS .r15)
sym_walk k2Un := run code jt cuts2 1091 (unS 2016 48 312 .r15)
sym_walk k2WHead := run code jt (sCuts [1322, 1068, 1329]) 1322 kitR2.wakeS
sym_walk k2WPark := run code jt (sCuts [1322, 1068, 1329]) 1329 kitR2.parkSG
sym_walk k2WBack := run code jt (sCuts [1322, 1068, 1329]) 1341 (init [])
sym_walk k2Inl := run code jt (sCuts [1151, 1153]) 1143 (inlS 2016)
sym_walk k2Clr := run code jt (sCuts [1151, 1153]) 1151 (clrS kitK2.kit [.r13])

variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def kitH2 : HeadCode code kitK2 kitRs2 where
  jt := jt
  cuts := sCuts [1143, 1031]
  sIT := 2283
  sTopo := 2291
  pool := 1031
  cN := .cmp .ult .W64 (.reg .rbx) (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := k2Head.S0
  s1 := k2Head.S1
  s2 := k2Head.S2
  s3 := k2Head.S3
  s4 := k2Head.S3
  wH := k2Head
  cN_eval := fun _ env n hn h ↦ by
    show CmpOp.apply .ult .W64 ((Sym.reg .rbx).eval env) (BitVec.ofNat 64 2) = _
    rw [show (Sym.reg .rbx).eval env = _ from h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]
  cT_eval := kitH1.cT_eval
  ok := by heavy_decide

/-- The wake loop, through `syscall`'s GOT slot. -/
@[expose] def kitW2 : WakeCodeG code kitR2 where
  jt := jt
  cuts := sCuts [1322, 1068, 1329]
  head := 1322
  park := 1329
  back := 1341
  done := 1068
  h0 := k2WHead.S0
  h1 := k2WHead.S1
  h2 := k2WHead.S2
  wH_eq := k2WHead
  h0_S := by heavy_decide
  h1_S := by heavy_decide
  h2_S := by heavy_decide
  p0 := k2WPark.S0
  p1 := k2WPark.S1
  wP_eq := k2WPark
  p0_S := by heavy_decide
  p1_S := by heavy_decide
  o0 := k2WBack.S0
  wO_eq := k2WBack
  o0_S := by heavy_decide
  saved := by decide

/-- **The site's walks on the pool's path.** -/
@[expose] def kitD2 : DispCode code kitK2 where
  rs := kitRs2
  H := kitH2
  jt := jt
  cuts := cuts2
  pR := .r15
  lim := .rbx
  kr := []
  wake0 := 1313
  lvL := lvOf (run code jt cuts2 1031 (lockS 2016))
  wL := k2Lock.trans (by rw [k2Lock]; rfl)
  okL := by rw [k2Lock]; heavy_decide
  R := kitR2
  Wk := .got kitW2
  lvS := lvOf (run code jt cuts2 1313 (wake0S .r15))
  wS := k2Setup.trans (by rw [k2Setup]; rfl)
  okS := by rw [k2Setup]; heavy_decide
  okKr := by decide
  lvC := lvOf (run code jt cuts2 1068 (callS 2016))
  wC := k2Call.trans (by rw [k2Call]; rfl)
  okC := by rw [k2Call]; heavy_decide
  cl := 1075
  un := 1091
  lockO := 312
  lvJ := lvOf (run code jt cuts2 1072 (joinS .r15))
  wJ := k2J0.trans (by rw [k2J0]; rfl)
  okJ := by rw [k2J0]; heavy_decide
  lvCl := lvOf (run code jt cuts2 1075 (joinS .r15))
  wCl := k2Close.trans (by rw [k2Close]; rfl)
  okCl := by rw [k2Close]; heavy_decide
  lvU := lvOf (run code jt cuts2 1091 (unS 2016 48 312 .r15))
  wU := k2Un.trans (by rw [k2Un]; rfl)
  okU := by rw [k2Un]; heavy_decide
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

/-- **The site's inline path and clear.** -/
@[expose] def kitI2 : InlCode code kitK2 kitRs2 where
  jt := jt
  cuts := sCuts [1151, 1153]
  tr := [(.r13, .it), (.rbp, .kept .rbp)]
  itR := [.r13]
  lvI := lvOf (run code jt (sCuts [1151, 1153]) 1143 (inlS 2016))
  wI := k2Inl.trans (by rw [k2Inl]; rfl)
  okI := by rw [k2Inl]; heavy_decide
  lvT := lvOf (run code jt (sCuts [1151, 1153]) 1151 (clrS kitK2.kit [.r13]))
  wT := k2Clr.trans (by rw [k2Clr]; rfl)
  okT := by rw [k2Clr]; heavy_decide
  lvE := lvOf (run code jt (sCuts [1151, 1153]) 1151 (clrS kitK2.kit [.r13]))
  wE := k2Clr.trans (by rw [k2Clr]; rfl)
  okE := by rw [k2Clr]; heavy_decide
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-- **The lock's walk to the opening** (directive `1059`): the job's words written, `Pool::entry` unwritten. -/
theorem open2 : run code jt (sCuts [1059]) kitH2.pool (lockS 2016) = some (lvOf (run code jt (sCuts [1059]) 1031 (lockS 2016))) :=
  k2Open.trans (by rw [k2Open]; rfl)

omit [Kraken.Labels] in
theorem open2_ok : ProverX64V3Clmul.DispKit.leavesOk (fun lf ↦ ProverX64V3Clmul.DispKit.lockCore kitK2.kit kitRs2 .r15 1059 lf &&
    ProverX64V3Clmul.DispKit.openRest lf) ProverX64V3Clmul.DispKit.lockBad (lvOf (run code jt (sCuts [1059]) 1031 (lockS 2016))) = true := by
  rw [k2Open]; heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
