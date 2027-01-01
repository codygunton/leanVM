module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueJob
public import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites

/-!
# `Witness::prove`'s dispatches: the kit's walks for `AtInstance::value`'s site (`1406 → 1529`) (x86-64)

`fold_reduce`'s dispatch, as `DispKitSites` has `map_collect`'s: the site's numbers (`kitK3`), the head's walk (`kitH3`), the lock's walk to
the store that opens the dispatch (`open3`, directive `1449`) and the locks' release after the wait (`release3`). The inline path (`1558`) is not the kit's: the compiler inlined the claim there.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

/-- The site's numbers. The task count is in the frame (code `128`), the lock's address too (code `16`); the head stores RBX (code `56`). The site's
inline path holds the claim itself and calls no trampoline: `tback` and `clear` are where it joins the pool's path. -/
@[expose] def kitK3 : DispSite where
  head := 1406
  inl := 1558
  back := 1462
  tback := 1526
  clear := 1526
  done := 1529
  itS := .reg .r14
  nS := .load 0 144 8
  data := 208
  vt := vVt
  tramp := vTramp
  slots := [(32, 8, .lock), (72, 8, .kept .rbx)]
  hslots := [(72, 8, .kept .rbx)]
  callRegs := []
  outRegs := []
  headRegs := []
  itO := 48

/-- The head's registers at the inline path and the pool. -/
@[expose] def kitRs3 : List (Reg64 × Sym) := [(.rbx, .reg .rbx), (.r14, .reg .r14)]

/-- The pool path's cuts. -/
abbrev cuts3 : List Nat := sCuts [1912, 1458, 1923, 1465, 1476, 1481, 1529]

sym_walk k3Head := run code jt (sCuts [1558, 1420]) 1406 kitK3.headS
sym_walk k3Open := run code jt (sCuts [1449]) 1420 (lockS 2016)
sym_walk k3Un := run code jt cuts3 1481 (unS 2016 48 32 .r15)

variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def kitH3 : HeadCode code kitK3 kitRs3 where
  jt := jt
  cuts := sCuts [1558, 1420]
  sIT := 2385
  sTopo := 2415
  pool := 1420
  cN := .cmp .ult .W64 (.load 0 144 8) (.lit 2)
  cT := .cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 2)
  s0 := k3Head.S0
  s1 := k3Head.S1
  s2 := k3Head.S2
  s3 := k3Head.S3
  s4 := k3Head.S3
  wH := k3Head
  cN_eval := fun _ env n hn h ↦ by
    show CmpOp.apply .ult .W64 ((Sym.load 0 144 8).eval env) (BitVec.ofNat 64 2) = _
    rw [show (Sym.load 0 144 8).eval env = _ from h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]
  cT_eval := fun env perf eff hp he ↦ by
    have hx : (Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env = BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
      show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
      rw [he, hp, ProverX64V3Clmul.Trace.add_ofNat_apply]
      apply BitVec.eq_of_toNat_eq
      simp
    show CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 2) = _
    rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide)]
  ok := by heavy_decide

omit [Kraken.Labels] in
/-- The locks' release, from the end of the wait (`1481`). -/
theorem release3 : run code jt cuts3 1481 (unS 2016 48 32 .r15) = some (lvOf (run code jt cuts3 1481 (unS 2016 48 32 .r15))) :=
  k3Un.trans (by rw [k3Un]; rfl)

omit [Kraken.Labels] in
theorem release3_ok : ProverX64V3Clmul.DispKit.leavesOk (ProverX64V3Clmul.DispKit.unlockGood kitK3.kit []) ProverX64V3Clmul.DispKit.unlockBad
    (lvOf (run code jt cuts3 1481 (unS 2016 48 32 .r15))) = true := by
  rw [k3Un]; heavy_decide

omit [Kraken.Labels] in
theorem kitK3_n : ProverX64V3Clmul.DispKit.nOk kitK3.kit kitRs3 = true := by decide

omit [Kraken.Labels] in
theorem kitK3_slots : ProverX64V3Clmul.DispKit.slotsOk kitK3.kit = true := by decide

omit [Kraken.Labels] in
theorem kitK3_data : ProverX64V3Clmul.DispKit.dataOk kitK3.kit = true := by decide

omit [Kraken.Labels] in
theorem kitK3_it : ProverX64V3Clmul.DispKit.itOk kitK3.kit [] = true := by decide

/-- **The lock's walk to the opening** (directive `1449`): the job's words written, `Pool::entry` unwritten. -/
theorem open3 : run code jt (sCuts [1449]) kitH3.pool (lockS 2016) = some (lvOf (run code jt (sCuts [1449]) 1420 (lockS 2016))) :=
  k3Open.trans (by rw [k3Open]; rfl)

omit [Kraken.Labels] in
theorem open3_ok : ProverX64V3Clmul.DispKit.leavesOk (fun lf ↦ ProverX64V3Clmul.DispKit.lockCore kitK3.kit kitRs3 .r15 1449 lf &&
    ProverX64V3Clmul.DispKit.openRest lf) ProverX64V3Clmul.DispKit.lockBad (lvOf (run code jt (sCuts [1449]) 1420 (lockS 2016))) = true := by
  rw [k3Open]; heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
