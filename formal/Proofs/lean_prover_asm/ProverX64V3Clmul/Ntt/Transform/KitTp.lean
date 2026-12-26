module

public import ProverX64V3Clmul.Ntt.Transform.Sites
public import ProverX64V3Clmul.Ntt.Transform.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Sites
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts

/-!
# `transform`'s transpose: the kit's walks (`tpK`)

The kit's hypotheses on the transpose's dispatch's code (`DispCode`, `InlCode`) hold of
`AdditiveNttF64Transform.code`: the head (291), `POOL`'s test and the lock (305 to the opening
store at 335), the release (366 to the end 427), the inline path (418) and the clear (425). What runs from the
opening store to the release is the window's (`Window`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

set_option Elab.async false

public section

/-- The kit's walks' cuts: the site's, the stops and the slow paths. -/
abbrev kCuts (l : List Nat) : List Nat := l ++ stopSites ++ (jt.map Prod.snd).filter (1497 ≤ ·)

/-- A walk's leaves. -/
@[expose] def lvOf : Option (List Leaf) → List Leaf
  | some l => l
  | none => []

section
variable [Kraken.Labels]

/-- The heads' test of the task count (R14) against `2`. -/
theorem cN_eval (env : Env) (n : Nat) (hn : n < 2 ^ 64)
    (h : (Sym.reg .r14).eval env = BitVec.ofNat 64 n) :
    (SBool.cmp .ult .W64 (.reg .r14) (.lit 2)).eval env = decide (n < 2) := by
  show CmpOp.apply .ult .W64 ((Sym.reg .r14).eval env) (BitVec.ofNat 64 2) = _
  rw [h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]

/-- The heads' test of `TOPOLOGY`'s thread count against `1`. -/
theorem cT_eval (env : Env) (perf eff : Nat) (hp : env.load 2 0 8 = BitVec.ofNat 64 perf)
    (he : env.load 2 8 8 = BitVec.ofNat 64 eff) :
    ((SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
      (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))).eval env =
      decide ((eff + perf) % 2 ^ 64 < 2) := by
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

end

/-- The head's registers at the inline path and the pool: the task count, `IN_TASK`'s address,
RBP, R12. -/
@[expose] def tpRs : List (Reg64 × Sym) :=
  [(.r14, .reg .r14), (.rbx, tpK.itS), (.rbp, .reg .rbp), (.r12, .reg .r12)]

sym_walk tpHead := run code jt (kCuts [418, 305]) 291 tpK.headS
sym_walk tpLock := run code jt (kCuts [335, 427]) 305 (lockS 640)
sym_walk tpUn := run code jt (kCuts [335, 427]) 366 (unS 640 16 112 .rbx)
sym_walk tpInl := run code jt (kCuts [425, 427]) 418 (inlS 640)
sym_walk tpClr := run code jt (kCuts [425, 427]) 425 (clrS tpK [.rbx])

variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def tpH : HeadCode code tpK tpRs where
  jt := jt
  cuts := kCuts [418, 305]
  sIT := 1497
  sTopo := 1609
  pool := 305
  cN := .cmp .ult .W64 (.reg .r14) (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := tpHead.S0
  s1 := tpHead.S1
  s2 := tpHead.S2
  s3 := tpHead.S3
  s4 := tpHead.S3
  wH := tpHead
  cN_eval := fun _ ↦ cN_eval
  cT_eval := cT_eval
  ok := by decide +kernel

/-- **The site's walks on the pool's path.** -/
@[expose] def tpD : DispCode code tpK where
  rs := tpRs
  H := tpH
  O :=
  { jt := jt
    cuts := kCuts [335, 427]
    pR := .rbx
    kr := [.rbp]
    op := 335
    lvO := lvOf (run code jt (kCuts [335, 427]) 305 (lockS 640))
    wO := tpLock.trans (by rw [tpLock]; rfl)
    okO := by rw [tpLock]; decide +kernel
    un := 366
    lockO := 112
    lvU := lvOf (run code jt (kCuts [335, 427]) 366 (unS 640 16 112 .rbx))
    wU := tpUn.trans (by rw [tpUn]; rfl)
    okU := by rw [tpUn]; decide +kernel
    okCR := by decide
    okData := by decide
    okN := by decide
    okSl := by decide
    okHs := by decide
    okIt := by decide
    okLo := by decide
    okCs := by decide }

/-- **The site's inline path and clear.** -/
@[expose] def tpI : InlCode code tpK tpRs where
  jt := jt
  cuts := kCuts [425, 427]
  tr := [(.rbx, .it), (.r14, .kept .r14), (.rbp, .kept .rbp), (.r12, .kept .r12)]
  itR := [.rbx]
  lvI := lvOf (run code jt (kCuts [425, 427]) 418 (inlS 640))
  wI := tpInl.trans (by rw [tpInl]; rfl)
  okI := by rw [tpInl]; decide +kernel
  lvT := lvOf (run code jt (kCuts [425, 427]) 425 (clrS tpK [.rbx]))
  wT := tpClr.trans (by rw [tpClr]; rfl)
  okT := by rw [tpClr]; decide +kernel
  lvE := lvOf (run code jt (kCuts [425, 427]) 425 (clrS tpK [.rbx]))
  wE := tpClr.trans (by rw [tpClr]; rfl)
  okE := by rw [tpClr]; decide +kernel
  okItR := by decide
  okRs := by decide
  okSv := by decide

end

end ProverX64V3Clmul.Ntt.Transform
