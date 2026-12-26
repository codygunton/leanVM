module

public import ProverX64V3Clmul.Ntt.Transform.Sites
public import ProverX64V3Clmul.Ntt.Transform.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Sites
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public import ProverX64V3Clmul.Ntt.Transform.KitTp
public meta import ProverX64V3Clmul.Ntt.Transform.KitTp

/-!
# `transform`'s deep pass: the kit's walks (`dpK`)

The kit's hypotheses on the deep pass's dispatch's code (`DispCode`, `InlCode`) hold of
`AdditiveNttF64Transform.code`: the head (1022), `POOL`'s test and the lock (1036 to the opening
store at 1066), the release (1097 to the end 1158), the inline path (1149) and the clear (1156). What runs from the
opening store to the release is the window's (`Window`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

set_option Elab.async false

public section

/-- The head's registers at the inline path and the pool: the task count, `IN_TASK`'s address,
RBP, R13. -/
@[expose] def dpRs : List (Reg64 × Sym) :=
  [(.r14, .reg .r14), (.rbx, dpK.itS), (.rbp, .reg .rbp), (.r13, .reg .r13)]

sym_walk dpHead := run code jt (kCuts [1149, 1036]) 1022 dpK.headS
sym_walk dpLock := run code jt (kCuts [1066, 1158]) 1036 (lockS 640)
sym_walk dpUn := run code jt (kCuts [1066, 1158]) 1097 (unS 640 16 24 .rbx)
sym_walk dpInl := run code jt (kCuts [1156, 1158]) 1149 (inlS 640)
sym_walk dpClr := run code jt (kCuts [1156, 1158]) 1156 (clrS dpK [.rbx])

variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def dpH : HeadCode code dpK dpRs where
  jt := jt
  cuts := kCuts [1149, 1036]
  sIT := 1497
  sTopo := 1617
  pool := 1036
  cN := .cmp .ult .W64 (.reg .r14) (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := dpHead.S0
  s1 := dpHead.S1
  s2 := dpHead.S2
  s3 := dpHead.S3
  s4 := dpHead.S3
  wH := dpHead
  cN_eval := fun _ ↦ cN_eval
  cT_eval := cT_eval
  ok := by decide +kernel

/-- **The site's walks on the pool's path.** -/
@[expose] def dpD : DispCode code dpK where
  rs := dpRs
  H := dpH
  O :=
  { jt := jt
    cuts := kCuts [1066, 1158]
    pR := .rbx
    kr := [.rbp, .r13]
    op := 1066
    lvO := lvOf (run code jt (kCuts [1066, 1158]) 1036 (lockS 640))
    wO := dpLock.trans (by rw [dpLock]; rfl)
    okO := by rw [dpLock]; decide +kernel
    un := 1097
    lockO := 24
    lvU := lvOf (run code jt (kCuts [1066, 1158]) 1097 (unS 640 16 24 .rbx))
    wU := dpUn.trans (by rw [dpUn]; rfl)
    okU := by rw [dpUn]; decide +kernel
    okCR := by decide
    okData := by decide
    okN := by decide
    okSl := by decide
    okHs := by decide
    okIt := by decide
    okLo := by decide
    okCs := by decide }

/-- **The site's inline path and clear.** -/
@[expose] def dpI : InlCode code dpK dpRs where
  jt := jt
  cuts := kCuts [1156, 1158]
  tr := [(.rbx, .it), (.r14, .kept .r14), (.rbp, .kept .rbp), (.r13, .kept .r13)]
  itR := [.rbx]
  lvI := lvOf (run code jt (kCuts [1156, 1158]) 1149 (inlS 640))
  wI := dpInl.trans (by rw [dpInl]; rfl)
  okI := by rw [dpInl]; decide +kernel
  lvT := lvOf (run code jt (kCuts [1156, 1158]) 1156 (clrS dpK [.rbx]))
  wT := dpClr.trans (by rw [dpClr]; rfl)
  okT := by rw [dpClr]; decide +kernel
  lvE := lvOf (run code jt (kCuts [1156, 1158]) 1156 (clrS dpK [.rbx]))
  wE := dpClr.trans (by rw [dpClr]; rfl)
  okE := by rw [dpClr]; decide +kernel
  okItR := by decide
  okRs := by decide
  okSv := by decide

end

end ProverX64V3Clmul.Ntt.Transform
