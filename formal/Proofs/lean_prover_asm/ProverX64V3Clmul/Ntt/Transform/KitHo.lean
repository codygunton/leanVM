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
# `transform`'s hand-over: the kit's walks (`hoK`)

The kit's hypotheses on the hand-over's dispatch's code (`DispCode`) hold of
`AdditiveNttF64Transform.code`: the head (1231), `POOL`'s test and the lock (1246 to the
opening store at 1275) and the release (1306 to the end 1417). What runs from the opening store to the release is the
window's (`Window`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

set_option Elab.async false

public section

/-- The head's registers at the inline path and the pool: the task count, RBP. -/
@[expose] def hoRs : List (Reg64 × Sym) := [(.r14, .reg .r14), (.rbp, .reg .rbp)]

sym_walk hoHead := run code jt (kCuts [1356, 1246]) 1231 hoK.headS
sym_walk hoLock := run code jt (kCuts [1275, 1417]) 1246 (lockS 640)
sym_walk hoUn := run code jt (kCuts [1275, 1417]) 1306 (unS 640 16 112 .rbx)

variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def hoH : HeadCode code hoK hoRs where
  jt := jt
  cuts := kCuts [1356, 1246]
  sIT := 1497
  sTopo := 1570
  pool := 1246
  cN := .cmp .ult .W64 (.reg .r14) (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := hoHead.S0
  s1 := hoHead.S1
  s2 := hoHead.S2
  s3 := hoHead.S3
  s4 := hoHead.S3
  wH := hoHead
  cN_eval := fun _ ↦ cN_eval
  cT_eval := cT_eval
  ok := by decide +kernel

/-- **The site's walks on the pool's path.** -/
@[expose] def hoD : DispCode code hoK where
  rs := hoRs
  H := hoH
  O :=
  { jt := jt
    cuts := kCuts [1275, 1417]
    pR := .rbx
    kr := [.rbp]
    op := 1275
    lvO := lvOf (run code jt (kCuts [1275, 1417]) 1246 (lockS 640))
    wO := hoLock.trans (by rw [hoLock]; rfl)
    okO := by rw [hoLock]; decide +kernel
    un := 1306
    lockO := 112
    lvU := lvOf (run code jt (kCuts [1275, 1417]) 1306 (unS 640 16 112 .rbx))
    wU := hoUn.trans (by rw [hoUn]; rfl)
    okU := by rw [hoUn]; decide +kernel
    okCR := by decide
    okData := by decide
    okN := by decide
    okSl := by decide
    okHs := by decide
    okIt := by decide
    okLo := by decide
    okCs := by decide }

end

end ProverX64V3Clmul.Ntt.Transform
