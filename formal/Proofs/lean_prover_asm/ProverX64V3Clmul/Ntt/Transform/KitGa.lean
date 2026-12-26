module

public import ProverX64V3Clmul.Ntt.Transform.KitTp
public meta import ProverX64V3Clmul.Ntt.Transform.KitTp

/-!
# `transform`'s gathered pass's dispatch: the kit's walks (`gaK`)

The kit's hypotheses on a gathered pass's dispatch's code (`DispCode`, `InlCode`) hold of
`AdditiveNttF64Transform.code`: the head (602, the task count at 612), `POOL`'s test and the lock
(619 to the opening store at 648), the release (678 through 445 and the clear 452 to the end 457), the inline path
(722) and the clear (452, and 729's jump to it). What runs from the opening store to the release is the window's
(`Window`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

set_option Elab.async false

public section

/-- The head's registers at the inline path and the pool: the task count, the batch's test's two
sides, R12. -/
@[expose] def gaRs : List (Reg64 × Sym) :=
  [(.r13, gaK.nS), (.r14, .reg .r14), (.r15, .reg .r15), (.r12, .reg .r12)]

/-- The pool path's walks' cuts: the opening store, the release's `is_zero_slow_path` call, the end, the slow paths. -/
abbrev gaLC : List Nat := kCuts [648, 716, 457, 758, 761, 764, 768, 776, 783,
  790, 800, 810]

sym_walk gaHead := run code jt (kCuts [722, 619, 758]) 602 gaK.headS
sym_walk gaLock := run code jt gaLC 619 (lockS 640)
sym_walk gaUn := run code jt gaLC 678 (unS 640 16 0 .r14 [] false)
sym_walk gaInl := run code jt (kCuts [452, 457]) 722 (inlS 640)
sym_walk gaClr := run code jt (kCuts [452, 457]) 452 (clrS gaK [])
sym_walk gaTb := run code jt (kCuts [457]) 729 (clrS gaK [])

section
variable [Kraken.Labels]

/-- The head's test of the task count it computes against `2`. -/
theorem gaCN_eval (env : Env) (n : Nat) (hn : n < 2 ^ 64) (h : gaK.nS.eval env = BitVec.ofNat 64 n) :
    (SBool.cmp .ult .W64 gaK.nS (.lit 2)).eval env = decide (n < 2) := by
  show CmpOp.apply .ult .W64 (gaK.nS.eval env) (BitVec.ofNat 64 2) = _
  rw [h, ProverX64V3Clmul.Trace.ult_apply hn (by decide)]

end

variable [Kraken.Labels]

/-- The head's walk. -/
@[expose] def gaH : HeadCode code gaK gaRs where
  jt := jt
  cuts := kCuts [722, 619, 758]
  sIT := 1497
  sTopo := 758
  pool := 619
  cN := .cmp .ult .W64 gaK.nS (.lit 2)
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := gaHead.S0
  s1 := gaHead.S1
  s2 := gaHead.S2
  s3 := gaHead.S3
  s4 := gaHead.S3
  wH := gaHead
  cN_eval := fun _ ↦ gaCN_eval
  cT_eval := cT_eval
  ok := by decide +kernel

/-- **The site's walks on the pool's path**, the release
taking the lock from the `Pool` (683, no lock slot). -/
@[expose] def gaD : DispCode code gaK where
  rs := gaRs
  H := gaH
  O :=
  { jt := jt
    cuts := gaLC
    pR := .r14
    kr := [.r12]
    op := 648
    lvO := lvOf (run code jt gaLC 619 (lockS 640))
    wO := gaLock.trans (by rw [gaLock]; rfl)
    okO := by rw [gaLock]; decide +kernel
    un := 678
    lockO := 0
    lk := false
    lvU := lvOf (run code jt gaLC 678 (unS 640 16 0 .r14 [] false))
    wU := gaUn.trans (by rw [gaUn]; rfl)
    okU := by rw [gaUn]; decide +kernel
    okCR := by decide
    okData := by decide
    okN := by decide
    okSl := by decide
    okHs := by decide
    okIt := by decide
    okLo := by decide
    okCs := by decide }

/-- **The site's inline path and clear**: R12, R14 and R15 kept; the call's return (729) jumps to
the clear. -/
@[expose] def gaI : InlCode code gaK gaRs where
  jt := jt
  cuts := kCuts [452, 457]
  cutsT := kCuts [457]
  tr := [(.r12, .kept .r12), (.r14, .kept .r14), (.r15, .kept .r15)]
  itR := []
  lvI := lvOf (run code jt (kCuts [452, 457]) 722 (inlS 640))
  wI := gaInl.trans (by rw [gaInl]; rfl)
  okI := by rw [gaInl]; decide +kernel
  lvT := lvOf (run code jt (kCuts [457]) 729 (clrS gaK []))
  wT := gaTb.trans (by rw [gaTb]; rfl)
  okT := by rw [gaTb]; decide +kernel
  lvE := lvOf (run code jt (kCuts [452, 457]) 452 (clrS gaK []))
  wE := gaClr.trans (by rw [gaClr]; rfl)
  okE := by rw [gaClr]; decide +kernel
  okItR := by decide
  okRs := by decide
  okSv := by decide

end

end ProverX64V3Clmul.Ntt.Transform
