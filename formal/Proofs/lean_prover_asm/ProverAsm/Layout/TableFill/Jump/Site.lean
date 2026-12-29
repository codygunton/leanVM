module

public import ProverAsm.Layout.FnSite.Fn
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Layout.TableFill.Jump.Cuts
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3
import ProverAsm.Heavy

/-!
# `JumpTable::fill`'s dispatch: its code (x86-64)

`site`: the dispatch that `FillCtx::runs` inlines, from the test of `POOL` (370) to `IN_TASK`'s clear (485), with its
checks (`site_ok`). R14
holds the pool, R15 the task count, RBP `IN_TASK`'s address, which the site keeps; the frame's word at `16` holds the
dispatch lock's address, and R12 the
closing bit of `Pool::entry` from the opening to the wait.
-/

namespace ProverAsm.Layout.TableFill.Jump

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout

/-- **`JumpTable::fill`'s dispatch site.** -/
@[expose] public def site : FnSite.SiteC where
  code := ProverX64V3Clmul.Witness.TableFill3.code
  jt := jt
  fsz := 7664
  nR := .r15
  envR := some .r12
  start := 370
  openI := 397
  ret := 410
  out := 18
  fin := 485
  pR := .r14
  slots := []
  kn := [(.r12, 2 ^ 63)]
  regs := [(.rbp, .kept)]
  lk := none
  lslot := some 16
  frW := [(8, 4), (16, 8)]
  vt := jumpFillVtableLabel
  env := 4024
  cert := ⟨409, 506, [.rbx], [], [], [(".LTableFill3_82", 495), (".LTableFill3_83", 505), (".LTableFill3_84", 501),
      (".LTableFill3_85", 407), (".LTableFill3_116", 584)]⟩
  pubX := [555, 558, 565, 572]
  relX := [473, 591, 598, 604, 615, 625, 634, 640]

/-- **`JumpTable::fill`'s code around its site.** -/
@[expose] public def fn : FnSite.FnC where
  toSiteC := site
  head := 356
  inl := 478
  hR := .r14
  tramp := fillTrampoline .jump

public theorem site_ok : site.Ok := by constructor <;> decide +kernel

public theorem fn_ok : fn.Ok := by
  refine ⟨site_ok, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

#guard_axioms fn_ok

end ProverAsm.Layout.TableFill.Jump
