module

public import ProverAsm.Layout.FnSite.Fn
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Layout.TableFill.Arith.Cuts
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
import ProverAsm.Heavy

/-!
# `ArithTable::fill`'s dispatch: its code (x86-64)

`site`: the dispatch that `FillCtx::runs` inlines, from the test of `POOL` (389) to `IN_TASK`'s clear (504), with its
checks (`site_ok`). R14
holds the pool, R15 the task count, RBP `IN_TASK`'s address, which the site keeps; the frame's word at `16` holds the
dispatch lock's address, and R12 the
closing bit of `Pool::entry` from the opening to the wait.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout

/-- **`ArithTable::fill`'s dispatch site.** -/
@[expose] public def site : FnSite.SiteC where
  code := ProverX64V3Clmul.Witness.TableFill5.code
  jt := jt
  fsz := 8176
  nR := .r15
  envR := some .r12
  start := 389
  openI := 416
  ret := 429
  out := 18
  fin := 504
  pR := .r14
  slots := []
  kn := [(.r12, 2 ^ 63)]
  regs := [(.rbp, .kept)]
  lk := none
  lslot := some 16
  frW := [(8, 4), (16, 8)]
  vt := arithFillVtableLabel
  env := 4280
  cert := ⟨428, 525, [.rbx], [], [], [(".LTableFill5_86", 514), (".LTableFill5_87", 524), (".LTableFill5_88", 520),
      (".LTableFill5_89", 426), (".LTableFill5_120", 603)]⟩
  pubX := [574, 577, 584, 591]
  relX := [492, 610, 617, 623, 634, 644, 653, 659]

/-- **`ArithTable::fill`'s code around its site.** -/
@[expose] public def fn : FnSite.FnC where
  toSiteC := site
  head := 375
  inl := 497
  hR := .r14
  tramp := fillTrampoline (.arith false)

public theorem site_ok : site.Ok := by constructor <;> decide +kernel

public theorem fn_ok : fn.Ok := by
  refine ⟨site_ok, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

#guard_axioms fn_ok

end ProverAsm.Layout.TableFill.Arith
