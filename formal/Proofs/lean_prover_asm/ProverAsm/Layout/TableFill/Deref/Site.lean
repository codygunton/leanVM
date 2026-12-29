module

public import ProverAsm.Layout.FnSite.Fn
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Layout.TableFill.Deref.Cuts
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
import ProverAsm.Heavy

/-!
# `DerefTable::fill`'s dispatch: its code (x86-64)

`site`: the dispatch that `FillCtx::runs` inlines, from the test of `POOL` (386) to `IN_TASK`'s clear (501), with its
checks (`site_ok`). R14
holds the pool, R15 the task count, RBP `IN_TASK`'s address, which the site keeps; the frame's word at `16` holds the
dispatch lock's address, and R12 the
closing bit of `Pool::entry` from the opening to the wait.
-/

namespace ProverAsm.Layout.TableFill.Deref

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout

/-- **`DerefTable::fill`'s dispatch site.** -/
@[expose] public def site : FnSite.SiteC where
  code := ProverX64V3Clmul.Witness.TableFill2.code
  jt := jt
  fsz := 8176
  nR := .r15
  envR := some .r12
  start := 386
  openI := 413
  ret := 426
  out := 18
  fin := 501
  pR := .r14
  slots := []
  kn := [(.r12, 2 ^ 63)]
  regs := [(.rbp, .kept)]
  lk := none
  lslot := some 16
  frW := [(8, 4), (16, 8)]
  vt := derefFillVtableLabel
  env := 4280
  cert := ⟨425, 522, [.rbx], [], [], [(".LTableFill2_86", 511), (".LTableFill2_87", 521), (".LTableFill2_88", 517),
      (".LTableFill2_89", 423), (".LTableFill2_120", 600)]⟩
  pubX := [571, 574, 581, 588]
  relX := [489, 607, 614, 620, 631, 641, 650, 656]

/-- **`DerefTable::fill`'s code around its site.** -/
@[expose] public def fn : FnSite.FnC where
  toSiteC := site
  head := 372
  inl := 494
  hR := .r14
  tramp := fillTrampoline .deref

public theorem site_ok : site.Ok := by constructor <;> decide +kernel

public theorem fn_ok : fn.Ok := by
  refine ⟨site_ok, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

#guard_axioms fn_ok

end ProverAsm.Layout.TableFill.Deref
