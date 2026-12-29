module

public import ProverAsm.Layout.FnSite.Fn
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Layout.TableFill.Set.Cuts
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill
import ProverAsm.Heavy

/-!
# `SetTable::fill`'s dispatch: its code (x86-64)

`site`: the dispatch that `FillCtx::runs` inlines, from the test of `POOL` (280) to `IN_TASK`'s clear (398), with its
checks (`site_ok`). R14
holds the pool, R15 the task count, RBP `IN_TASK`'s address, which the site keeps; the frame's word at `8` holds the
dispatch lock's address, and R12 the
closing bit of `Pool::entry` from the opening to the wait.
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout

/-- **`SetTable::fill`'s dispatch site.** -/
@[expose] public def site : FnSite.SiteC where
  code := ProverX64V3Clmul.Witness.TableFill.code
  jt := jt
  fsz := 2352
  nR := .r15
  envR := none
  start := 280
  openI := 308
  ret := 322
  out := 18
  fin := 398
  pR := .r14
  slots := []
  kn := [(.r12, 2 ^ 63)]
  regs := [(.rbp, .kept)]
  lk := none
  lslot := some 8
  frW := [(0, 4), (8, 8)]
  vt := setFillVtableLabel
  env := 40
  cert := ⟨321, 420, [.rbx], [], [], [(".LTableFill_56", 409), (".LTableFill_57", 419), (".LTableFill_58", 415),
      (".LTableFill_59", 318), (".LTableFill_90", 505)]⟩
  pubX := [472, 476, 484, 492]
  relX := [385, 513, 520, 526, 537, 547, 556, 562]

/-- **`SetTable::fill`'s code around its site.** -/
@[expose] public def fn : FnSite.FnC where
  toSiteC := site
  head := 266
  inl := 390
  hR := .r14
  tramp := fillTrampoline .set

public theorem site_ok : site.Ok := by constructor <;> decide +kernel

public theorem fn_ok : fn.Ok := by
  refine ⟨site_ok, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

#guard_axioms fn_ok

end ProverAsm.Layout.TableFill.Set
