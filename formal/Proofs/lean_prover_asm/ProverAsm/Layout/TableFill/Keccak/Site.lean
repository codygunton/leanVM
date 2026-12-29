module

public import ProverAsm.Layout.FnSite.Fn
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Layout.TableFill.Keccak.Cuts
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4
import ProverAsm.Heavy

/-!
# `KeccakTable::fill`'s dispatch: its code (x86-64)

`site`: the dispatch that `FillCtx::runs` inlines, from the test of `POOL` (119) to `IN_TASK`'s clear (234), with its
checks (`site_ok`). R14
holds the pool, R15 the task count, RBP `IN_TASK`'s address, which the site keeps; the frame's word at `8` holds the
dispatch lock's address, and R12 the
closing bit of `Pool::entry` from the opening to the wait.
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout

/-- **`KeccakTable::fill`'s dispatch site.** -/
@[expose] public def site : FnSite.SiteC where
  code := ProverX64V3Clmul.Witness.TableFill4.code
  jt := jt
  fsz := 72464
  nR := .r15
  envR := some .r12
  start := 119
  openI := 146
  ret := 159
  out := 18
  fin := 234
  pR := .r14
  slots := []
  kn := [(.r12, 2 ^ 63)]
  regs := [(.rbp, .kept)]
  lk := none
  lslot := some 8
  frW := [(4, 4), (8, 8)]
  vt := keccakFillVtableLabel
  env := 2264
  cert := ⟨158, 255, [.rbx], [], [], [(".LTableFill4_34", 244), (".LTableFill4_35", 254), (".LTableFill4_36", 250),
      (".LTableFill4_37", 156), (".LTableFill4_68", 333)]⟩
  pubX := [304, 307, 314, 321]
  relX := [222, 340, 347, 353, 364, 374, 383, 389]

/-- **`KeccakTable::fill`'s code around its site.** -/
@[expose] public def fn : FnSite.FnC where
  toSiteC := site
  head := 105
  inl := 227
  hR := .r13
  tramp := fillTrampoline .keccak

public theorem site_ok : site.Ok := by constructor <;> decide +kernel

public theorem fn_ok : fn.Ok := by
  refine ⟨site_ok, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

#guard_axioms fn_ok

end ProverAsm.Layout.TableFill.Keccak
