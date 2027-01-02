module

public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts

/-!
# The dispatch D3 of the build: its code (x86-64)

`site3` (`witness::run`, 1892 to 2009), with its checks (`SiteB`). RBP holds the pool, R13 the padding's buffer, which
the site keeps. The
release reads the program's address (`224(%rsp)`) into R14 and the padding's capacity (`160(%rsp)`) into R15.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Build.X64

/-- **D3's site**: `run`. -/
@[expose] public def site3 : SiteC where
  code := ProverX64V3Clmul.Prove.CpuProveExecution.code
  jt := ProverAsm.Layout.X64.Build.jt
  N := 2888
  tk := .rbx
  kn := []
  start := 1892
  openI := 1921
  ret := 1934
  out := 17
  fin := 2009
  pR := .rbp
  slots := []
  regs := [(.r13, .kept), (.r14, .rel 224), (.r15, .rel 160)]
  lk := none
  lslot := none
  frW := [(104, 4), (96, 8)]
  vt := runVtableLabel
  env := 928
  cert := ⟨1933, 2312, [.r12], [], [], [(".LCpuProveExecution_1122", 7070), (".LCpuProveExecution_375", 2301),
      (".LCpuProveExecution_309", 1930),
    (".LCpuProveExecution_376", 2307), (".LCpuProveExecution_377", 2311)]⟩
  pubX := [7040, 7044, 7052, 7059]
  relX := [1999, 7078, 7085, 7091, 7101, 7113, 7261, 7269]

/-- D3's site, entered at `i` of its code before the publication. -/
@[expose] public def site3At (i : Nat) : SiteC := { site3 with start := i }

public theorem site3_ok : SiteB site3 := ⟨by constructor <;> decide +kernel, rfl, rfl, rfl, by decide +kernel, rfl⟩

#guard_axioms site3_ok

end ProverAsm.Layout.X64.Build.Disp
