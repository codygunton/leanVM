module

public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts

/-!
# The dispatch D2 of the build: its code (x86-64)

`site2` (the pad tail, 1066 to 1552) with its checks (`SiteC.Ok`). The site of D1 differs in nothing but its data.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Build.X64

@[expose] public section

/-- **D2's site**: the pad tail. -/
def site2 : SiteC where
  code := ProverX64V3Clmul.Prove.CpuProveExecution.code
  jt := ProverAsm.Layout.X64.Build.jt
  N := 2888
  tk := .rbx
  kn := []
  start := 1066
  openI := 1095
  ret := 1108
  out := 18
  fin := 1552
  pR := .rbp
  slots := [72]
  regs := [(.r12, .wait 0), (.r13, .kept)]
  lk := none
  lslot := none
  frW := [(160, 4), (120, 8)]
  vt := splitStackVtableLabel
  env := 320
  cert := ⟨1107, 1238, [.r12], [], [], [(".LCpuProveExecution_244", 1498), (".LCpuProveExecution_199", 1227),
      (".LCpuProveExecution_174", 1104),
    (".LCpuProveExecution_200", 1233), (".LCpuProveExecution_201", 1237)]⟩
  pubX := [1468, 1472, 1480, 1487]
  relX := [1171, 1506, 1513, 1519, 1529, 1541, 7245, 7253]

/-- D2's site, entered at `i` of its code before the publication. -/
def site2At (i : Nat) : SiteC := { site2 with start := i }

end

public section

theorem site2_ok : SiteB site2 := ⟨by constructor <;> decide +kernel, rfl, rfl, rfl⟩

end

#guard_axioms ProverAsm.Layout.X64.Build.Disp.site2_ok

end ProverAsm.Layout.X64.Build.Disp
