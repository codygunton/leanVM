module

public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts

/-!
# The dispatches D2, D4 and D5 of the build: their code (x86-64)

`site2` (the pad tail, 1066 to 1552), `site4` (the memory image, 2191 to 2336), `site5` (the counters, 2468 to 2581),
each with its checks (`SiteC.Ok`). The site of D1 differs in nothing but its data.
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

/-- **D4's site**: the memory image. -/
def site4 : SiteC where
  code := ProverX64V3Clmul.Prove.CpuProveExecution.code
  jt := ProverAsm.Layout.X64.Build.jt
  N := 2888
  tk := .rbx
  kn := []
  start := 2191
  openI := 2220
  ret := 2232
  out := 17
  fin := 2336
  pR := .rbp
  slots := []
  regs := [(.r12, .rel 72), (.r13, .kept), (.r14, .rel 128), (.r15, .rel 80)]
  lk := none
  lslot := some 112
  frW := [(160, 4), (112, 8)]
  vt := memoryImageVtableLabel
  env := 1344
  cert := ⟨2231, 3448, [.r12], [], [], [(".LCpuProveExecution_1158", 7305), (".LCpuProveExecution_532", 3437),
      (".LCpuProveExecution_359", 2229),
    (".LCpuProveExecution_533", 3443), (".LCpuProveExecution_534", 3447)]⟩
  pubX := [7277, 7280, 7287, 7294]
  relX := [2297, 7312, 7319, 7325, 7335, 7349, 7465, 7475]

/-- **D5's site**: the bytecode's counters. -/
def site5 : SiteC where
  code := ProverX64V3Clmul.Prove.CpuProveExecution.code
  jt := ProverAsm.Layout.X64.Build.jt
  N := 2888
  tk := .rbx
  kn := []
  start := 2468
  openI := 2496
  ret := 2508
  out := 18
  fin := 2581
  pR := .rbp
  slots := [72]
  regs := [(.rbp, .rel 224), (.r12, .wait 0)]
  lk := some .r13
  lslot := none
  frW := [(112, 4)]
  vt := bytecodeCountersVtableLabel
  env := 816
  cert := ⟨2507, 2772, [.r12], [], [], [(".LCpuProveExecution_1133", 7156), (".LCpuProveExecution_452", 2761),
      (".LCpuProveExecution_409", 2505),
    (".LCpuProveExecution_453", 2767), (".LCpuProveExecution_454", 2771)]⟩
  pubX := [7130, 7133, 7140, 7146]
  relX := [2572, 7163, 7170, 7176, 7186, 7196, 7362, 7368]

end

public section

theorem site2_ok : SiteB site2 := ⟨by constructor <;> decide +kernel, rfl, rfl, rfl, by decide +kernel, rfl⟩

theorem site4_ok : SiteB site4 := ⟨by constructor <;> decide +kernel, rfl, rfl, rfl, by decide +kernel, rfl⟩

theorem site5_ok : SiteB site5 := ⟨by constructor <;> decide +kernel, rfl, rfl, rfl, by decide +kernel, rfl⟩

end

#guard_axioms ProverAsm.Layout.X64.Build.Disp.site2_ok
#guard_axioms ProverAsm.Layout.X64.Build.Disp.site4_ok
#guard_axioms ProverAsm.Layout.X64.Build.Disp.site5_ok

end ProverAsm.Layout.X64.Build.Disp
