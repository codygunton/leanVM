module

public import ProverX64V3Clmul.Ntt.Gathered.StreamSite
public import ProverX64V3Clmul.Ntt.Gathered.ScrCuts
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Gathered.StreamSite
public meta import ProverX64V3Clmul.Ntt.Gathered.ScrCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0

/-!
# `GatheredPass::run`'s closure: the walks of the five streamed drains

`strReplicas` (`.L…_45`), `strStage` (`.L…_95`), `strScratch` (`.L…_100`), of an unstaged group;
`strStagedScratch` (`.L…_169`), `strStagedStage` (`.L…_175`), of a staged one. Each copy's three walks, checked by
the kernel (`StreamSite.Code`).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Ntt.RunClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The cuts of the streamed drains: their heads, lines, tails and exits. -/
def strCuts : List Nat :=
  [189, 364, 374, 388, 522, 730, 740, 754, 776, 786, 800, 976, 1319, 1328, 1342, 1365, 1373, 1387]

/-- The replicas' drain, from the scratch. -/
def strReplicas : StreamSite := ⟨364, 374, 388, 189, .r8, .rdi, some .r14, .r12, true, 24, [.rbp, .r13]⟩
/-- The first in-place block's drain, from the stage. -/
def strStage : StreamSite := ⟨730, 740, 754, 522, .r8, .rdi, some .rbx, .r13, true, 24, [.rbp, .r12]⟩
/-- Another in-place block's drain, from the scratch. -/
def strScratch : StreamSite := ⟨776, 786, 800, 522, .r8, .rdi, some .rbx, .r13, true, 24, [.rbp, .r12]⟩
/-- A staged block's drain, from the scratch. -/
def strStagedScratch : StreamSite := ⟨1319, 1328, 1342, 976, .rdi, .r8, some .r11, .r12, false, 24, [.rbp, .r13]⟩
/-- The first staged block's drain, from the stage. -/
def strStagedStage : StreamSite := ⟨1365, 1373, 1387, 976, .rdi, .r8, none, .r12, false, 16, [.rbp, .r12, .r13]⟩

sym_walk wO364 := run code jt strCuts strReplicas.head strReplicas.headS
sym_walk wI364 := run code jt strCuts strReplicas.inner StreamSite.innerS
sym_walk wT364 := run code jt strCuts strReplicas.tail (init [])
sym_walk wO730 := run code jt strCuts strStage.head strStage.headS
sym_walk wI730 := run code jt strCuts strStage.inner StreamSite.innerS
sym_walk wT730 := run code jt strCuts strStage.tail (init [])
sym_walk wO776 := run code jt strCuts strScratch.head strScratch.headS
sym_walk wI776 := run code jt strCuts strScratch.inner StreamSite.innerS
sym_walk wT776 := run code jt strCuts strScratch.tail (init [])
sym_walk wO1319 := run code jt strCuts strStagedScratch.head strStagedScratch.headS
sym_walk wI1319 := run code jt strCuts strStagedScratch.inner StreamSite.innerS
sym_walk wT1319 := run code jt strCuts strStagedScratch.tail (init [])
sym_walk wO1365 := run code jt strCuts strStagedStage.head strStagedStage.headS
sym_walk wI1365 := run code jt strCuts strStagedStage.inner StreamSite.innerS
sym_walk wT1365 := run code jt strCuts strStagedStage.tail (init [])

/-- The replicas' drain's walks. -/
def cReplicas : strReplicas.Code code :=
  ⟨jt, strCuts, _, wO364, by decide +kernel, _, wI364, by decide +kernel, _, wT364, by decide +kernel⟩
/-- The first in-place block's drain's walks. -/
def cStage : strStage.Code code :=
  ⟨jt, strCuts, _, wO730, by decide +kernel, _, wI730, by decide +kernel, _, wT730, by decide +kernel⟩
/-- Another in-place block's drain's walks. -/
def cScratch : strScratch.Code code :=
  ⟨jt, strCuts, _, wO776, by decide +kernel, _, wI776, by decide +kernel, _, wT776, by decide +kernel⟩
/-- A staged block's drain's walks. -/
def cStagedScratch : strStagedScratch.Code code :=
  ⟨jt, strCuts, _, wO1319, by decide +kernel, _, wI1319, by decide +kernel, _, wT1319, by decide +kernel⟩
/-- The first staged block's drain's walks. -/
def cStagedStage : strStagedStage.Code code :=
  ⟨jt, strCuts, _, wO1365, by decide +kernel, _, wI1365, by decide +kernel, _, wT1365, by decide +kernel⟩

end

end ProverX64V3Clmul.Ntt.Gathered
