module

public import ProverX64V3Clmul.Ntt.Gathered.GatherSite
public import ProverX64V3Clmul.Ntt.Gathered.ScrCuts
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Gathered.GatherSite
public meta import ProverX64V3Clmul.Ntt.Gathered.ScrCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0

/-!
# `GatheredPass::run`'s closure: the walks of the five plain drains and the two gathers

`plReplicas` (`.L…_52`), `plStage` (`.L…_107`), `plScratch` (`.L…_114`), of an unstaged group; `plStagedScratch`
(`.L…_182`), `plStagedStage` (`.L…_189`), of a staged one; `gaReplicas` (`.L…_28`), `gaStage` (`.L…_62`), the gathers.
Each copy's two walks, checked by the kernel (`PieceSite.Code`, `GatherSite.Code`).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Ntt.RunClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The cuts of the plain drains and the gathers: the rows' heads and the exits. -/
def plCuts : List Nat := [189, 245, 257, 431, 497, 511, 522, 841, 905, 976, 1427, 1488]

/-- The replicas' drain, from the scratch. -/
def plReplicas : PieceSite where
  head := 431; ret := 443; exit := 189
  rem := .rdi; dstH := .rbx; srcH := .r13
  iRem := .r14; pc := .r12; dst := .rbx; src := .r13; by_ := .r15; st := .rbp
  sRem := 16; sDst := 32; sSrc := 40; oW := 88; oRW := 120; oRB := 112; oST := 128
  rl := []; keep := []
/-- The first in-place block's drain, from the stage. -/
def plStage : PieceSite where
  head := 841; ret := 854; exit := 522
  rem := .rdi; dstH := .rax; srcH := .r13
  iRem := .r12; pc := .r14; dst := .rbx; src := .r13; by_ := .r15; st := .rbp
  sRem := 16; sDst := 32; sSrc := 40; oW := 88; oRW := 120; oRB := 112; oST := 128
  rl := [(.r12, 160)]; keep := []
/-- Another in-place block's drain, from the scratch. -/
def plScratch : PieceSite where
  head := 905; ret := 918; exit := 522
  rem := .rdi; dstH := .rcx; srcH := .r13
  iRem := .r12; pc := .r14; dst := .rbx; src := .r13; by_ := .r15; st := .rbp
  sRem := 16; sDst := 32; sSrc := 40; oW := 88; oRW := 120; oRB := 112; oST := 128
  rl := [(.r12, 160)]; keep := []
/-- A staged block's drain, from the scratch. -/
def plStagedScratch : PieceSite where
  head := 1427; ret := 1439; exit := 976
  rem := .r8; dstH := .rbx; srcH := .r13
  iRem := .r15; pc := .r12; dst := .rbx; src := .r13; by_ := .r14; st := .rbp
  sRem := 16; sDst := 32; sSrc := 40; oW := 88; oRW := 120; oRB := 112; oST := 128
  rl := [(.r15, 24)]; keep := []
/-- The first staged block's drain, from the stage. -/
def plStagedStage : PieceSite where
  head := 1488; ret := 1501; exit := 976
  rem := .r9; dstH := .r13; srcH := .rbx
  iRem := .r15; pc := .r12; dst := .r13; src := .rbx; by_ := .r14; st := .rbp
  sRem := 32; sDst := 40; sSrc := 88; oW := 128; oRW := 120; oRB := 112; oST := 16
  rl := [(.r15, 24)]; keep := []

/-- The replicas' gather, to the scratch. -/
def gaReplicas : GatherSite := ⟨245, 253, 257, .r12, .r14, .r13, .r15, .rbp, none, .inl .rbx, false, []⟩
/-- The in-place gather, to the stage. -/
def gaStage : GatherSite := ⟨497, 506, 511, .rbp, .r14, .r13, .r15, .rbx, some 16, .inr 32, true, []⟩

sym_walk wH431 := run code jt plCuts plReplicas.head frS
sym_walk wR431 := run code jt plCuts plReplicas.ret frS
sym_walk wH841 := run code jt plCuts plStage.head frS
sym_walk wR841 := run code jt plCuts plStage.ret frS
sym_walk wH905 := run code jt plCuts plScratch.head frS
sym_walk wR905 := run code jt plCuts plScratch.ret frS
sym_walk wH1427 := run code jt plCuts plStagedScratch.head frS
sym_walk wR1427 := run code jt plCuts plStagedScratch.ret frS
sym_walk wH1488 := run code jt plCuts plStagedStage.head frS
sym_walk wR1488 := run code jt plCuts plStagedStage.ret frS
sym_walk wH245 := run code jt plCuts gaReplicas.head frS
sym_walk wR245 := run code jt plCuts gaReplicas.ret frS
sym_walk wH497 := run code jt plCuts gaStage.head frS
sym_walk wR497 := run code jt plCuts gaStage.ret frS

/-- The replicas' drain's walks. -/
def cPlReplicas : plReplicas.Code code :=
  ⟨jt, plCuts, _, wH431, by decide +kernel, _, wR431, by decide +kernel, by decide +kernel⟩
/-- The first in-place block's drain's walks. -/
def cPlStage : plStage.Code code :=
  ⟨jt, plCuts, _, wH841, by decide +kernel, _, wR841, by decide +kernel, by decide +kernel⟩
/-- Another in-place block's drain's walks. -/
def cPlScratch : plScratch.Code code :=
  ⟨jt, plCuts, _, wH905, by decide +kernel, _, wR905, by decide +kernel, by decide +kernel⟩
/-- A staged block's drain's walks. -/
def cPlStagedScratch : plStagedScratch.Code code :=
  ⟨jt, plCuts, _, wH1427, by decide +kernel, _, wR1427, by decide +kernel, by decide +kernel⟩
/-- The first staged block's drain's walks. -/
def cPlStagedStage : plStagedStage.Code code :=
  ⟨jt, plCuts, _, wH1488, by decide +kernel, _, wR1488, by decide +kernel, by decide +kernel⟩
/-- The replicas' gather's walks. -/
def cGaReplicas : gaReplicas.Code code :=
  ⟨jt, plCuts, _, wH245, by decide +kernel, _, wR245, by decide +kernel, by decide +kernel⟩
/-- The in-place gather's walks. -/
def cGaStage : gaStage.Code code :=
  ⟨jt, plCuts, _, wH497, by decide +kernel, _, wR497, by decide +kernel, by decide +kernel⟩

end

end ProverX64V3Clmul.Ntt.Gathered
