module

public import ProverAsm.Bus.X64.Sort.QsUE.Cuts
public import ProverAsm.Bus.X64.Sort.QsL.Code
public import ProverAsm.Contract.Sort.Pcs
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsUE.Cuts
public meta import ProverAsm.Bus.X64.Sort.QsL.Code
public meta import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure05

/-!
# `quicksort<(usize, F192)>`'s code as a Lomuto `quicksort`

Each cut's walk (`sym_walk`) and, by the kernel on the walks' states, the kit's checks of its leaves (`QsL.Code`).
`CUE`: the ingested code, its jump table, its callees' labels and the walks with their checks.
-/

namespace ProverAsm.Bus.X64.Sort.QsUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure05
open ProverAsm.Contract.Sort

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts (QsL.entry sUE).i (QsL.entry sUE).S

sym_walk wLp := run code (jumpTable code) cuts (QsL.lp sUE).i (QsL.lp sUE).S

sym_walk wM3 := run code (jumpTable code) cuts (QsL.m3 sUE).i (QsL.m3 sUE).S

sym_walk wRq := run code (jumpTable code) cuts (QsL.rq sUE).i (QsL.rq sUE).S

sym_walk wAnF := run code (jumpTable code) cuts (QsL.anC sUE false).i (QsL.anC sUE false).S

sym_walk wAnT := run code (jumpTable code) cuts (QsL.anC sUE true).i (QsL.anC sUE true).S

sym_walk wPcF10 := run code (jumpTable code) cuts (QsL.part sUE sUE.iPl 1 0).i (QsL.part sUE sUE.iPl 1 0).S

sym_walk wPcF132 := run code (jumpTable code) cuts (QsL.part sUE sUE.iPl 1 32).i (QsL.part sUE sUE.iPl 1 32).S

sym_walk wPcF20 := run code (jumpTable code) cuts (QsL.part sUE sUE.iPl 2 0).i (QsL.part sUE sUE.iPl 2 0).S

sym_walk wPcT10 := run code (jumpTable code) cuts (QsL.part sUE sUE.iPe 1 0).i (QsL.part sUE sUE.iPe 1 0).S

sym_walk wPcT132 := run code (jumpTable code) cuts (QsL.part sUE sUE.iPe 1 32).i (QsL.part sUE sUE.iPe 1 32).S

sym_walk wPcT20 := run code (jumpTable code) cuts (QsL.part sUE sUE.iPe 2 0).i (QsL.part sUE sUE.iPe 2 0).S

sym_walk wTFFF := run code (jumpTable code) cuts (QsL.tcut sUE false false false).i (QsL.tcut sUE false false false).S

sym_walk wTFFT := run code (jumpTable code) cuts (QsL.tcut sUE false false true).i (QsL.tcut sUE false false true).S

sym_walk wTFTF := run code (jumpTable code) cuts (QsL.tcut sUE false true false).i (QsL.tcut sUE false true false).S

sym_walk wTFTT := run code (jumpTable code) cuts (QsL.tcut sUE false true true).i (QsL.tcut sUE false true true).S

sym_walk wTTFF := run code (jumpTable code) cuts (QsL.tcut sUE true false false).i (QsL.tcut sUE true false false).S

sym_walk wTTFT := run code (jumpTable code) cuts (QsL.tcut sUE true false true).i (QsL.tcut sUE true false true).S

sym_walk wTTTF := run code (jumpTable code) cuts (QsL.tcut sUE true true false).i (QsL.tcut sUE true true false).S

sym_walk wTTTT := run code (jumpTable code) cuts (QsL.tcut sUE true true true).i (QsL.tcut sUE true true true).S

sym_walk wFsT := run code (jumpTable code) cuts (QsL.fs sUE true).i (QsL.fs sUE true).S

sym_walk wFeT := run code (jumpTable code) cuts (QsL.fe sUE true).i (QsL.fe sUE true).S

sym_walk wFsF := run code (jumpTable code) cuts (QsL.fs sUE false).i (QsL.fs sUE false).S

sym_walk wFeF := run code (jumpTable code) cuts (QsL.fe sUE false).i (QsL.fe sUE false).S

/-! ## The checks -/

theorem okELp : edgeOk2 (QsL.σE sUE) (QsL.entry sUE) (QsL.lp sUE) 1 wEntry.S0 QsL.limF = true := by decide +kernel

theorem okESmall : ProverAsm.Commit.X64.Finish.tailOk 96 (QsL.entry sUE).toCut wEntry.S1 QsL.limF = true := by
  decide +kernel

theorem cLp : ∀ lv, run code (jumpTable code) cuts (QsL.lp sUE).i (QsL.lp sUE).S = some lv →
    lv.all (QsL.lpOk sUE heapsortUsizeELabel median3UsizeELabel) = true := by
  intro lv h; rw [wLp] at h; cases h; decide +kernel

theorem cM3 : ∀ lv, run code (jumpTable code) cuts (QsL.m3 sUE).i (QsL.m3 sUE).S = some lv →
    lv.all (QsL.m3Ok sUE) = true := by
  intro lv h; rw [wM3] at h; cases h; decide +kernel

theorem cRq : ∀ lv, run code (jumpTable code) cuts (QsL.rq sUE).i (QsL.rq sUE).S = some lv →
    lv.all (QsL.rqOk sUE smallSortUsizeELabel) = true := by
  intro lv h; rw [wRq] at h; cases h; decide +kernel

theorem cAnF : ∀ lv, run code (jumpTable code) cuts (QsL.anC sUE false).i (QsL.anC sUE false).S = some lv →
    lv.all (QsL.anOk sUE (QsL.anC sUE false)) = true := by
  intro lv h; rw [wAnF] at h; cases h; decide +kernel

theorem cAnT : ∀ lv, run code (jumpTable code) cuts (QsL.anC sUE true).i (QsL.anC sUE true).S = some lv →
    lv.all (QsL.anOk sUE (QsL.anC sUE true)) = true := by
  intro lv h; rw [wAnT] at h; cases h; decide +kernel

theorem cPcF10 : ∀ lv, run code (jumpTable code) cuts (QsL.part sUE sUE.iPl 1 0).i (QsL.part sUE sUE.iPl 1 0).S =
    some lv →
    lv.all (QsL.pcOk sUE false 1 0) = true := by
  intro lv h; rw [wPcF10] at h; cases h; decide +kernel

theorem cPcF132 : ∀ lv, run code (jumpTable code) cuts (QsL.part sUE sUE.iPl 1 32).i (QsL.part sUE sUE.iPl 1 32).S =
    some lv →
    lv.all (QsL.pcOk sUE false 1 32) = true := by
  intro lv h; rw [wPcF132] at h; cases h; decide +kernel

theorem cPcF20 : ∀ lv, run code (jumpTable code) cuts (QsL.part sUE sUE.iPl 2 0).i (QsL.part sUE sUE.iPl 2 0).S =
    some lv →
    lv.all (QsL.pcOk sUE false 2 0) = true := by
  intro lv h; rw [wPcF20] at h; cases h; decide +kernel

theorem cPcT10 : ∀ lv, run code (jumpTable code) cuts (QsL.part sUE sUE.iPe 1 0).i (QsL.part sUE sUE.iPe 1 0).S =
    some lv →
    lv.all (QsL.pcOk sUE true 1 0) = true := by
  intro lv h; rw [wPcT10] at h; cases h; decide +kernel

theorem cPcT132 : ∀ lv, run code (jumpTable code) cuts (QsL.part sUE sUE.iPe 1 32).i (QsL.part sUE sUE.iPe 1 32).S =
    some lv →
    lv.all (QsL.pcOk sUE true 1 32) = true := by
  intro lv h; rw [wPcT132] at h; cases h; decide +kernel

theorem cPcT20 : ∀ lv, run code (jumpTable code) cuts (QsL.part sUE sUE.iPe 2 0).i (QsL.part sUE sUE.iPe 2 0).S =
    some lv →
    lv.all (QsL.pcOk sUE true 2 0) = true := by
  intro lv h; rw [wPcT20] at h; cases h; decide +kernel

theorem cTFFF : ∀ lv, run code (jumpTable code) cuts (QsL.tcut sUE false false false).i
    (QsL.tcut sUE false false false).S = some lv →
    lv.all (QsL.tOk sUE false false false) = true := by
  intro lv h; rw [wTFFF] at h; cases h; decide +kernel

theorem cTFFT : ∀ lv, run code (jumpTable code) cuts (QsL.tcut sUE false false true).i (QsL.tcut sUE false false true).S
    = some lv →
    lv.all (QsL.tOk sUE false false true) = true := by
  intro lv h; rw [wTFFT] at h; cases h; decide +kernel

theorem cTFTF : ∀ lv, run code (jumpTable code) cuts (QsL.tcut sUE false true false).i (QsL.tcut sUE false true false).S
    = some lv →
    lv.all (QsL.tOk sUE false true false) = true := by
  intro lv h; rw [wTFTF] at h; cases h; decide +kernel

theorem cTFTT : ∀ lv, run code (jumpTable code) cuts (QsL.tcut sUE false true true).i (QsL.tcut sUE false true true).S =
    some lv →
    lv.all (QsL.tOk sUE false true true) = true := by
  intro lv h; rw [wTFTT] at h; cases h; decide +kernel

theorem cTTFF : ∀ lv, run code (jumpTable code) cuts (QsL.tcut sUE true false false).i (QsL.tcut sUE true false false).S
    = some lv →
    lv.all (QsL.tOk sUE true false false) = true := by
  intro lv h; rw [wTTFF] at h; cases h; decide +kernel

theorem cTTFT : ∀ lv, run code (jumpTable code) cuts (QsL.tcut sUE true false true).i (QsL.tcut sUE true false true).S =
    some lv →
    lv.all (QsL.tOk sUE true false true) = true := by
  intro lv h; rw [wTTFT] at h; cases h; decide +kernel

theorem cTTTF : ∀ lv, run code (jumpTable code) cuts (QsL.tcut sUE true true false).i (QsL.tcut sUE true true false).S =
    some lv →
    lv.all (QsL.tOk sUE true true false) = true := by
  intro lv h; rw [wTTTF] at h; cases h; decide +kernel

theorem cTTTT : ∀ lv, run code (jumpTable code) cuts (QsL.tcut sUE true true true).i (QsL.tcut sUE true true true).S =
    some lv →
    lv.all (QsL.tOk sUE true true true) = true := by
  intro lv h; rw [wTTTT] at h; cases h; decide +kernel

theorem cFsT : ∀ lv, run code (jumpTable code) cuts (QsL.fs sUE true).i (QsL.fs sUE true).S = some lv →
    lv.all (QsL.fsOk sUE quicksortUsizeELabel true) = true := by
  intro lv h; rw [wFsT] at h; cases h; decide +kernel

theorem cFeT : ∀ lv, run code (jumpTable code) cuts (QsL.fe sUE true).i (QsL.fe sUE true).S = some lv →
    lv.all (QsL.feOk sUE smallSortUsizeELabel true) = true := by
  intro lv h; rw [wFeT] at h; cases h; decide +kernel

theorem cFsF : ∀ lv, run code (jumpTable code) cuts (QsL.fs sUE false).i (QsL.fs sUE false).S = some lv →
    lv.all (QsL.fsOk sUE quicksortUsizeELabel false) = true := by
  intro lv h; rw [wFsF] at h; cases h; decide +kernel

theorem cFeF : ∀ lv, run code (jumpTable code) cuts (QsL.fe sUE false).i (QsL.fe sUE false).S = some lv →
    lv.all (QsL.feOk sUE smallSortUsizeELabel false) = true := by
  intro lv h; rw [wFeF] at h; cases h; decide +kernel

/-- **The code**, by its walks. -/
def CUE : QsL.Code sUE where
  code := code
  jt := jumpTable code
  smallL := smallSortUsizeELabel
  heapL := heapsortUsizeELabel
  m3L := median3UsizeELabel
  selfL := quicksortUsizeELabel
  wE := ⟨wEntry.S0, wEntry.S1, wEntry, okELp, okESmall, rfl, rfl⟩
  wLp := ⟨_, wLp, cLp _ wLp⟩
  wM3 := ⟨_, wM3, cM3 _ wM3⟩
  wAn
    | false => ⟨_, wAnF, cAnF _ wAnF⟩
    | true => ⟨_, wAnT, cAnT _ wAnT⟩
  wPc eq r o h := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases eq
    exacts [⟨_, wPcF10, cPcF10 _ wPcF10⟩, ⟨_, wPcT10, cPcT10 _ wPcT10⟩,
      ⟨_, wPcF132, cPcF132 _ wPcF132⟩, ⟨_, wPcT132, cPcT132 _ wPcT132⟩,
      ⟨_, wPcF20, cPcF20 _ wPcF20⟩, ⟨_, wPcT20, cPcT20 _ wPcT20⟩]
  wT
    | false, false, false => ⟨_, wTFFF, cTFFF _ wTFFF⟩
    | false, false, true => ⟨_, wTFFT, cTFFT _ wTFFT⟩
    | false, true, false => ⟨_, wTFTF, cTFTF _ wTFTF⟩
    | false, true, true => ⟨_, wTFTT, cTFTT _ wTFTT⟩
    | true, false, false => ⟨_, wTTFF, cTTFF _ wTTFF⟩
    | true, false, true => ⟨_, wTTFT, cTTFT _ wTTFT⟩
    | true, true, false => ⟨_, wTTTF, cTTTF _ wTTTF⟩
    | true, true, true => ⟨_, wTTTT, cTTTT _ wTTTT⟩
  wFs
    | true => ⟨_, wFsT, cFsT _ wFsT⟩
    | false => ⟨_, wFsF, cFsF _ wFsF⟩
  wFe
    | true => ⟨_, wFeT, cFeT _ wFeT⟩
    | false => ⟨_, wFeF, cFeF _ wFeF⟩
  wRq := ⟨_, wRq, cRq _ wRq⟩

end

end ProverAsm.Bus.X64.Sort.QsUE
