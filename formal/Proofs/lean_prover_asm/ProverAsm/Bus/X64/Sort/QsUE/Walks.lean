module

public import ProverAsm.Bus.X64.Sort.QsUE.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.Finish.Kit
public import ProverAsm.Bus.X64.Sort.QsL.Code
public import ProverAsm.Contract.Sort.Pcs
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsUE.Cuts
public meta import ProverAsm.Bus.X64.Sort.QsL.Code
public meta import ProverAsm.Contract.Sort.Pcs
public meta import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure05

/-!
# `quicksort<(usize, F192)>`'s walks and their checks

Each cut's walk (`sym_walk`) and, by the kernel on the walks' states, the checks of `QsL.Code` (`chk...`): each leaf's stop, its conditions, its writes and the edge into the cut it goes to.
-/

namespace ProverAsm.Bus.X64.Sort.QsUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure05
open ProverAsm.Commit.X64.Finish (tailOk)
open ProverAsm.Contract.Sort (heapsortUsizeELabel median3UsizeELabel quicksortUsizeELabel smallSortUsizeELabel)
open QsL (limF)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wLp := run code (jumpTable code) cuts lp.i lp.S

sym_walk wM3 := run code (jumpTable code) cuts m3.i m3.S

sym_walk wAn := run code (jumpTable code) cuts an.i an.S

sym_walk wAnB := run code (jumpTable code) cuts anB.i anB.S

sym_walk wPl0 := run code (jumpTable code) cuts pl0.i pl0.S

sym_walk wPl1 := run code (jumpTable code) cuts pl1.i pl1.S

sym_walk wPlA := run code (jumpTable code) cuts plA.i plA.S

sym_walk wPe0 := run code (jumpTable code) cuts pe0.i pe0.S

sym_walk wPe1 := run code (jumpTable code) cuts pe1.i pe1.S

sym_walk wPeA := run code (jumpTable code) cuts peA.i peA.S

sym_walk wMlS := run code (jumpTable code) cuts mlS.i mlS.S

sym_walk wMlA := run code (jumpTable code) cuts mlA.i mlA.S

sym_walk wMeS := run code (jumpTable code) cuts meS.i meS.S

sym_walk wMeA := run code (jumpTable code) cuts meA.i meA.S

sym_walk wTlS := run code (jumpTable code) cuts tlS.i tlS.S

sym_walk wTlA := run code (jumpTable code) cuts tlA.i tlA.S

sym_walk wTeS := run code (jumpTable code) cuts teS.i teS.S

sym_walk wTeA := run code (jumpTable code) cuts teA.i teA.S

sym_walk wFs0 := run code (jumpTable code) cuts fs0.i fs0.S

sym_walk wFsA := run code (jumpTable code) cuts fsA.i fsA.S

sym_walk wRq := run code (jumpTable code) cuts rq.i rq.S

sym_walk wFe0 := run code (jumpTable code) cuts fe0.i fe0.S

sym_walk wFeA := run code (jumpTable code) cuts feA.i feA.S

/-! ## The entry -/

theorem regsE1 : wEntry.S1.reg .rdi = some (.var 5) ∧ wEntry.S1.reg .rsi = some (.var 4) := ⟨rfl, rfl⟩
theorem okELp : edgeOk2 (QsL.σE sE) entry lp 1 wEntry.S0 limF = true := by decide +kernel
theorem okESmall : tailOk 96 entry.toCut wEntry.S1 limF = true := by decide +kernel

/-! ## The kit's checks -/

theorem chkLp : ∀ lv, run code (jumpTable code) cuts lp.i lp.S = some lv →
    lv.all (QsL.lpOk sE heapsortUsizeELabel median3UsizeELabel) = true := by
  intro lv h; rw [wLp] at h; cases h; decide +kernel

theorem chkM3 : ∀ lv, run code (jumpTable code) cuts m3.i m3.S = some lv → lv.all (QsL.m3Ok sE) = true := by
  intro lv h; rw [wM3] at h; cases h; decide +kernel

theorem chkAn : ∀ lv, run code (jumpTable code) cuts an.i an.S = some lv → lv.all (QsL.anOk sE an) = true := by
  intro lv h; rw [wAn] at h; cases h; decide +kernel

theorem chkAnB : ∀ lv, run code (jumpTable code) cuts anB.i anB.S = some lv → lv.all (QsL.anOk sE anB) = true := by
  intro lv h; rw [wAnB] at h; cases h; decide +kernel

theorem chkMlS : ∀ lv, run code (jumpTable code) cuts mlS.i mlS.S = some lv → lv.all (QsL.tOk sE false false true) =
    true := by
  intro lv h; rw [wMlS] at h; cases h; decide +kernel

theorem chkMlA : ∀ lv, run code (jumpTable code) cuts mlA.i mlA.S = some lv → lv.all (QsL.tOk sE false false false) =
    true := by
  intro lv h; rw [wMlA] at h; cases h; decide +kernel

theorem chkMeS : ∀ lv, run code (jumpTable code) cuts meS.i meS.S = some lv → lv.all (QsL.tOk sE true false true) =
    true := by
  intro lv h; rw [wMeS] at h; cases h; decide +kernel

theorem chkMeA : ∀ lv, run code (jumpTable code) cuts meA.i meA.S = some lv → lv.all (QsL.tOk sE true false false) =
    true := by
  intro lv h; rw [wMeA] at h; cases h; decide +kernel

theorem chkTlS : ∀ lv, run code (jumpTable code) cuts tlS.i tlS.S = some lv → lv.all (QsL.tOk sE false true true) =
    true := by
  intro lv h; rw [wTlS] at h; cases h; decide +kernel

theorem chkTlA : ∀ lv, run code (jumpTable code) cuts tlA.i tlA.S = some lv → lv.all (QsL.tOk sE false true false) =
    true := by
  intro lv h; rw [wTlA] at h; cases h; decide +kernel

theorem chkTeS : ∀ lv, run code (jumpTable code) cuts teS.i teS.S = some lv → lv.all (QsL.tOk sE true true true) =
    true := by
  intro lv h; rw [wTeS] at h; cases h; decide +kernel

theorem chkTeA : ∀ lv, run code (jumpTable code) cuts teA.i teA.S = some lv → lv.all (QsL.tOk sE true true false) =
    true := by
  intro lv h; rw [wTeA] at h; cases h; decide +kernel

theorem chkPl0 : ∀ lv, run code (jumpTable code) cuts pl0.i pl0.S = some lv → lv.all (QsL.pcOk sE false 1 0) =
    true := by
  intro lv h; rw [wPl0] at h; cases h; decide +kernel

theorem chkPl1 : ∀ lv, run code (jumpTable code) cuts pl1.i pl1.S = some lv → lv.all (QsL.pcOk sE false 1 32) =
    true := by
  intro lv h; rw [wPl1] at h; cases h; decide +kernel

theorem chkPlA : ∀ lv, run code (jumpTable code) cuts plA.i plA.S = some lv → lv.all (QsL.pcOk sE false 2 0) =
    true := by
  intro lv h; rw [wPlA] at h; cases h; decide +kernel

theorem chkPe0 : ∀ lv, run code (jumpTable code) cuts pe0.i pe0.S = some lv → lv.all (QsL.pcOk sE true 1 0) = true := by
  intro lv h; rw [wPe0] at h; cases h; decide +kernel

theorem chkPe1 : ∀ lv, run code (jumpTable code) cuts pe1.i pe1.S = some lv → lv.all (QsL.pcOk sE true 1 32) =
    true := by
  intro lv h; rw [wPe1] at h; cases h; decide +kernel

theorem chkPeA : ∀ lv, run code (jumpTable code) cuts peA.i peA.S = some lv → lv.all (QsL.pcOk sE true 2 0) = true := by
  intro lv h; rw [wPeA] at h; cases h; decide +kernel

theorem chkFs0 : ∀ lv, run code (jumpTable code) cuts fs0.i fs0.S = some lv → lv.all (QsL.fsOk sE quicksortUsizeELabel true) =
    true := by
  intro lv h; rw [wFs0] at h; cases h; decide +kernel

theorem chkFsA : ∀ lv, run code (jumpTable code) cuts fsA.i fsA.S = some lv → lv.all (QsL.fsOk sE quicksortUsizeELabel false)
    = true := by
  intro lv h; rw [wFsA] at h; cases h; decide +kernel

theorem chkFe0 : ∀ lv, run code (jumpTable code) cuts fe0.i fe0.S = some lv → lv.all (QsL.feOk sE smallSortUsizeELabel true) =
    true := by
  intro lv h; rw [wFe0] at h; cases h; decide +kernel

theorem chkFeA : ∀ lv, run code (jumpTable code) cuts feA.i feA.S = some lv → lv.all (QsL.feOk sE smallSortUsizeELabel false)
    = true := by
  intro lv h; rw [wFeA] at h; cases h; decide +kernel

theorem chkRq : ∀ lv, run code (jumpTable code) cuts rq.i rq.S = some lv → lv.all (QsL.rqOk sE smallSortUsizeELabel) =
    true := by
  intro lv h; rw [wRq] at h; cases h; decide +kernel

end

end ProverAsm.Bus.X64.Sort.QsUE
