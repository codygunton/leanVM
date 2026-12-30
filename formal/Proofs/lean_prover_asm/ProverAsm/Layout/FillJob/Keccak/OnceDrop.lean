module

public import ProverAsm.Layout.FillJob.Block.SiteNext
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC
public import ProverAsm.Layout.FillJob.Keccak.RowWalksHead
public import ProverAsm.Layout.FillJob.Keccak.RowWalksStore
public import ProverAsm.Layout.FillJob.Keccak.RowWalksWin
public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinG

/-!
# `KECCAK`'s rows: `OnceLock::initialize` is not called

Each of a row's 43 `g_at`s tests `TABLES`' `Once` word (`Block.onceS`) and, when it is not `0`, calls
`OnceLock::initialize`. With `TABLES` built the test fails (`Block.once_cut`). `onceGuard`: a walk's leaf stops at no
return of those calls, and its calls returning there are under the test. Every walk of the rows passes it, so those 43
returns need no cut.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (onceS)

set_option Elab.async false

public section

/-- A leaf stops at no return of `OnceLock::initialize`, and calls returning to one are under `onceS`. -/
@[expose] def onceGuard (l : Leaf) : Bool :=
  match l.stop with
  | .at i => !onceRets.contains i
  | .call _ i => !onceRets.contains i || l.conds.any fun c => decide (c = (onceS, true))
  | _ => true

/-- **A guarded leaf whose conditions hold does not return from `OnceLock::initialize`** when the test fails. -/
theorem onceGuard_ne [Kraken.Labels] {E : Env} (h : onceS.eval E = false) {l : Leaf} (hg : onceGuard l = true)
    (hc : ∀ c ∈ l.conds, c.1.eval E = c.2) : ∀ i ∈ onceRets, l.stop ≠ .at i ∧ ∀ f, l.stop ≠ .call f i := by
  intro i hi
  refine ⟨fun hs ↦ ?_, fun f hs ↦ ?_⟩ <;> simp only [onceGuard, hs] at hg
  · simp [hi] at hg
  · simp only [List.contains_iff_mem.mpr hi, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hg
    obtain ⟨c, hm, rfl⟩ := hg
    have := hc _ hm
    rw [h] at this
    cases this

/-- A walk's leaves are all guarded. -/
@[expose] def Guarded (r : Option (List Leaf)) : Prop := ∃ ls, r = some ls ∧ ls.all onceGuard = true

theorem once_cW : Guarded (run code jt cuts cW.i cW.S) := ⟨_, wcW, by decide +kernel⟩
theorem once_rO : Guarded (run code jt cuts rO.i rO.S) := ⟨_, wrO, by decide +kernel⟩
theorem once_rG0 : Guarded (run code jt cuts rG0.i rG0.S) := ⟨_, wrG0, by decide +kernel⟩
theorem once_rT0 : Guarded (run code jt cuts rT0.i rT0.S) := ⟨_, wrT0, by decide +kernel⟩
theorem once_rM0 : Guarded (run code jt cuts rM0.i rM0.S) := ⟨_, wrM0, by decide +kernel⟩
theorem once_rZ0 : Guarded (run code jt cuts rZ0.i rZ0.S) := ⟨_, wrZ0, by decide +kernel⟩
theorem once_rG1 : Guarded (run code jt cuts rG1.i rG1.S) := ⟨_, wrG1, by decide +kernel⟩
theorem once_rT1 : Guarded (run code jt cuts rT1.i rT1.S) := ⟨_, wrT1, by decide +kernel⟩
theorem once_rM1 : Guarded (run code jt cuts rM1.i rM1.S) := ⟨_, wrM1, by decide +kernel⟩
theorem once_rZ1 : Guarded (run code jt cuts rZ1.i rZ1.S) := ⟨_, wrZ1, by decide +kernel⟩
theorem once_rG2 : Guarded (run code jt cuts rG2.i rG2.S) := ⟨_, wrG2, by decide +kernel⟩
theorem once_rT2 : Guarded (run code jt cuts rT2.i rT2.S) := ⟨_, wrT2, by decide +kernel⟩
theorem once_rM2 : Guarded (run code jt cuts rM2.i rM2.S) := ⟨_, wrM2, by decide +kernel⟩
theorem once_rZ2 : Guarded (run code jt cuts rZ2.i rZ2.S) := ⟨_, wrZ2, by decide +kernel⟩
theorem once_rG3 : Guarded (run code jt cuts rG3.i rG3.S) := ⟨_, wrG3, by decide +kernel⟩
theorem once_rT3 : Guarded (run code jt cuts rT3.i rT3.S) := ⟨_, wrT3, by decide +kernel⟩
theorem once_rM3 : Guarded (run code jt cuts rM3.i rM3.S) := ⟨_, wrM3, by decide +kernel⟩
theorem once_rZ3 : Guarded (run code jt cuts rZ3.i rZ3.S) := ⟨_, wrZ3, by decide +kernel⟩
theorem once_rG4 : Guarded (run code jt cuts rG4.i rG4.S) := ⟨_, wrG4, by decide +kernel⟩
theorem once_rT4 : Guarded (run code jt cuts rT4.i rT4.S) := ⟨_, wrT4, by decide +kernel⟩
theorem once_rM4 : Guarded (run code jt cuts rM4.i rM4.S) := ⟨_, wrM4, by decide +kernel⟩
theorem once_rZ4 : Guarded (run code jt cuts rZ4.i rZ4.S) := ⟨_, wrZ4, by decide +kernel⟩
theorem once_rG5 : Guarded (run code jt cuts rG5.i rG5.S) := ⟨_, wrG5, by decide +kernel⟩
theorem once_rT5 : Guarded (run code jt cuts rT5.i rT5.S) := ⟨_, wrT5, by decide +kernel⟩
theorem once_rM5 : Guarded (run code jt cuts rM5.i rM5.S) := ⟨_, wrM5, by decide +kernel⟩
theorem once_rZ5 : Guarded (run code jt cuts rZ5.i rZ5.S) := ⟨_, wrZ5, by decide +kernel⟩
theorem once_rG6 : Guarded (run code jt cuts rG6.i rG6.S) := ⟨_, wrG6, by decide +kernel⟩
theorem once_rT6 : Guarded (run code jt cuts rT6.i rT6.S) := ⟨_, wrT6, by decide +kernel⟩
theorem once_rM6 : Guarded (run code jt cuts rM6.i rM6.S) := ⟨_, wrM6, by decide +kernel⟩
theorem once_rZ6 : Guarded (run code jt cuts rZ6.i rZ6.S) := ⟨_, wrZ6, by decide +kernel⟩
theorem once_rG7 : Guarded (run code jt cuts rG7.i rG7.S) := ⟨_, wrG7, by decide +kernel⟩
theorem once_rT7 : Guarded (run code jt cuts rT7.i rT7.S) := ⟨_, wrT7, by decide +kernel⟩
theorem once_rM7 : Guarded (run code jt cuts rM7.i rM7.S) := ⟨_, wrM7, by decide +kernel⟩
theorem once_rZ7 : Guarded (run code jt cuts rZ7.i rZ7.S) := ⟨_, wrZ7, by decide +kernel⟩
theorem once_rG8 : Guarded (run code jt cuts rG8.i rG8.S) := ⟨_, wrG8, by decide +kernel⟩
theorem once_rT8 : Guarded (run code jt cuts rT8.i rT8.S) := ⟨_, wrT8, by decide +kernel⟩
theorem once_rM8 : Guarded (run code jt cuts rM8.i rM8.S) := ⟨_, wrM8, by decide +kernel⟩
theorem once_rZ8 : Guarded (run code jt cuts rZ8.i rZ8.S) := ⟨_, wrZ8, by decide +kernel⟩
theorem once_rG9 : Guarded (run code jt cuts rG9.i rG9.S) := ⟨_, wrG9, by decide +kernel⟩
theorem once_rT9 : Guarded (run code jt cuts rT9.i rT9.S) := ⟨_, wrT9, by decide +kernel⟩
theorem once_rM9 : Guarded (run code jt cuts rM9.i rM9.S) := ⟨_, wrM9, by decide +kernel⟩
theorem once_rZ9 : Guarded (run code jt cuts rZ9.i rZ9.S) := ⟨_, wrZ9, by decide +kernel⟩
theorem once_rG10 : Guarded (run code jt cuts rG10.i rG10.S) := ⟨_, wrG10, by decide +kernel⟩
theorem once_rT10 : Guarded (run code jt cuts rT10.i rT10.S) := ⟨_, wrT10, by decide +kernel⟩
theorem once_rM10 : Guarded (run code jt cuts rM10.i rM10.S) := ⟨_, wrM10, by decide +kernel⟩
theorem once_rZ10 : Guarded (run code jt cuts rZ10.i rZ10.S) := ⟨_, wrZ10, by decide +kernel⟩
theorem once_rG11 : Guarded (run code jt cuts rG11.i rG11.S) := ⟨_, wrG11, by decide +kernel⟩
theorem once_rT11 : Guarded (run code jt cuts rT11.i rT11.S) := ⟨_, wrT11, by decide +kernel⟩
theorem once_rM11 : Guarded (run code jt cuts rM11.i rM11.S) := ⟨_, wrM11, by decide +kernel⟩
theorem once_rZ11 : Guarded (run code jt cuts rZ11.i rZ11.S) := ⟨_, wrZ11, by decide +kernel⟩
theorem once_rG12 : Guarded (run code jt cuts rG12.i rG12.S) := ⟨_, wrG12, by decide +kernel⟩
theorem once_rT12 : Guarded (run code jt cuts rT12.i rT12.S) := ⟨_, wrT12, by decide +kernel⟩
theorem once_rM12 : Guarded (run code jt cuts rM12.i rM12.S) := ⟨_, wrM12, by decide +kernel⟩
theorem once_rZ12 : Guarded (run code jt cuts rZ12.i rZ12.S) := ⟨_, wrZ12, by decide +kernel⟩
theorem once_rGq0 : Guarded (run code jt cuts rGq0.i rGq0.S) := ⟨_, wrGq0, by decide +kernel⟩
theorem once_rGq1 : Guarded (run code jt cuts rGq1.i rGq1.S) := ⟨_, wrGq1, by decide +kernel⟩
theorem once_rGq2 : Guarded (run code jt cuts rGq2.i rGq2.S) := ⟨_, wrGq2, by decide +kernel⟩
theorem once_rGq3 : Guarded (run code jt cuts rGq3.i rGq3.S) := ⟨_, wrGq3, by decide +kernel⟩
theorem once_rGq4 : Guarded (run code jt cuts rGq4.i rGq4.S) := ⟨_, wrGq4, by decide +kernel⟩
theorem once_rGq5 : Guarded (run code jt cuts rGq5.i rGq5.S) := ⟨_, wrGq5, by decide +kernel⟩
theorem once_rGq6 : Guarded (run code jt cuts rGq6.i rGq6.S) := ⟨_, wrGq6, by decide +kernel⟩
theorem once_rGq7 : Guarded (run code jt cuts rGq7.i rGq7.S) := ⟨_, wrGq7, by decide +kernel⟩
theorem once_rGq8 : Guarded (run code jt cuts rGq8.i rGq8.S) := ⟨_, wrGq8, by decide +kernel⟩
theorem once_rGq9 : Guarded (run code jt cuts rGq9.i rGq9.S) := ⟨_, wrGq9, by decide +kernel⟩
theorem once_rGq10 : Guarded (run code jt cuts rGq10.i rGq10.S) := ⟨_, wrGq10, by decide +kernel⟩
theorem once_rGq11 : Guarded (run code jt cuts rGq11.i rGq11.S) := ⟨_, wrGq11, by decide +kernel⟩
theorem once_rGq12 : Guarded (run code jt cuts rGq12.i rGq12.S) := ⟨_, wrGq12, by decide +kernel⟩
theorem once_rGq13 : Guarded (run code jt cuts rGq13.i rGq13.S) := ⟨_, wrGq13, by decide +kernel⟩
theorem once_rGq14 : Guarded (run code jt cuts rGq14.i rGq14.S) := ⟨_, wrGq14, by decide +kernel⟩
theorem once_rGq15 : Guarded (run code jt cuts rGq15.i rGq15.S) := ⟨_, wrGq15, by decide +kernel⟩
theorem once_rGq16 : Guarded (run code jt cuts rGq16.i rGq16.S) := ⟨_, wrGq16, by decide +kernel⟩
theorem once_rGq17 : Guarded (run code jt cuts rGq17.i rGq17.S) := ⟨_, wrGq17, by decide +kernel⟩
theorem once_rGq18 : Guarded (run code jt cuts rGq18.i rGq18.S) := ⟨_, wrGq18, by decide +kernel⟩
theorem once_rGq19 : Guarded (run code jt cuts rGq19.i rGq19.S) := ⟨_, wrGq19, by decide +kernel⟩
theorem once_rGq20 : Guarded (run code jt cuts rGq20.i rGq20.S) := ⟨_, wrGq20, by decide +kernel⟩
theorem once_rGq21 : Guarded (run code jt cuts rGq21.i rGq21.S) := ⟨_, wrGq21, by decide +kernel⟩
theorem once_rGq22 : Guarded (run code jt cuts rGq22.i rGq22.S) := ⟨_, wrGq22, by decide +kernel⟩
theorem once_rGq23 : Guarded (run code jt cuts rGq23.i rGq23.S) := ⟨_, wrGq23, by decide +kernel⟩
theorem once_rGq24 : Guarded (run code jt cuts rGq24.i rGq24.S) := ⟨_, wrGq24, by decide +kernel⟩
theorem once_rGq25 : Guarded (run code jt cuts rGq25.i rGq25.S) := ⟨_, wrGq25, by decide +kernel⟩
theorem once_rGq26 : Guarded (run code jt cuts rGq26.i rGq26.S) := ⟨_, wrGq26, by decide +kernel⟩
theorem once_rGq27 : Guarded (run code jt cuts rGq27.i rGq27.S) := ⟨_, wrGq27, by decide +kernel⟩
theorem once_rGq28 : Guarded (run code jt cuts rGq28.i rGq28.S) := ⟨_, wrGq28, by decide +kernel⟩
theorem once_rGq29 : Guarded (run code jt cuts rGq29.i rGq29.S) := ⟨_, wrGq29, by decide +kernel⟩
theorem once_rWin : Guarded (run code jt cuts rWin.i rWin.S) := ⟨_, wrWin, by decide +kernel⟩
theorem once_rWi : Guarded (run code jt cuts rWi.i (withWin rWi.S)) := ⟨_, wrWi, by decide +kernel⟩
theorem once_rWo : Guarded (run code jt cuts rWo.i (withWin rWo.S)) := ⟨_, wrWo, by decide +kernel⟩
theorem once_rC2 : Guarded (run code jt cuts rC2.i rC2.S) := ⟨_, wrC2, by decide +kernel⟩
theorem once_rC3 : Guarded (run code jt cuts rC3.i rC3.S) := ⟨_, wrC3, by decide +kernel⟩
theorem once_rS0 : Guarded (run code jt cuts rS0.i rS0.S) := ⟨_, wrS0, by decide +kernel⟩
theorem once_rS1 : Guarded (run code jt cuts rS1.i rS1.S) := ⟨_, wrS1, by decide +kernel⟩
theorem once_rS2 : Guarded (run code jt cuts rS2.i rS2.S) := ⟨_, wrS2, by decide +kernel⟩
theorem once_rS3 : Guarded (run code jt cuts rS3.i rS3.S) := ⟨_, wrS3, by decide +kernel⟩
theorem once_rS4 : Guarded (run code jt cuts rS4.i rS4.S) := ⟨_, wrS4, by decide +kernel⟩
theorem once_rS5 : Guarded (run code jt cuts rS5.i rS5.S) := ⟨_, wrS5, by decide +kernel⟩
theorem once_rS6 : Guarded (run code jt cuts rS6.i rS6.S) := ⟨_, wrS6, by decide +kernel⟩
theorem once_rS7 : Guarded (run code jt cuts rS7.i rS7.S) := ⟨_, wrS7, by decide +kernel⟩
theorem once_rS8 : Guarded (run code jt cuts rS8.i rS8.S) := ⟨_, wrS8, by decide +kernel⟩
theorem once_rS9 : Guarded (run code jt cuts rS9.i rS9.S) := ⟨_, wrS9, by decide +kernel⟩
theorem once_rS10 : Guarded (run code jt cuts rS10.i rS10.S) := ⟨_, wrS10, by decide +kernel⟩
theorem once_rS11 : Guarded (run code jt cuts rS11.i rS11.S) := ⟨_, wrS11, by decide +kernel⟩
theorem once_rS12 : Guarded (run code jt cuts rS12.i rS12.S) := ⟨_, wrS12, by decide +kernel⟩
theorem once_rS13 : Guarded (run code jt cuts rS13.i rS13.S) := ⟨_, wrS13, by decide +kernel⟩
theorem once_rS14 : Guarded (run code jt cuts rS14.i rS14.S) := ⟨_, wrS14, by decide +kernel⟩
theorem once_rS15 : Guarded (run code jt cuts rS15.i rS15.S) := ⟨_, wrS15, by decide +kernel⟩
theorem once_rS16 : Guarded (run code jt cuts rS16.i rS16.S) := ⟨_, wrS16, by decide +kernel⟩
theorem once_rS17 : Guarded (run code jt cuts rS17.i rS17.S) := ⟨_, wrS17, by decide +kernel⟩
theorem once_rS18 : Guarded (run code jt cuts rS18.i rS18.S) := ⟨_, wrS18, by decide +kernel⟩
theorem once_rS19 : Guarded (run code jt cuts rS19.i rS19.S) := ⟨_, wrS19, by decide +kernel⟩
theorem once_rS20 : Guarded (run code jt cuts rS20.i rS20.S) := ⟨_, wrS20, by decide +kernel⟩
theorem once_rS21 : Guarded (run code jt cuts rS21.i rS21.S) := ⟨_, wrS21, by decide +kernel⟩
theorem once_rS22 : Guarded (run code jt cuts rS22.i rS22.S) := ⟨_, wrS22, by decide +kernel⟩
theorem once_rS23 : Guarded (run code jt cuts rS23.i rS23.S) := ⟨_, wrS23, by decide +kernel⟩
theorem once_rS24 : Guarded (run code jt cuts rS24.i rS24.S) := ⟨_, wrS24, by decide +kernel⟩
theorem once_rS25 : Guarded (run code jt cuts rS25.i rS25.S) := ⟨_, wrS25, by decide +kernel⟩
theorem once_rS26 : Guarded (run code jt cuts rS26.i rS26.S) := ⟨_, wrS26, by decide +kernel⟩
theorem once_rS27 : Guarded (run code jt cuts rS27.i rS27.S) := ⟨_, wrS27, by decide +kernel⟩
theorem once_rS28 : Guarded (run code jt cuts rS28.i rS28.S) := ⟨_, wrS28, by decide +kernel⟩
theorem once_rS29 : Guarded (run code jt cuts rS29.i rS29.S) := ⟨_, wrS29, by decide +kernel⟩
theorem once_rS30 : Guarded (run code jt cuts rS30.i rS30.S) := ⟨_, wrS30, by decide +kernel⟩
theorem once_rS31 : Guarded (run code jt cuts rS31.i rS31.S) := ⟨_, wrS31, by decide +kernel⟩
theorem once_rS32 : Guarded (run code jt cuts rS32.i rS32.S) := ⟨_, wrS32, by decide +kernel⟩
theorem once_rS33 : Guarded (run code jt cuts rS33.i rS33.S) := ⟨_, wrS33, by decide +kernel⟩
theorem once_rTq0 : Guarded (run code jt cuts rTq0.i (withCl rTq0.S)) := ⟨_, wrTq0, by decide +kernel⟩
theorem once_rRq0 : Guarded (run code jt cuts rRq0.i (withCl rRq0.S)) := ⟨_, wrRq0, by decide +kernel⟩
theorem once_rTq1 : Guarded (run code jt cuts rTq1.i (withCl rTq1.S)) := ⟨_, wrTq1, by decide +kernel⟩
theorem once_rRq1 : Guarded (run code jt cuts rRq1.i (withCl rRq1.S)) := ⟨_, wrRq1, by decide +kernel⟩
theorem once_rTq2 : Guarded (run code jt cuts rTq2.i (withCl rTq2.S)) := ⟨_, wrTq2, by decide +kernel⟩
theorem once_rRq2 : Guarded (run code jt cuts rRq2.i (withCl rRq2.S)) := ⟨_, wrRq2, by decide +kernel⟩
theorem once_rTq3 : Guarded (run code jt cuts rTq3.i (withCl rTq3.S)) := ⟨_, wrTq3, by decide +kernel⟩
theorem once_rRq3 : Guarded (run code jt cuts rRq3.i (withCl rRq3.S)) := ⟨_, wrRq3, by decide +kernel⟩
theorem once_rTq4 : Guarded (run code jt cuts rTq4.i (withCl rTq4.S)) := ⟨_, wrTq4, by decide +kernel⟩
theorem once_rRq4 : Guarded (run code jt cuts rRq4.i (withCl rRq4.S)) := ⟨_, wrRq4, by decide +kernel⟩
theorem once_rTq5 : Guarded (run code jt cuts rTq5.i (withCl rTq5.S)) := ⟨_, wrTq5, by decide +kernel⟩
theorem once_rRq5 : Guarded (run code jt cuts rRq5.i (withCl rRq5.S)) := ⟨_, wrRq5, by decide +kernel⟩
theorem once_rTq6 : Guarded (run code jt cuts rTq6.i (withCl rTq6.S)) := ⟨_, wrTq6, by decide +kernel⟩
theorem once_rRq6 : Guarded (run code jt cuts rRq6.i (withCl rRq6.S)) := ⟨_, wrRq6, by decide +kernel⟩
theorem once_rTq7 : Guarded (run code jt cuts rTq7.i (withCl rTq7.S)) := ⟨_, wrTq7, by decide +kernel⟩
theorem once_rRq7 : Guarded (run code jt cuts rRq7.i (withCl rRq7.S)) := ⟨_, wrRq7, by decide +kernel⟩
theorem once_rTq8 : Guarded (run code jt cuts rTq8.i (withCl rTq8.S)) := ⟨_, wrTq8, by decide +kernel⟩
theorem once_rRq8 : Guarded (run code jt cuts rRq8.i (withCl rRq8.S)) := ⟨_, wrRq8, by decide +kernel⟩
theorem once_rTq9 : Guarded (run code jt cuts rTq9.i (withCl rTq9.S)) := ⟨_, wrTq9, by decide +kernel⟩
theorem once_rRq9 : Guarded (run code jt cuts rRq9.i (withCl rRq9.S)) := ⟨_, wrRq9, by decide +kernel⟩
theorem once_rTq10 : Guarded (run code jt cuts rTq10.i (withCl rTq10.S)) := ⟨_, wrTq10, by decide +kernel⟩
theorem once_rRq10 : Guarded (run code jt cuts rRq10.i (withCl rRq10.S)) := ⟨_, wrRq10, by decide +kernel⟩
theorem once_rTq11 : Guarded (run code jt cuts rTq11.i (withCl rTq11.S)) := ⟨_, wrTq11, by decide +kernel⟩
theorem once_rRq11 : Guarded (run code jt cuts rRq11.i (withCl rRq11.S)) := ⟨_, wrRq11, by decide +kernel⟩
theorem once_rTq12 : Guarded (run code jt cuts rTq12.i (withCl rTq12.S)) := ⟨_, wrTq12, by decide +kernel⟩
theorem once_rRq12 : Guarded (run code jt cuts rRq12.i (withCl rRq12.S)) := ⟨_, wrRq12, by decide +kernel⟩
theorem once_rTq13 : Guarded (run code jt cuts rTq13.i (withCl rTq13.S)) := ⟨_, wrTq13, by decide +kernel⟩
theorem once_rRq13 : Guarded (run code jt cuts rRq13.i (withCl rRq13.S)) := ⟨_, wrRq13, by decide +kernel⟩
theorem once_rTq14 : Guarded (run code jt cuts rTq14.i (withCl rTq14.S)) := ⟨_, wrTq14, by decide +kernel⟩
theorem once_rRq14 : Guarded (run code jt cuts rRq14.i (withCl rRq14.S)) := ⟨_, wrRq14, by decide +kernel⟩
theorem once_rTq15 : Guarded (run code jt cuts rTq15.i (withCl rTq15.S)) := ⟨_, wrTq15, by decide +kernel⟩
theorem once_rRq15 : Guarded (run code jt cuts rRq15.i (withCl rRq15.S)) := ⟨_, wrRq15, by decide +kernel⟩
theorem once_rTq16 : Guarded (run code jt cuts rTq16.i (withCl rTq16.S)) := ⟨_, wrTq16, by decide +kernel⟩
theorem once_rRq16 : Guarded (run code jt cuts rRq16.i (withCl rRq16.S)) := ⟨_, wrRq16, by decide +kernel⟩
theorem once_rTq17 : Guarded (run code jt cuts rTq17.i (withCl rTq17.S)) := ⟨_, wrTq17, by decide +kernel⟩
theorem once_rRq17 : Guarded (run code jt cuts rRq17.i (withCl rRq17.S)) := ⟨_, wrRq17, by decide +kernel⟩
theorem once_rTq18 : Guarded (run code jt cuts rTq18.i (withCl rTq18.S)) := ⟨_, wrTq18, by decide +kernel⟩
theorem once_rRq18 : Guarded (run code jt cuts rRq18.i (withCl rRq18.S)) := ⟨_, wrRq18, by decide +kernel⟩
theorem once_rTq19 : Guarded (run code jt cuts rTq19.i (withCl rTq19.S)) := ⟨_, wrTq19, by decide +kernel⟩
theorem once_rRq19 : Guarded (run code jt cuts rRq19.i (withCl rRq19.S)) := ⟨_, wrRq19, by decide +kernel⟩
theorem once_rTq20 : Guarded (run code jt cuts rTq20.i (withCl rTq20.S)) := ⟨_, wrTq20, by decide +kernel⟩
theorem once_rRq20 : Guarded (run code jt cuts rRq20.i (withCl rRq20.S)) := ⟨_, wrRq20, by decide +kernel⟩
theorem once_rTq21 : Guarded (run code jt cuts rTq21.i (withCl rTq21.S)) := ⟨_, wrTq21, by decide +kernel⟩
theorem once_rRq21 : Guarded (run code jt cuts rRq21.i (withCl rRq21.S)) := ⟨_, wrRq21, by decide +kernel⟩
theorem once_rTq22 : Guarded (run code jt cuts rTq22.i (withCl rTq22.S)) := ⟨_, wrTq22, by decide +kernel⟩
theorem once_rRq22 : Guarded (run code jt cuts rRq22.i (withCl rRq22.S)) := ⟨_, wrRq22, by decide +kernel⟩
theorem once_rTq23 : Guarded (run code jt cuts rTq23.i (withCl rTq23.S)) := ⟨_, wrTq23, by decide +kernel⟩
theorem once_rRq23 : Guarded (run code jt cuts rRq23.i (withCl rRq23.S)) := ⟨_, wrRq23, by decide +kernel⟩
theorem once_rTq24 : Guarded (run code jt cuts rTq24.i (withCl rTq24.S)) := ⟨_, wrTq24, by decide +kernel⟩
theorem once_rRq24 : Guarded (run code jt cuts rRq24.i (withCl rRq24.S)) := ⟨_, wrRq24, by decide +kernel⟩
theorem once_rTq25 : Guarded (run code jt cuts rTq25.i (withCl rTq25.S)) := ⟨_, wrTq25, by decide +kernel⟩
theorem once_rRq25 : Guarded (run code jt cuts rRq25.i (withCl rRq25.S)) := ⟨_, wrRq25, by decide +kernel⟩
theorem once_rTq26 : Guarded (run code jt cuts rTq26.i (withCl rTq26.S)) := ⟨_, wrTq26, by decide +kernel⟩
theorem once_rRq26 : Guarded (run code jt cuts rRq26.i (withCl rRq26.S)) := ⟨_, wrRq26, by decide +kernel⟩
theorem once_rTq27 : Guarded (run code jt cuts rTq27.i (withCl rTq27.S)) := ⟨_, wrTq27, by decide +kernel⟩
theorem once_rRq27 : Guarded (run code jt cuts rRq27.i (withCl rRq27.S)) := ⟨_, wrRq27, by decide +kernel⟩
theorem once_rTq28 : Guarded (run code jt cuts rTq28.i (withCl rTq28.S)) := ⟨_, wrTq28, by decide +kernel⟩
theorem once_rRq28 : Guarded (run code jt cuts rRq28.i (withCl rRq28.S)) := ⟨_, wrRq28, by decide +kernel⟩
theorem once_rTq29 : Guarded (run code jt cuts rTq29.i (withCl rTq29.S)) := ⟨_, wrTq29, by decide +kernel⟩
theorem once_rRq29 : Guarded (run code jt cuts rRq29.i (withCl rRq29.S)) := ⟨_, wrRq29, by decide +kernel⟩

/-- **Every cut of a row has `KECCAK`'s shape.** -/
theorem row_cuts : [cW, rO, rG0, rT0, rM0, rZ0, rG1, rT1, rM1, rZ1, rG2, rT2, rM2, rZ2, rG3, rT3, rM3, rZ3, rG4,
rT4, rM4,
    rZ4, rG5, rT5, rM5, rZ5, rG6, rT6, rM6, rZ6, rG7, rT7, rM7, rZ7, rG8, rT8, rM8, rZ8, rG9, rT9, rM9, rZ9, rG10,
    rT10, rM10, rZ10, rG11, rT11, rM11, rZ11, rG12, rT12, rM12, rZ12, rGq0, rGq1, rGq2, rGq3, rGq4, rGq5, rGq6, rGq7,
    rGq8, rGq9, rGq10, rGq11, rGq12, rGq13, rGq14, rGq15, rGq16, rGq17, rGq18, rGq19, rGq20, rGq21, rGq22, rGq23,
    rGq24, rGq25, rGq26, rGq27, rGq28, rGq29, rWin, rWi, rWo, rC2, rC3, rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8,
    rS9, rS10, rS11, rS12, rS13, rS14, rS15, rS16, rS17, rS18, rS19, rS20, rS21, rS22, rS23, rS24, rS25, rS26, rS27,
    rS28, rS29, rS30, rS31, rS32, rS33, rTq0, rRq0, rTq1, rRq1, rTq2, rRq2, rTq3, rRq3, rTq4, rRq4, rTq5, rRq5, rTq6,
    rRq6, rTq7, rRq7, rTq8, rRq8, rTq9, rRq9, rTq10, rRq10, rTq11, rRq11, rTq12, rRq12, rTq13, rRq13, rTq14, rRq14,
    rTq15, rRq15, rTq16, rRq16, rTq17, rRq17, rTq18, rRq18, rTq19, rRq19, rTq20, rRq20, rTq21, rRq21, rTq22, rRq22,
    rTq23, rRq23, rTq24, rRq24, rTq25, rRq25, rTq26, rRq26, rTq27, rRq27, rTq28, rRq28, rTq29, rRq29].all shape.IsCut
    = true := by decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
