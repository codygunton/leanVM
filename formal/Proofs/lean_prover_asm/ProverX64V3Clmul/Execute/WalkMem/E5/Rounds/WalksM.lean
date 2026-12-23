module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Rounds.Cut
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Rounds.Cut
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The inlined `keccak_f`: each turn's second round, through the executor

The walks from the second round's start in each turn `k < 12` (`wM0` to `wM11`), each to one
leaf: the loop's head in the next turn, and after the last turn the lanes back in their slots
(`post`). `chkM` and `chkX` are their checks (`EdgeChk`, `ExitChk`), the second round of turn `k`
round `2 k + 1`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteMem (code)
open ProverX64V3Clmul.Execute.WalkMem (jt)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wM0 := run code jt cuts 4492 (mid 0).S
sym_walk wM1 := run code jt cuts 4492 (mid 1).S
sym_walk wM2 := run code jt cuts 4492 (mid 2).S
sym_walk wM3 := run code jt cuts 4492 (mid 3).S
sym_walk wM4 := run code jt cuts 4492 (mid 4).S
sym_walk wM5 := run code jt cuts 4492 (mid 5).S
sym_walk wM6 := run code jt cuts 4492 (mid 6).S
sym_walk wM7 := run code jt cuts 4492 (mid 7).S
sym_walk wM8 := run code jt cuts 4492 (mid 8).S
sym_walk wM9 := run code jt cuts 4492 (mid 9).S
sym_walk wM10 := run code jt cuts 4492 (mid 10).S
sym_walk wM11 := run code jt cuts 4492 (mid 11).S

@[expose] public section

/-- The second round's leaf in turn `k`. -/
def outM : Nat → SState
  | 0 => wM0.S0
  | 1 => wM1.S0
  | 2 => wM2.S0
  | 3 => wM3.S0
  | 4 => wM4.S0
  | 5 => wM5.S0
  | 6 => wM6.S0
  | 7 => wM7.S0
  | 8 => wM8.S0
  | 9 => wM9.S0
  | 10 => wM10.S0
  | 11 => wM11.S0
  | _ => wM0.S0

/-- The second round's edge in turn `k < 11`. -/
def σM (k : Nat) : List (Nat × Sym) := sigmaOf (outM k) headLoc headPar

/-- The last walk's edge. -/
def σX : List (Nat × Sym) := sigmaOf (outM 11) slotLoc []

end

/-- **The second round's walk** in each turn: one leaf, at the next turn's head, or after the
loop. -/
public theorem runM : ∀ k < 12, run code jt cuts 4492 (mid k).S =
    some [⟨[], outM k, .at (if k < 11 then 4303 else 4718)⟩] := by
  intro k hk
  match k, hk with
  | 0, _ => exact wM0
  | 1, _ => exact wM1
  | 2, _ => exact wM2
  | 3, _ => exact wM3
  | 4, _ => exact wM4
  | 5, _ => exact wM5
  | 6, _ => exact wM6
  | 7, _ => exact wM7
  | 8, _ => exact wM8
  | 9, _ => exact wM9
  | 10, _ => exact wM10
  | 11, _ => exact wM11

-- Each turn's check on its own, to bound each kernel check.
theorem chkM0 : EdgeChk (σM 0) (mid 0) (head 1) (outM 0) 8 := by decide +kernel
theorem chkM1 : EdgeChk (σM 1) (mid 1) (head 2) (outM 1) 24 := by decide +kernel
theorem chkM2 : EdgeChk (σM 2) (mid 2) (head 3) (outM 2) 40 := by decide +kernel
theorem chkM3 : EdgeChk (σM 3) (mid 3) (head 4) (outM 3) 56 := by decide +kernel
theorem chkM4 : EdgeChk (σM 4) (mid 4) (head 5) (outM 4) 72 := by decide +kernel
theorem chkM5 : EdgeChk (σM 5) (mid 5) (head 6) (outM 5) 88 := by decide +kernel
theorem chkM6 : EdgeChk (σM 6) (mid 6) (head 7) (outM 6) 104 := by decide +kernel
theorem chkM7 : EdgeChk (σM 7) (mid 7) (head 8) (outM 7) 120 := by decide +kernel
theorem chkM8 : EdgeChk (σM 8) (mid 8) (head 9) (outM 8) 136 := by decide +kernel
theorem chkM9 : EdgeChk (σM 9) (mid 9) (head 10) (outM 9) 152 := by decide +kernel
theorem chkM10 : EdgeChk (σM 10) (mid 10) (head 11) (outM 10) 168 := by decide +kernel

/-- Each second round's leaf but the last is the next turn's head a round further. -/
public theorem chkM : ∀ k < 11, EdgeChk (σM k) (mid k) (head (k + 1)) (outM k) (8 * (2 * k + 1)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact chkM0
  | 1, _ => exact chkM1
  | 2, _ => exact chkM2
  | 3, _ => exact chkM3
  | 4, _ => exact chkM4
  | 5, _ => exact chkM5
  | 6, _ => exact chkM6
  | 7, _ => exact chkM7
  | 8, _ => exact chkM8
  | 9, _ => exact chkM9
  | 10, _ => exact chkM10

/-- The last walk's leaf is after the loop, the lanes the last round's. -/
public theorem chkX : ExitChk σX (outM 11) := by decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E5.Rounds
