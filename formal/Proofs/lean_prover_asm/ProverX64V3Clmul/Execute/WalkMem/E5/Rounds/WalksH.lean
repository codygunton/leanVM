module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Rounds.Cut
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Rounds.Cut
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The inlined `keccak_f`: the loop's entry and each turn's first round, through the executor

The walks of `walk::<Mem>`'s inlined `keccak_f` (`Rounds.cuts`) from `pre` (`wE`: the lanes
loaded, the parities, the counter) and from the loop's head in each turn `k < 12` (`wH0` to
`wH11`), each to one leaf: the loop's head, the second round's start. `chkE` and `chkH` are their
checks (`EntryChk`, `EdgeChk`), the first round of turn `k` round `2 k`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteMem (code)
open ProverX64V3Clmul.Execute.WalkMem (jt)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wE := run code jt cuts 4237 pre.S
sym_walk wH0 := run code jt cuts 4303 (head 0).S
sym_walk wH1 := run code jt cuts 4303 (head 1).S
sym_walk wH2 := run code jt cuts 4303 (head 2).S
sym_walk wH3 := run code jt cuts 4303 (head 3).S
sym_walk wH4 := run code jt cuts 4303 (head 4).S
sym_walk wH5 := run code jt cuts 4303 (head 5).S
sym_walk wH6 := run code jt cuts 4303 (head 6).S
sym_walk wH7 := run code jt cuts 4303 (head 7).S
sym_walk wH8 := run code jt cuts 4303 (head 8).S
sym_walk wH9 := run code jt cuts 4303 (head 9).S
sym_walk wH10 := run code jt cuts 4303 (head 10).S
sym_walk wH11 := run code jt cuts 4303 (head 11).S

@[expose] public section

/-- The entry's leaf. -/
def outE : SState := wE.S0

/-- The first round's leaf in turn `k`. -/
def outH : Nat → SState
  | 0 => wH0.S0
  | 1 => wH1.S0
  | 2 => wH2.S0
  | 3 => wH3.S0
  | 4 => wH4.S0
  | 5 => wH5.S0
  | 6 => wH6.S0
  | 7 => wH7.S0
  | 8 => wH8.S0
  | 9 => wH9.S0
  | 10 => wH10.S0
  | 11 => wH11.S0
  | _ => wE.S0

/-- The loop's entry: the lanes and parities where the head has them. -/
def σE : List (Nat × Sym) := sigmaOf outE headLoc headPar

/-- The first round's edge in turn `k`. -/
def σH (k : Nat) : List (Nat × Sym) := sigmaOf (outH k) midLoc midPar

end

/-- **The entry's walk**: one leaf, at the loop's head. -/
public theorem runE : run code jt cuts 4237 pre.S = some [⟨[], outE, .at 4303⟩] := wE

/-- **The first round's walk** in each turn: one leaf, at the second round's start. -/
public theorem runH : ∀ k < 12, run code jt cuts 4303 (head k).S =
    some [⟨[], outH k, .at 4492⟩] := by
  intro k hk
  match k, hk with
  | 0, _ => exact wH0
  | 1, _ => exact wH1
  | 2, _ => exact wH2
  | 3, _ => exact wH3
  | 4, _ => exact wH4
  | 5, _ => exact wH5
  | 6, _ => exact wH6
  | 7, _ => exact wH7
  | 8, _ => exact wH8
  | 9, _ => exact wH9
  | 10, _ => exact wH10
  | 11, _ => exact wH11

/-- The entry's leaf is the loop's head before the first round. -/
public theorem chkE : EntryChk σE outE := by decide +kernel

-- Each turn's check on its own, to bound each kernel check.
theorem chkH0 : EdgeChk (σH 0) (head 0) (mid 0) (outH 0) 0 := by decide +kernel
theorem chkH1 : EdgeChk (σH 1) (head 1) (mid 1) (outH 1) 16 := by decide +kernel
theorem chkH2 : EdgeChk (σH 2) (head 2) (mid 2) (outH 2) 32 := by decide +kernel
theorem chkH3 : EdgeChk (σH 3) (head 3) (mid 3) (outH 3) 48 := by decide +kernel
theorem chkH4 : EdgeChk (σH 4) (head 4) (mid 4) (outH 4) 64 := by decide +kernel
theorem chkH5 : EdgeChk (σH 5) (head 5) (mid 5) (outH 5) 80 := by decide +kernel
theorem chkH6 : EdgeChk (σH 6) (head 6) (mid 6) (outH 6) 96 := by decide +kernel
theorem chkH7 : EdgeChk (σH 7) (head 7) (mid 7) (outH 7) 112 := by decide +kernel
theorem chkH8 : EdgeChk (σH 8) (head 8) (mid 8) (outH 8) 128 := by decide +kernel
theorem chkH9 : EdgeChk (σH 9) (head 9) (mid 9) (outH 9) 144 := by decide +kernel
theorem chkH10 : EdgeChk (σH 10) (head 10) (mid 10) (outH 10) 160 := by decide +kernel
theorem chkH11 : EdgeChk (σH 11) (head 11) (mid 11) (outH 11) 176 := by decide +kernel

/-- Each first round's leaf is the second round's start a round further. -/
public theorem chkH : ∀ k < 12, EdgeChk (σH k) (head k) (mid k) (outH k) (8 * (2 * k)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact chkH0
  | 1, _ => exact chkH1
  | 2, _ => exact chkH2
  | 3, _ => exact chkH3
  | 4, _ => exact chkH4
  | 5, _ => exact chkH5
  | 6, _ => exact chkH6
  | 7, _ => exact chkH7
  | 8, _ => exact chkH8
  | 9, _ => exact chkH9
  | 10, _ => exact chkH10
  | 11, _ => exact chkH11

end ProverX64V3Clmul.Execute.WalkMem.E5.Rounds
