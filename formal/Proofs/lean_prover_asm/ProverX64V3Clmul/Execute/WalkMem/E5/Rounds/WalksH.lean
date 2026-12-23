module

public import ProverAsm.Heavy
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
public theorem chkE : EntryChk σE outE := by heavy_decide

/-- Each first round's leaf is the second round's start a round further. -/
public theorem chkH : ∀ k < 12, EdgeChk (σH k) (head k) (mid k) (outH k) (8 * (2 * k)) := by
  heavy_decide

end ProverX64V3Clmul.Execute.WalkMem.E5.Rounds
