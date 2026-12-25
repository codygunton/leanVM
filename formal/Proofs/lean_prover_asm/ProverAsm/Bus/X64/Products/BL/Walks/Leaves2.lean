module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 2: the leaves' levels (`layers[0]`, `[2]`, `[4]`), the levels' loop's head, `next`'s `malloc` and `products_into`

Per cut `c` of `c505`, `c528`, `c548`, `c573`, `c574`, `c582`, `c641`, `c603`, `c670`, `c678`, `c737`, the walk `w<c>_2` and the check of its leaves
(`walkB`): every leaf at a cut of `tgts 2` passes `edgeOk2`, every call leaf `callOk2` and
returns to the cut's `ret`, every other leaf is at a refuted stop or a call of a stop entry,
decided on the compiled walk. The walks' states are shared (`sym_walk_shared`): the tail's
product's values repeat their subterms. `ok641_2`: the call of `next`'s
`malloc` from `c641` (`σ641`, RDI `24 capL`), for `BL`'s step; `ok678`: the dispatch's branch to `c704`.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w505_2 := run code jumpTargets stops (c505 2).i (c505 2).S
sym_walk_shared w528_2 := run code jumpTargets stops (c528 2).i (c528 2).S
sym_walk_shared w548_2 := run code jumpTargets stops (c548 2).i (c548 2).S
sym_walk_shared w573_2 := run code jumpTargets stops (c573 2).i (c573 2).S
sym_walk_shared w574_2 := run code jumpTargets stops (c574 2).i (c574 2).S
sym_walk_shared w582_2 := run code jumpTargets stops (c582 2).i (c582 2).S
sym_walk_shared w641_2 := run code jumpTargets stops (c641 2).i (c641 2).S
sym_walk_shared w603_2 := run code jumpTargets stops (c603 2).i (c603 2).S
sym_walk_shared w670_2 := run code jumpTargets stops (c670 2).i (c670 2).S
sym_walk_shared w678_2 := run code jumpTargets stops (c678 2).i (c678 2).S
sym_walk_shared w737_2 := run code jumpTargets stops (c737 2).i (c737 2).S

theorem e505_2 : walkB (c505 2) (tgts 2) (run code jumpTargets stops (c505 2).i (c505 2).S) = true := by
  decide +kernel

theorem e528_2 : walkB (c528 2) (tgts 2) (run code jumpTargets stops (c528 2).i (c528 2).S) = true := by
  decide +kernel

theorem e548_2 : walkB (c548 2) (tgts 2) (run code jumpTargets stops (c548 2).i (c548 2).S) = true := by
  decide +kernel

theorem e573_2 : walkB (c573 2) (tgts 2) (run code jumpTargets stops (c573 2).i (c573 2).S) = true := by
  decide +kernel

theorem e574_2 : walkB (c574 2) (tgts 2) (run code jumpTargets stops (c574 2).i (c574 2).S) = true := by
  decide +kernel

theorem e582_2 : walkB (c582 2) (tgts 2) (run code jumpTargets stops (c582 2).i (c582 2).S) = true := by
  decide +kernel

theorem e641_2 : walkB (c641 2) (tgts 2) (run code jumpTargets stops (c641 2).i (c641 2).S) = true := by
  decide +kernel

theorem e603_2 : walkB (c603 2) (tgts 2) (run code jumpTargets stops (c603 2).i (c603 2).S) = true := by
  decide +kernel

theorem e670_2 : walkB (c670 2) (tgts 2) (run code jumpTargets stops (c670 2).i (c670 2).S) = true := by
  decide +kernel

theorem e678_2 : walkB (c678 2) (tgts 2) (run code jumpTargets stops (c678 2).i (c678 2).S) = true := by
  decide +kernel

theorem e737_2 : walkB (c737 2) (tgts 2) (run code jumpTargets stops (c737 2).i (c737 2).S) = true := by
  decide +kernel

/-- The walk from `c505` reaches directive 536 when the `fours`' capacity (ghost 93) is `2^64 - 1`:
`stop536` refutes it. -/
theorem w505_536_2 : ∀ lv, run code jumpTargets stops (c505 2).i (c505 2).S = some lv →
    ∀ l ∈ lv, l.stop = .at 536 → l.conds.head? = some (capMax, true) := by
  intro lv hw; rw [w505_2] at hw; cases hw; decide

/-- **`c641 → c670`**, `next`'s `malloc` of `24 capL` bytes: the call leaf passes `callOk2` under
`σ641`, its block in RAX (60), its writes in the frame's slot and the local area; RSP 8 below the
local area, RDI `24 capL`. -/
theorem ok641_2 : ((run code jumpTargets stops (c641 2).i (c641 2).S).getD []).all (fun l =>
    l.stop != .call "malloc" 670 ||
      (callOk2 σ641 [(.rax, 60)] [] (c641 2) (c670 2) 25 l.S [(9, 0, 8), (8, 40, 1448)] [] [] &&
        l.S.reg .rsp == some (.ptr 8 (-8)) && l.S.reg .rdi == some (x3 (.bin .mul .W64 capL (.lit 8))))) = true := by
  decide +kernel

/-- **`c670 → c678`**: the leaf at `c678` passes `edgeOk2` with no ghost set, its write `next`'s slot,
under `next`'s block not null (`nz60`). -/
theorem ok670_2 : ((run code jumpTargets stops (c670 2).i (c670 2).S).getD []).all (fun l =>
    l.stop != .at 678 || (edgeOk2 [] (c670 2) (c678 2) 25 l.S [(8, 160, 168)] &&
      decide (l.conds.head? = some (nz60, true)))) = true := by
  decide +kernel


/-- **`c678 → c704`**, the dispatch's branch: the leaf at `c704` passes `edgeOk2`, its only ghost
`next`'s length (85, `nxV`), its writes the closure's environment, under `|cur| > 8191`. -/
theorem ok678_2 : ((run code jumpTargets stops (c678 2).i (c678 2).S).getD []).all (fun l =>
    l.stop != .at 704 || (edgeOk2 (σOf [] (c678 2) (c704 2) l.S) (c678 2) (c704 2) 25 l.S [(8, 992, 2952)] &&
      σOf [] (c678 2) (c704 2) l.S == [(85, nxV)] &&
      decide (l.conds.getLast? = some ((SBool.cmp .ult .W64 (.var 62) (.lit 8191)).or
        (SBool.cmp .eq .W64 (.var 62) (.lit 8191)), false)))) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Products.BL
