module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: the loop's walks

The walks of the loop around the observe (`Prior.Cuts`): from `.LBB520_1308` to the first
iteration (`wSt0`), an iteration's cell into R13 (`wHd`), the store of the word's two low lanes and
the loop's test (`wObsT`), the call of `place_value` (`wPv`); the facts of their leaves
(`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wSt0 := run code jt [hd.i, 7921] st0.i st0.S

sym_walk wHd := run code jt [own1.i] hd.i hd.S

sym_walk wObsT := run code jt [hd.i, pv.i] obsT.i obsT.S

sym_walk wPv := run code jt [] pv.i pv.S
-- The walk cut at its call.
sym_walk wPvC := run code jt [7928] pv.i pv.S

@[expose] public section

/-- An iteration's cell, the `u32` at `4 j` of the cells' block. -/
abbrev cellJ : Sym := .loadx 2 0 (.bin .mul .W64 (.var 61) (.lit 4)) 4

/-- `n = 0`, as `testq %rbp, %rbp` tests it. -/
abbrev zeroC : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 62) (.var 62)) (.lit 0)

/-- The loop's end, `j + 1 = n`. -/
abbrev endC : SBool := .cmp .eq .W64 (.var 62) (.bin .add .W64 (.var 61) (.lit 1))

end

public section

theorem ok_st0 : wSt0.S1.reg .rbx = some (.var 60) ∧
    wSt0.S1.reg .r14 = some (.lit 0) ∧ wSt0.S1.reg .rbp = some (.var 62) ∧
    wSt0.S1.reg .rsp = some (.ptr 0 8) ∧ wSt0.S1.reg .r15 = some (.var 15) ∧
    writesWithin wSt0.S1 [] = true := by decide +kernel

theorem ok_st0_conds : run code jt [hd.i, 7921] st0.i st0.S =
    some [⟨[(zeroC, true)], wSt0.S0, .at 7921⟩, ⟨[(zeroC, false)], wSt0.S1, .at 7839⟩] := by
  rw [wSt0]

theorem ok_hd : run code jt [own1.i] hd.i hd.S = some [⟨[], wHd.S0, .at 7843⟩] ∧
    edgeOk2 [(33, cellJ)] hd own1 2 wHd.S0 [] = true ∧
    ([] : List (Nat × Nat × Nat)).all (covered [(33, cellJ)] [] hd own1) = true := by
  refine ⟨wHd, ?_, rfl⟩
  decide +kernel

theorem ok_obsT : run code jt [hd.i, pv.i] obsT.i obsT.S =
    some [⟨[(endC, true)], wObsT.S0, .at 7917⟩, ⟨[(endC, false)], wObsT.S0, .at 7839⟩] := by
  rw [wObsT]

/-- The store: the word's two low lanes (ghosts 64, 65) at the prior slot (region 2). -/
theorem ok_store : writesWithin wObsT.S0 [(2, 0, 16)] = true ∧
    (∀ i < 8, findWrite 2 (0 + i) wObsT.S0.mem = some (.var 64, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wObsT.S0.mem = some (.var 65, i)) ∧ wObsT.S0.reg .rbp = some (.var 62) ∧
    wObsT.S0.reg .rsp = some (.ptr 0 8) ∧ wObsT.S0.reg .r15 = some (.var 15) := by decide +kernel

theorem ok_obsT_regs : wObsT.S0.reg .rbx = some (.ptr 2 16) ∧
    wObsT.S0.reg .r14 = some (.bin .add .W64 (.var 61) (.lit 1)) := by decide +kernel

theorem ok_pv : run code jt [] pv.i pv.S =
    some [⟨[], wPv.S0, .call "_RNvNtCsd8h9mZOP97a_3isa6keccak11place_value" 7929⟩] := by
  rw [wPv]

/-- **The walk cut at the call** (7928): nothing written, RSI the prior words' block. -/
theorem pv_cut : run code jt [7928] pv.i pv.S = some [⟨[], wPvC.S0, .at 7928⟩] ∧
    run code jt [] 7928 wPvC.S0 = some [⟨[], wPv.S0, .call "_RNvNtCsd8h9mZOP97a_3isa6keccak11place_value" 7929⟩] ∧
    writesWithin wPvC.S0 [] = true ∧ wPvC.S0.reg .rsi = some (.var 66) := by
  refine ⟨wPvC, ?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

theorem ok_pv_leaf : writesWithin wPv.S0 [(0, 0, 8)] = true ∧
    wPv.S0.reg .rsp = some (.ptr 0 0) ∧ wPv.S0.reg .rdi = some (.ptr 0 536) ∧
    wPv.S0.reg .rsi = some (.var 66) ∧ wPv.S0.reg .rdx = some (.var 62) ∧
    wPv.S0.reg .rcx = some (.ptr 0 856) ∧ wPv.S0.reg .r8 = some (.var 67) ∧
    wPv.S0.reg .rbx = some (.ptr 1 0) ∧ wPv.S0.reg .rbp = some (.var 62) ∧
    wPv.S0.reg .r15 = some (.var 15) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
