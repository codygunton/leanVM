module

public import ProverAsm.Layout.Jobs.MemoryImage.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverAsm.Layout.Jobs.MemoryImage.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Witness.Closure5Closure2

/-!
# The memory image's closure: the walks between its cuts

Each walk from a cut (`ProverAsm.Layout.Jobs.MemoryImage.Cuts`) to the next cuts, the calls of
`memcpy` and the stop calls (`panic_bounds_check`), checked by the kernel. The walks run on the
closure's jump table written as a literal (`jt`), so no check searches the code for a label.
-/

namespace ProverAsm.Layout.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.Closure5Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The closure's jump table (`jumpTable code`): each branch's directive and its target's. -/
def jt : List (Nat × Nat) :=
  [(10, 519), (36, 50), (49, 519), (60, 67), (64, 38), (65, 71), (70, 38), (81, 113), (112, 38),
    (126, 136), (133, 533), (140, 529), (152, 162), (159, 533), (166, 529), (178, 188), (185, 533),
    (192, 529), (204, 214), (211, 533), (218, 529), (230, 240), (237, 533), (244, 529), (256, 266),
    (263, 533), (270, 529), (282, 292), (289, 533), (296, 529), (308, 317), (314, 533), (321, 529),
    (357, 369), (409, 420), (458, 469), (507, 83), (518, 83), (532, 536)]

sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk w50 := run code jt cuts c50.i c50.S
sym_walk w61 := run code jt cuts c61.i c61.S
sym_walk wLH := run code jt cuts cLH.i cLH.S
sym_walk wL0 := run code jt cuts (cL 0).i (cL 0).S
sym_walk wL1 := run code jt cuts (cL 1).i (cL 1).S
sym_walk wL2 := run code jt cuts (cL 2).i (cL 2).S
sym_walk wL3 := run code jt cuts (cL 3).i (cL 3).S
sym_walk wL4 := run code jt cuts (cL 4).i (cL 4).S
sym_walk wL5 := run code jt cuts (cL 5).i (cL 5).S
sym_walk wL6 := run code jt cuts (cL 6).i (cL 6).S
sym_walk wL7 := run code jt cuts (cL 7).i (cL 7).S
sym_walk wM0 := run code jt cuts (cM 0).i (cM 0).S
sym_walk wM1 := run code jt cuts (cM 1).i (cM 1).S
sym_walk wM2 := run code jt cuts (cM 2).i (cM 2).S
sym_walk wM3 := run code jt cuts (cM 3).i (cM 3).S
sym_walk wM4 := run code jt cuts (cM 4).i (cM 4).S
sym_walk wM5 := run code jt cuts (cM 5).i (cM 5).S
sym_walk wM6 := run code jt cuts (cM 6).i (cM 6).S
sym_walk wM7 := run code jt cuts (cM 7).i (cM 7).S
sym_walk wR1_0 := run code jt cuts (cR1 0).i (cR1 0).S
sym_walk wR1_1 := run code jt cuts (cR1 1).i (cR1 1).S
sym_walk wR1_2 := run code jt cuts (cR1 2).i (cR1 2).S
sym_walk wR1_3 := run code jt cuts (cR1 3).i (cR1 3).S
sym_walk wN0 := run code jt cuts (cN 0).i (cN 0).S
sym_walk wN1 := run code jt cuts (cN 1).i (cN 1).S
sym_walk wN2 := run code jt cuts (cN 2).i (cN 2).S
sym_walk wN3 := run code jt cuts (cN 3).i (cN 3).S
sym_walk wT0 := run code jt cuts (cT 0).i (cT 0).S
sym_walk wT1 := run code jt cuts (cT 1).i (cT 1).S
sym_walk wT2 := run code jt cuts (cT 2).i (cT 2).S
sym_walk wT3 := run code jt cuts (cT 3).i (cT 3).S
sym_walk wR2_0 := run code jt cuts (cR2 0).i (cR2 0).S
sym_walk wR2_1 := run code jt cuts (cR2 1).i (cR2 1).S
sym_walk wR2_2 := run code jt cuts (cR2 2).i (cR2 2).S
sym_walk wR2_3 := run code jt cuts (cR2 3).i (cR2 3).S
sym_walk w38 := run code jt cuts c38.i c38.S
sym_walk w519 := run code jt cuts c519.i c519.S

/-! ## An empty claim

From the entry, with `50` the only cut: the emptiness test `start ≥ stop` (`zc`) to the epilogue
and the return, or to the first block's head. -/

sym_walk wZ := run code jt [50] entry.i entry.S

/-- The emptiness test: `¬ (start < stop)`, RSI and RDX at the entry. -/
def zc : SBool := .not (.cmp .ult .W64 (.var 4) (.var 3))

theorem wZ_leaves : run code jt [50] entry.i entry.S =
    some [⟨[(zc, true)], wZ.S0, .ret (.var 16)⟩, ⟨[(zc, false)], wZ.S1, .at 50⟩] := wZ

theorem wZ_within : writesWithin wZ.S0 [(0, 0, 480)] = true := by decide +kernel

theorem wZ_exit : exitOk 480 entry.toCut wZ.S0 (.var 16) [(0, 0, 480)] = true := by decide +kernel

end

end ProverAsm.Layout.Jobs.MemoryImage
