module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's put: the loop's walks

- `wSt` (`startR`, 7929): `n = 0` to 8125 (dead: `n ≥ 2`), else the words' capacity and pointer
  to `512`, `160`, the residual's copy, to the head with `j = 0`;
- `wH` (`head`, 7965): no words left to 8125 (dead: `j < n`), else the word `j` and the cell `j`
  and `ensure`, to `ens` (`σE`);
- `wG1`, `wG2` (`tagB`, `tagB2`): `j = 13` to the bounds panic (dead), else the old count to
  `2180 + 4 j`, to 8125 (`4 (j + 1) = 4 n`) or the head.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.PutKit (usedS)

set_option Elab.async false

sym_walk wSt := run code jt [head.i, 8125] startR.i startR.S

sym_walk wH := run code jt [ens.i, 8125] head.i head.S

sym_walk wG1 := run code jt [head.i, 8125, 10687] tagB.i tagB.S

sym_walk wG2 := run code jt [head.i, 8125, 10687] tagB2.i tagB2.S

@[expose] public section

/-- The cell `j`, the `u32` at `4 j` in the cells' block. -/
def cellX : Sym := .loadx 2 0 r13S 4

/-- To `ens`: the word's lanes, the cell, `ensure`'s `used`; the cells' block and the word's
address, regions 2 and 3's bases at the head. -/
def σE : List (Nat × Sym) :=
  [(30, .load 3 0 8), (31, .load 3 8 8), (32, .lit 0), (33, cellX),
    (47, usedS (.bin .add .W64 cellX (.lit 1))), (52, .ptr 2 0), (54, .ptr 3 0)]

/-- The head's writes to `ens`: the word's address at `24(%rsp)`, its lanes at `32`, `48`, the
words left at `64`, the word at `528`. -/
def limH : List (Nat × Nat × Nat) := [(0, 32, 48), (0, 56, 64), (0, 72, 80), (0, 536, 560)]

/-- The next iteration's R13, RAX, RCX, as the tag walks form them. -/
def r13N : Sym := .bin .add .W64 (.lit 4) r13S
def raxN : Sym := .bin .add .W64 (.lit 16) (.var 54)
def rcxN : Sym := .bin .add .W64 (.lit (2 ^ 64 - 16)) (.var 56)

/-- The old count's store at `2180 + 4 j`. -/
def limG : List (Nat × Nat × Nat) := [(0, 2188, 2200)]

end

public section

/-! ## The start -/

theorem ok_S : writesWithin wSt.S1 limS = true ∧ wSt.S1.reg .rax = some (.var 57) ∧
    wSt.S1.reg .rcx = some (.bin .shl .W64 (.var 61) (.lit 4)) ∧
    wSt.S1.reg .rbp = some (.bin .shl .W64 (.var 61) (.lit 2)) ∧ wSt.S1.reg .r13 = some (.lit 0) ∧
    wSt.S1.reg .rbx = some (.ptr 1 0) ∧ wSt.S1.reg .rsp = some (.ptr 0 8) ∧
    wSt.S1.reg .r15 = some (.var 15) ∧
    (∀ i < 8, findWrite 0 (168 + i) wSt.S1.mem = some (.var 57, i)) ∧
    (∀ i < 8, findWrite 0 (520 + i) wSt.S1.mem = some (.var 58, i)) := by
  decide +kernel

/-! ## The head -/

theorem ok_HE : edgeOk2 σE head ens 2 wH.S1 (limH ++ [(1, 248, 256)]) = true ∧
    (head.dirty ++ (limH ++ [(1, 248, 256)])).all (covered σE [] head ens) = true := by
  decide +kernel

/-! ## The tag walks -/

/-- A tag walk's leaf to the head or 8125: the old count's store, the next iteration's registers. -/
@[expose] def TagLeafOk (S : SState) : Bool :=
  writesWithin S limG && S.reg .rax == some raxN && S.reg .rcx == some rcxN &&
    S.reg .r13 == some r13N && S.reg .rbp == some (.var 51) && S.reg .rbx == some (.ptr 1 0) &&
    S.reg .rsp == some (.ptr 0 8) && S.reg .r15 == some (.var 15)

theorem ok_G : TagLeafOk wG1.S1 = true ∧ TagLeafOk wG2.S0 = true := by
  decide +kernel

/-- The zero-step edges from the tag cuts to their bounded copies. -/
theorem ok_tagB : edgeOk2 [] tagCut tagB 3 tagCut.S [] = true ∧
    edgeOk2 [] tagCut2 tagB2 3 tagCut2.S [] = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
