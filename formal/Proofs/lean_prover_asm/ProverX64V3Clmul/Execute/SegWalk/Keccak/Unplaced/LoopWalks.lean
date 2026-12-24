module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Steps
public import Spec.LeanIsa

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: the loop's walks

- `wE` (`entry`, 6768), reading the flags, the base and the lanes from the entry's machine: the
  placed test (to the placed write, `GenericShunt::next`, excluded by
  `place = none`), the layout's test twice (`1312(%rsp)` bit `8`; the two tests agree, so two of
  the four leaves are infeasible), then the thirteen cells' lanes to `544(%rsp)`, `written` to
  `64(%rsp)` and `752`, the base to `112(%rsp)` and `1396`, to the head with `j = 0`;
- `wH` (`head`, 7336): `j = 13` (infeasible, `j < 13`); the cell `base + j` past `2^28`, to
  `errCut` (7348); else the cell's word and `ensure`, to `ens` (`σE`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.PutKit (usedT)

set_option Elab.async false

sym_walk wE := run code jt [head.i, 7518] entry.i entry.S

sym_walk wH := run code jt [ens.i, 7514, errCut.i] head.i head.S

@[expose] public section

/-- **Cell `i`'s lane `hi` as the entry copies it** in the layout `odd`: the output's lane
`cellLanes`' names (at `848 + 8 l`), or `0` for a limb that holds none. -/
def laneSym (odd hi : Bool) (i : Nat) : Sym :=
  match if hi then (LeanVM.Semantics.cellLanes odd i).2 else (LeanVM.Semantics.cellLanes odd i).1 with
  | some l => .load 0 (856 + 8 * l) 8
  | none => .lit 0

/-- `written`: `2` under `two` (bit `0` of `1076(%rsp)`), else `13`. -/
def writtenS : Sym :=
  .ite (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 1084 1) (.lit 1)) (.lit 0)).not (.lit 2) (.lit 13)

/-- The entry's writes, region 0: `24(%rsp)` to `40`, `48`, `64`, `96`, `112`, the cells from
`536` to `768`, the base's `u32` at `1396`. -/
def limE : List (Nat × Nat × Nat) :=
  [(0, 32, 48), (0, 56, 64), (0, 72, 80), (0, 104, 112), (0, 120, 128), (0, 544, 776),
    (0, 1404, 1408)]

/-- The cell `base + j`. -/
def cellS : Sym := .bin .add .W64 (.var 51) (.var 50)

/-- The cell's word's lanes, indexed by `j`. -/
def lane0S : Sym := .loadx 0 552 (.bin .mul .W64 (.var 50) (.lit 16)) 8
def lane1S : Sym := .loadx 0 560 (.bin .mul .W64 (.var 50) (.lit 16)) 8

/-- To `ens`: the word's lanes, the cell, `ensure`'s `used`. -/
def σE : List (Nat × Sym) :=
  [(30, lane0S), (31, lane1S), (32, .lit 0), (33, .un .trunc .W32 cellS), (47, usedT cellS)]

/-- The head's writes to `ens`: the cell at `32(%rsp)`, plus one at `24`, the lanes at `48`,
`96`, the word at `1536`. -/
def limH : List (Nat × Nat × Nat) :=
  [(0, 32, 48), (0, 56, 64), (0, 104, 112), (0, 1544, 1568)]

end

public section

/-! ## The entry -/

/-- The feasible leaves' state: `S1` the odd layout, `S2` the even. -/
theorem ok_E_regs : ∀ S ∈ [wE.S1, wE.S2],
    S.reg .rcx = some (.un .trunc .W32 (.reg .rcx)) ∧ S.reg .rbx = some (.load 0 8 8) ∧
    S.reg .rbp = some (.lit 0) ∧ S.reg .r13 = some (.ptr 0 560) ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.var 15) ∧
    writesWithin S limE = true ∧
    (∀ b < 8, findWrite 0 (72 + b) S.mem = some (writtenS, b)) ∧
    (∀ b < 8, findWrite 0 (120 + b) S.mem = some (.un .trunc .W32 (.reg .rcx), b)) := by
  decide +kernel

/-- The cells' lanes: `S1` in the odd layout, `S2` in the even. -/
theorem ok_E_cells :
    ((List.range 13).all fun i ↦ (List.range 8).all fun b ↦
      findWrite 0 (552 + 16 * i + b) wE.S1.mem == some (laneSym true false i, b) &&
      findWrite 0 (560 + 16 * i + b) wE.S1.mem == some (laneSym true true i, b)) = true ∧
    ((List.range 13).all fun i ↦ (List.range 8).all fun b ↦
      findWrite 0 (552 + 16 * i + b) wE.S2.mem == some (laneSym false false i, b) &&
      findWrite 0 (560 + 16 * i + b) wE.S2.mem == some (laneSym false true i, b)) = true := by
  decide +kernel

/-! ## The head -/

/-- The cell past `2^28`: to `errCut`; the cell in RAX, the lanes at `48`, `96`. -/
theorem ok_HErr : wH.S1.reg .rax = some cellS ∧ wH.S1.reg .rbx = some (.ptr 1 0) ∧
    wH.S1.reg .rsp = some (.ptr 0 8) ∧ wH.S1.reg .rbp = some (.var 50) ∧
    wH.S1.reg .r15 = some (.var 15) ∧ writesWithin wH.S1 [(0, 56, 64), (0, 104, 112)] = true := by
  decide +kernel

/-- To `ens`: the edge. -/
theorem ok_HE : edgeOk2 σE head ens 2 wH.S2 (limH ++ [(1, 248, 256)]) = true ∧
    (head.dirty ++ (limH ++ [(1, 248, 256)])).all (covered σE [] head ens) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
