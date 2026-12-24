module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.MidCuts
public meta import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks: the first claim's value (x86-64)

The walks from `c1658` to `c1727`: `eq_table(&segment)` (`w1658`), the bound check
(`w1664`), the product `eq_table(&segment)[segments - 1] · output.value` added to `cv` and
`eq`'s buffer's drop (`w1669`); with the checks of their leaves.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w1658 := run code jt stopSites c1658.i c1658.S
sym_walk w1664 := run code jt ([1669] ++ stopSites) c1664.i c1664.S
sym_walk w1669 := run code jt ([1724] ++ stopSites) c1669.i c1669.S
sym_walk w1724 := run code jt [1727] c1724.i c1724.S

end

public section

/-- The value a walk's state wrote at offset `o` of region `r`, if a write starts there. -/
@[expose] def wOf (S : SState) (r o : Nat) : Sym :=
  match findWrite r o S.mem with
  | some (v, 0) => v
  | _ => .lit 0

/-- `eq_table(&segment)`'s results: its `Vec` at code offset `576`. -/
@[expose] def eqSegRes : List (Nat × Nat × Nat) := [(0, 592, 90), (0, 600, 91), (0, 608, 92)]

/-- The entry, the table: `3 (segments - 1)`, the entry's address, the table's. -/
@[expose] def σ1669 (S : SState) : List (Nat × Sym) :=
  [(95, regOf S .rax), (94, mkAdd64 (.var 91) (mkBin .mul .W64 (regOf S .rax) (.lit 8))),
    (93, .label redLabel)]

/-- The first claim's value. -/
@[expose] def σ1727 (S : SState) : List (Nat × Sym) :=
  [(96, wOf S 0 1552), (97, wOf S 0 1560), (98, wOf S 0 1568)]

theorem w1658_ok : w1658.S0.reg .rsp = some (.ptr 0 8) ∧ w1658.S0.reg .rdi = some (.ptr 0 592) ∧
    w1658.S0.reg .rsi = some (.var 36) ∧ w1658.S0.reg .rdx = some (.var 37) ∧
    writesWithin w1658.S0 lim0 = true := by
  decide +kernel
/-- `w1658`'s writes in the frame: the return address and code offset `0` (the segment's pointer,
directive `1661`). -/
theorem w1658_ww : writesWithin w1658.S0 [(0, 8, 24)] = true := by decide +kernel
theorem e1664 : callOk2 [] [] eqSegRes c1658 c1664 8 w1658.S0 lim0 [cstk, (0, 592, 616)] [] = true := by
  decide +kernel
theorem e1664_cov : (c1658.dirty ++ lim0 ++ [cstk, (0, 592, 616)]).all
    (covered [] (exOf [] eqSegRes) c1658 c1664) = true := by
  decide +kernel
theorem w1664_ok : w1664.S0.reg .rsp = some (.ptr 0 16) ∧ writesWithin w1664.S1 lim0 = true ∧
    regOf w1664.S1 .rax = .bin .add .W64 (.var 67) (.bin .mul .W64 (.var 67) (.lit 2)) := by
  decide +kernel
/-- `w1664`'s leaf at `c1669` writes nothing. -/
theorem w1664_ww : writesWithin w1664.S1 [] = true := by decide +kernel
theorem e1669 : edgeOkF 18 (σ1669 w1664.S1) c1664 c1669e 8 w1664.S1 lim0 = true := by decide +kernel
theorem e1669_cov : (c1664.dirty ++ lim0).all (covered (σ1669 w1664.S1) [] c1664 c1669e) = true := by
  decide +kernel
theorem e1724 : edgeOkF 18 (σ1727 w1669.S0) c1669 c1724 8 w1669.S0 lim0 = true := by decide +kernel
theorem e1724_cov : (c1669.dirty ++ lim0).all (covered (σ1727 w1669.S0) [] c1669 c1724) = true := by
  decide +kernel
/-- `w1669`'s writes in the frame: the first claim's value only (code `1536`). -/
theorem w1669_ww : writesWithin w1669.S0 [(0, 1552, 1576)] = true := by decide +kernel
theorem e1727a : edgeOkF 18 [] c1724 c1727 8 w1724.S0 lim0 = true := by decide +kernel
theorem e1727a_cov : (c1724.dirty ++ lim0).all (covered [] [] c1724 c1727) = true := by
  decide +kernel
theorem e1727b : callOk2 [] [] [] c1724 c1727 8 w1724.S1 lim0 [cstk] [] = true := by
  decide +kernel
theorem e1727b_cov : (c1724.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c1724 c1727) = true := by
  decide +kernel
theorem w1724_ok : w1724.S0.reg .rsp = some (.ptr 0 16) ∧ w1724.S1.reg .rsp = some (.ptr 0 8) ∧
    w1724.S1.reg .rdi = some (.var 91) ∧ writesWithin w1724.S0 [] = true ∧
    writesWithin w1724.S1 [(0, 8, 16)] = true := by
  decide +kernel


end

end ProverX64V3Clmul.KeccakGkr.Prove
