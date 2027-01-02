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
# `Witness::prove`'s walks: the first claim's clone and the scratch (x86-64)

The walks of `MidCuts` from `eq`'s buffer's drop (`c1727`) to the layer loop's head (`c1992`),
with the checks of their leaves.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w1727 := run code jt ([1745] ++ stopSites) c1727.i c1727.S
sym_walk w1735 := run code jt stopSites c1735.i c1735.S
sym_walk w1742 := run code jt stopSites c1742.i c1742.S
sym_walk w1748 := run code jt stopSites c1748.i c1748.S
sym_walk w1757 := run code jt stopSites c1757.i c1757.S
sym_walk w1765 := run code jt ([1780, 1943] ++ stopSites) c1765.i c1765.S
sym_walk w1781 := run code jt ([1943] ++ stopSites) c1781.i c1781.S
sym_walk w1817 := run code jt ([1953] ++ stopSites) c1817.i c1817.S
sym_walk w1954 := run code jt stopSites c1954.i c1954.S
sym_walk w1965 := run code jt ([1992] ++ stopSites) c1965.i c1965.S

end

public section

/-- The value a walk's state wrote at offset `o` of region `r`, if a write starts there. -/
@[expose] def wOf' (S : SState) (r o : Nat) : Sym :=
  match findWrite r o S.mem with
  | some (v, 0) => v
  | _ => .lit 0

/-- The loop's head: the step `0`, the claim's point's and weights' capacities, the pads'. -/
@[expose] def σ1992 (S : SState) : List (Nat × Sym) :=
  [(76, .lit 0), (70, ptLenS), (72, .lit 1600), (79, regOf S .rcx)]

theorem w1727_ok : w1727.S1.reg .rsp = some (.ptr 0 8) ∧ writesWithin w1727.S1 lim0 = true ∧
    w1727.S1.reg .rdi = w1727.S1.reg .r15 := by
  decide +kernel
/-- The point's `malloc` size, `24 L`, and its `memcpy` count. -/
theorem w1727_rdi : w1727.S1.reg .rdi = some (times24 ptLenS) ∧
    w1727.S1.reg .r15 = some (times24 ptLenS) := by decide +kernel
/-- The clone's calls' walks write only the return address (frame bytes `8` to `16`). -/
theorem w1727_ww : writesWithin w1727.S1 [(0, 8, 16)] = true := by decide +kernel
/-- `w1735`'s leaf at a refused allocation: the alignment in RDI. -/
theorem w1735_rdi : w1735.S0.reg .rdi = some (.lit 8) := by heavy_decide
theorem w1735_ww : writesWithin w1735.S1 [(0, 8, 16)] = true := by decide +kernel
theorem w1742_ww : writesWithin w1742.S0 [(0, 8, 16)] = true := by decide +kernel
/-- `w1748`'s leaf at a refused allocation: the alignment in RDI. -/
theorem w1748_rdi : w1748.S0.reg .rdi = some (.lit 8) := by heavy_decide
theorem w1748_ww : writesWithin w1748.S1 [(0, 8, 16)] = true := by decide +kernel
theorem e1735 : callOk2 [(104, regOf w1727.S1 .r15)] [(.rax, 71)] [] c1727 c1735 8 w1727.S1 lim0
    [cstk] [] = true := by decide +kernel
theorem e1735_cov : (c1727.dirty ++ lim0 ++ [cstk]).all
    (covered [(104, regOf w1727.S1 .r15)] (exOf [(.rax, 71)] []) c1727 c1735) = true := by
  decide +kernel
theorem w1735_ok : w1735.S0.reg .rsp = some (.ptr 0 16) ∧ w1735.S1.reg .rsp = some (.ptr 0 8) ∧
    w1735.S1.reg .rdi = some (.var 71) ∧ w1735.S1.reg .rsi = some (.var 38) ∧
    w1735.S1.reg .rdx = some (.var 104) ∧ writesWithin w1735.S1 lim0 = true := by
  decide +kernel
theorem e1742 : callOk2 [] [] [] c1735 c1742 8 w1735.S1 lim0 [cstk] [] = true := by decide +kernel
theorem e1742_cov : (c1735.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c1735 c1742) = true := by
  decide +kernel
theorem w1742_ok : w1742.S0.reg .rsp = some (.ptr 0 8) ∧ w1742.S0.reg .rdi = some (.lit 38400) ∧
    writesWithin w1742.S0 lim0 = true := by
  decide +kernel
theorem e1748 : callOk2 [] [(.rax, 73)] [] c1742 c1748 8 w1742.S0 lim0 [cstk] [] = true := by decide +kernel
theorem e1748_cov : (c1742.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [(.rax, 73)] []) c1742 c1748) = true := by
  decide +kernel
theorem w1748_ok : w1748.S0.reg .rsp = some (.ptr 0 16) ∧ w1748.S1.reg .rsp = some (.ptr 0 8) ∧
    w1748.S1.reg .rdi = some (.var 73) ∧ w1748.S1.reg .rsi = some (.var 43) ∧
    w1748.S1.reg .rdx = some (.lit 38400) ∧ writesWithin w1748.S1 lim0 = true := by
  decide +kernel
theorem e1757 : callOk2 [] [] [] c1748 c1757 8 w1748.S1 lim0 [cstk] [] = true := by decide +kernel
theorem e1757_cov : (c1748.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) c1748 c1757) = true := by
  decide +kernel
theorem w1757_ok : w1757.S0.reg .rsp = some (.ptr 0 8) ∧ w1757.S0.reg .rdi = some (.ptr 0 1120) ∧
    w1757.S0.reg .rsi = some (.ptr 0 1576) ∧ w1757.S0.reg .rdx = some (.lit 384) ∧
    writesWithin w1757.S0 [(0, 8, 16), (0, 1096, 1120)] = true := by
  decide +kernel
theorem e1765 : callOk2 [] [] [] c1757 c1765 8 w1757.S0 lim0 [cstk, (0, 1120, 1504)] [] = true := by
  decide +kernel
theorem e1765_cov : (c1757.dirty ++ lim0 ++ [cstk, (0, 1120, 1504)]).all
    (covered [] (exOf [] []) c1757 c1765) = true := by
  decide +kernel
/-- The scratch's walks: leaf order `w1765` = [at `1780`, at `1943`, `__rust_alloc`, at `1808`];
`w1781` = [at `1943`, `__rust_alloc`, at `1808`]; `w1817` = [at `1808`, at `1953`,
`__rust_alloc_zeroed`]; `w1954` = [`__rust_alloc_zeroed`]; `w1965` = [at `2633`, at `1992`]. -/
theorem w1765_ok : isZ24 (regOf w1765.S0 .rax) = true ∧
    writesWithin w1765.S0 [(0, 1048, 1096)] = true ∧
    w1765.S2.reg .rsp = some (.ptr 0 8) ∧ w1765.S2.reg .rdi = some (tblB tblT0) ∧
    w1765.S2.reg .rsi = some (.lit 8) ∧ w1765.S2.reg .r13 = some (tblR tblT0) ∧
    writesWithin w1765.S2 [(0, 8, 16), (0, 1048, 1096)] = true ∧
    w1765.S3.reg .rsp = some (.ptr 0 16) := by decide +kernel
theorem w1781_ok : w1781.S1.reg .rsp = some (.ptr 0 8) ∧ w1781.S1.reg .rdi = some (tblB tblT1) ∧
    w1781.S1.reg .rsi = some (.lit 8) ∧ w1781.S1.reg .r13 = some (tblR tblT1) ∧
    writesWithin w1781.S1 [(0, 8, 16)] = true ∧ w1781.S2.reg .rsp = some (.ptr 0 16) := by
  decide +kernel
/-- `w1817`'s leaf at a refused allocation: the alignment in RDI. -/
theorem w1817_rdi : w1817.S0.reg .rdi = some (.lit 8) := by heavy_decide
theorem w1817_ok : w1817.S0.reg .rsp = some (.ptr 0 16) ∧ isZ24 (regOf w1817.S1 .rax) = true ∧
    writesWithin w1817.S1 [] = true ∧ w1817.S2.reg .rsp = some (.ptr 0 8) ∧
    w1817.S2.reg .rdi = some (.lit 38400) ∧ w1817.S2.reg .rsi = some (.lit 8) ∧
    w1817.S2.reg .r14 = some (.lit 0) ∧ writesWithin w1817.S2 [(0, 8, 16)] = true := by
  decide +kernel
theorem w1954_ok : w1954.S0.reg .rsp = some (.ptr 0 8) ∧
    w1954.S0.reg .rdi = some (.bin .shl .W64 (.lit 38400) (slotS 102)) ∧
    w1954.S0.reg .rsi = some (.lit 8) ∧ w1954.S0.reg .r14 = some (slotS 102) ∧
    writesWithin w1954.S0 [(0, 8, 16)] = true := by decide +kernel
/-- `w1965`'s leaf at a refused allocation: the alignment in RDI. -/
theorem w1965_rdi : w1965.S0.reg .rdi = some (.lit 8) := by heavy_decide
theorem w1965_ok : w1965.S0.reg .rsp = some (.ptr 0 16) ∧
    w1965.S1.reg .rcx = some (.bin .shl .W64 (.lit 4800) (.var 103)) ∧
    writesWithin w1965.S1 [(0, 144, 152), (0, 256, 304), (0, 432, 440)] = true := by decide +kernel

theorem e1780 : edgeOkF 18 [(99, regOf w1765.S0 .rax), (100, quotS (.var 30))] c1765 c1780 8 w1765.S0 lim0 = true := by
  decide +kernel
theorem e1780_cov : (c1765.dirty ++ lim0).all (covered [(99, regOf w1765.S0 .rax), (100, quotS (.var 30))] [] c1765 c1780) = true := by
  decide +kernel
theorem e1817a : callOk2 [(77, regOf w1765.S2 .r13)] [(.rax, 78)] [] c1765 c1817 8 w1765.S2 lim0
    [cstk] [] = true := by decide +kernel
theorem e1817a_cov : (c1765.dirty ++ lim0 ++ [cstk]).all
    (covered [(77, regOf w1765.S2 .r13)] (exOf [(.rax, 78)] []) c1765 c1817) = true := by
  decide +kernel
theorem e1817b : callOk2 [(77, regOf w1781.S1 .r13)] [(.rax, 78)] [] c1781 c1817 8 w1781.S1 lim0
    [cstk] [] = true := by decide +kernel
theorem e1817b_cov : (c1781.dirty ++ lim0 ++ [cstk]).all
    (covered [(77, regOf w1781.S1 .r13)] (exOf [(.rax, 78)] []) c1781 c1817) = true := by
  decide +kernel
theorem e1953 : edgeOkF 18 [(101, regOf w1817.S1 .rax), (102, quotS (.var 30))] c1817 c1953 8 w1817.S1 lim0 = true := by
  decide +kernel
theorem e1953_cov : (c1817.dirty ++ lim0).all (covered [(101, regOf w1817.S1 .rax), (102, quotS (.var 30))] [] c1817 c1953) = true := by
  decide +kernel
theorem e1965a : callOk2 [(103, regOf w1817.S2 .r14)] [(.rax, 80)] [] c1817 c1965 8 w1817.S2 lim0
    [cstk] [] = true := by decide +kernel
theorem e1965a_cov : (c1817.dirty ++ lim0 ++ [cstk]).all
    (covered [(103, regOf w1817.S2 .r14)] (exOf [(.rax, 80)] []) c1817 c1965) = true := by
  decide +kernel
theorem e1965b : callOk2 [(103, regOf w1954.S0 .r14)] [(.rax, 80)] [] c1954 c1965 8 w1954.S0 lim0
    [cstk] [] = true := by decide +kernel
theorem e1965b_cov : (c1954.dirty ++ lim0 ++ [cstk]).all
    (covered [(103, regOf w1954.S0 .r14)] (exOf [(.rax, 80)] []) c1954 c1965) = true := by
  decide +kernel
theorem e1992m : edgeOkF 18 (σ1992 w1965.S1) c1965 c1992 8 w1965.S1 lim0 = true := by decide +kernel
theorem e1992m_cov : (c1965.dirty ++ lim0).all (covered (σ1992 w1965.S1) [] c1965 c1992) = true := by
  decide +kernel


end

end ProverX64V3Clmul.KeccakGkr.Prove
