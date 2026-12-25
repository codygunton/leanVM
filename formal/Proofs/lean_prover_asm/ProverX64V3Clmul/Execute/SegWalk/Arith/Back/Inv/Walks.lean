module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the quotient's walks

One `sym_walk` per cut (`Inv.Cuts`), each with one leaf, and each edge's check (`decide +kernel`):
the walks between the products' cuts, and `wA2`'s call of `F64::inv` (8727) with the norm's `c0`
in RDI.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wE := run code jt [A1.i] E.i E.S
sym_walk wA1 := run code jt [B1.i] A1.i A1.S
sym_walk wB1 := run code jt [N.i] B1.i B1.S
sym_walk wN := run code jt [A2.i] N.i N.S
sym_walk wA2 := run code jt [] A2.i A2.S
sym_walk wF := run code jt [A3.i] F.i F.S
sym_walk wA3 := run code jt [B3.i] A3.i A3.S
sym_walk wB3 := run code jt [T.i] B3.i B3.S
sym_walk wT := run code jt [A4.i] T.i T.S
sym_walk wA4 := run code jt [B4.i] A4.i A4.S
sym_walk wB4 := run code jt [X.i] B4.i B4.S

public section

/-! ## `m` -/

theorem ok_E : edgeOk2 σ1 E A1 2 wE.S0 [] = true ∧
    (E.dirty ++ []).all (covered σ1 [] E A1) = true := by decide +kernel

theorem ok_A1 : edgeOk2 σB A1 B1 2 wA1.S0 [] = true ∧
    (A1.dirty ++ []).all (covered σB [] A1 B1) = true := by decide +kernel

theorem ok_B1 : edgeOk2 (σR 44) B1 N 2 wB1.S0 [] = true ∧
    (B1.dirty ++ []).all (covered (σR 44) [] B1 N) = true := by decide +kernel

/-! ## The norm and `F64::inv` -/

theorem ok_N : edgeOk2 σ2 N A2 2 wN.S0 limM = true ∧
    (N.dirty ++ limM).all (covered σ2 [] N A2) = true := by decide +kernel

/-- `m`'s stores: lanes 0, 1 at `64(%rsp)`, lane 2 and zero at `144`. -/
theorem ok_N_m : ∀ i < 8, findWrite 0 (72 + i) wN.S0.mem = some (.var 44, i) ∧
    findWrite 0 (80 + i) wN.S0.mem = some (.var 45, i) ∧
    findWrite 0 (152 + i) wN.S0.mem = some (.var 46, i) := by decide +kernel

/-- The call of `F64::inv`: RAX its result (ghost 47), the return slot its one write; RDI the
norm's `c0`, RSP the frame's `0`. -/
theorem ok_call : callOk2 [] [(.rax, 47)] [] A2 F 2 wA2.S0 limR [] [] = true ∧
    (A2.dirty ++ limR ++ []).all (covered [] (exOf [(.rax, 47)] []) A2 F) = true ∧
    wA2.S0.reg .rdi = some nRed ∧ wA2.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

/-! ## `t` -/

theorem ok_F : edgeOk2 σ3 F A3 2 wF.S0 [] = true ∧
    (F.dirty ++ []).all (covered σ3 [] F A3) = true := by decide +kernel

theorem ok_A3 : edgeOk2 σB A3 B3 2 wA3.S0 [] = true ∧
    (A3.dirty ++ []).all (covered σB [] A3 B3) = true := by decide +kernel

theorem ok_B3 : edgeOk2 (σR 48) B3 T 2 wB3.S0 [] = true ∧
    (B3.dirty ++ []).all (covered (σR 48) [] B3 T) = true := by decide +kernel

/-! ## `c · t` -/

theorem ok_T : edgeOk2 σ4 T A4 2 wT.S0 [] = true ∧
    (T.dirty ++ []).all (covered σ4 [] T A4) = true := by decide +kernel

theorem ok_A4 : edgeOk2 σB A4 B4 2 wA4.S0 [] = true ∧
    (A4.dirty ++ []).all (covered σB [] A4 B4) = true := by decide +kernel

theorem ok_B4 : edgeOk2 (σR 51) B4 X 2 wB4.S0 limX = true ∧
    (B4.dirty ++ limX).all (covered (σR 51) [] B4 X) = true := by decide +kernel

/-- The quotient's stores: lanes 0, 1 at `64(%rsp)` and `192`. -/
theorem ok_B4_q : ∀ i < 8, findWrite 0 (72 + i) wB4.S0.mem = some (.var 37, i) ∧
    findWrite 0 (80 + i) wB4.S0.mem = some (.var 38, i) ∧
    findWrite 0 (200 + i) wB4.S0.mem = some (.var 37, i) ∧
    findWrite 0 (208 + i) wB4.S0.mem = some (.var 38, i) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv
