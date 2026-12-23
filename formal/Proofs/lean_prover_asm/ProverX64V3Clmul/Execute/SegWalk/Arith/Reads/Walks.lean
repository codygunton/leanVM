module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the walks from the cuts

One `sym_walk` per cut (`Reads.Cuts`), and each edge's check (`heavy_decide`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Field.Powers (d2T cT c2T)

set_option Elab.async false

sym_walk wE := run code jt [P1.i, V1.i, 9665] E.i E.S
sym_walk wV1 := run code jt [] V1.i V1.S
sym_walk wP1 := run code jt [C1o.i, 9665] P1.i P1.S
sym_walk wC1o := run code jt [J.i, Q1.i, 9665] C1o.i C1o.S
sym_walk wO1 := run code jt [C1v.i, 9665] O1.i O1.S
sym_walk wC1v := run code jt [J.i, Q1.i, 9665] C1v.i C1v.S
sym_walk wQ1 := run code jt [] Q1.i Q1.S
sym_walk wO2 := run code jt [G1.i, F1.i, 9665] O2.i O2.S
sym_walk wF1 := run code jt [] F1.i F1.S
sym_walk wG1 := run code jt [H1.i] G1.i G1.S
sym_walk wH1 := run code jt [J.i] H1.i H1.S
sym_walk wJ := run code jt [P2.i, V2.i, 9665] J.i J.S
sym_walk wV2 := run code jt [] V2.i V2.S
sym_walk wP2 := run code jt [C2o.i, 9665] P2.i P2.S
sym_walk wC2o := run code jt [M.i, X.i, Q2.i, 9665] C2o.i C2o.S
sym_walk wO3 := run code jt [C2v.i, 9665] O3.i O3.S
sym_walk wC2v := run code jt [M.i, X.i, Q2.i, 9665] C2v.i C2v.S
sym_walk wQ2 := run code jt [] Q2.i Q2.S
sym_walk wO4 := run code jt [G2.i, F2.i, 9665] O4.i O4.S
sym_walk wF2 := run code jt [] F2.i F2.S
sym_walk wG2 := run code jt [H2.i] G2.i G2.S
sym_walk wH2 := run code jt [M.i, X.i] H2.i H2.S
sym_walk wM := run code jt [A.i] M.i M.S
sym_walk wA := run code jt [B.i] A.i A.S
sym_walk wB := run code jt [X.i] B.i B.S

@[expose] public section

/-- A call's ranges in the cut's regions: the segment, which a call on it may write whole. -/
def climS : List (Nat × Nat × Nat) := [(1, 0, 272)]

/-- A call's own write: its return slot. -/
def limR : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- The copy of a cell `r`'s word to `a`'s lanes (`64(%rsp)`, RBX). -/
def σva (r : Nat) : List (Nat × Sym) := [(25, .load r 0 8), (26, .load r 8 8), (27, .load r 16 8)]

/-- The copy of a cell `r`'s word to `b`'s lanes (`32(%rsp)`, R14). -/
def σvb (r : Nat) : List (Nat × Sym) := [(22, .load r 0 8), (23, .load r 8 8), (24, .load r 16 8)]

/-- `XOR`'s sum of `a`'s lanes and `b`'s (`b`'s `x0`, `x1`, `x2`). -/
def σx (x0 x1 x2 : Sym) : List (Nat × Sym) :=
  [(50, .bin .xor .W64 x0 (.var 25)), (51, .bin .xor .W64 x1 (.var 26)), (52, .bin .xor .W64 x2 (.var 27))]

/-- The own range's ends, the segment's `224` and `228`. -/
def σown : List (Nat × Sym) := [(40, .load 1 224 4), (41, .load 1 228 4)]

/-- The push's `nbump` and length. -/
def σpush : List (Nat × Sym) := [(47, nbumpS), (48, .load 1 64 8)]

def σM : List (Nat × Sym) :=
  [(31, d0R .clmul), (32, d1R .clmul), (33, d0R .clmulhi), (34, d1R .clmulhi), (35, d2T .clmul),
    (36, d2T .clmulhi)]
def σA : List (Nat × Sym) := [(37, cT 0 (.var 31) (.var 33)), (38, cT 1 (.var 32) (.var 34))]
def σB : List (Nat × Sym) := [(50, .var 37), (51, .var 38), (52, c2T)]

end

public section

/-! ## `read a` -/

theorem ok_E_P1 : edgeOk2 (σown ++ [(60, slotA 56), (44, usedS 56)]) E P1 3 wE.S0 E.dirty = true ∧
    dirtyRs.all (covered (σown ++ [(60, slotA 56), (44, usedS 56)]) [] E P1) = true := by heavy_decide
theorem ok_E_V1a : edgeOk2 [] E V1 3 wE.S1 E.dirty = true ∧ dirtyRs.all (covered [] [] E V1) = true := by
  heavy_decide
theorem ok_E_V1b : edgeOk2 [] E V1 3 wE.S2 E.dirty = true ∧ dirtyRs.all (covered [] [] E V1) = true := by
  heavy_decide
theorem ok_V1_O1 : callOk2 [] [(.rax, 46)] [] V1 O1 3 wV1.S0 limR climS [] = true ∧
    (V1.dirty ++ limR ++ climS).all (covered [] (exOf [(.rax, 46)] []) V1 O1) = true ∧
    wV1.S0.reg .rsp = some (.ptr 0 0) ∧ wV1.S0.reg .rdi = some (.ptr 1 0) ∧
    wV1.S0.reg .rsi = some (.un .trunc .W32 (.var 12)) := by heavy_decide
theorem ok_P1_C1o : edgeOk2 [(63, cellS 56)] P1 C1o 4 wP1.S0 P1.dirty = true ∧
    dirtyRs.all (covered [(63, cellS 56)] [] P1 C1o) = true := by heavy_decide
theorem ok_C1o_J : edgeOk2 (σva 4) C1o J 3 wC1o.S3 C1o.dirty = true ∧
    dirtyRs.all (covered (σva 4) [] C1o J) = true := by heavy_decide
theorem ok_O1_C1v : edgeOk2 (σown ++ [(63, .var 46), (44, usedS 56)]) O1 C1v 3 wO1.S0 O1.dirty = true ∧
    dirtyRs.all (covered (σown ++ [(63, .var 46), (44, usedS 56)]) [] O1 C1v) = true := by heavy_decide
theorem ok_C1v_Q1a : edgeOk2 (σva 3) C1v Q1 3 wC1v.S0 C1v.dirty = true ∧
    dirtyRs.all (covered (σva 3) [] C1v Q1) = true := by heavy_decide
theorem ok_C1v_Q1b : edgeOk2 (σva 3) C1v Q1 3 wC1v.S1 C1v.dirty = true ∧
    dirtyRs.all (covered (σva 3) [] C1v Q1) = true := by heavy_decide
theorem ok_Q1_O2 : callOk2 [] [(.rax, 63)] [] Q1 O2 3 wQ1.S0 limR climS [] = true ∧
    (Q1.dirty ++ limR ++ climS).all (covered [] (exOf [(.rax, 63)] []) Q1 O2) = true ∧
    wQ1.S0.reg .rsp = some (.ptr 0 0) ∧ wQ1.S0.reg .rdi = some (.ptr 1 0) ∧
    wQ1.S0.reg .rsi = some (.un .trunc .W32 (.var 12)) := by heavy_decide
theorem ok_O2_G1 : edgeOk2 σpush O2 G1 3 wO2.S0 O2.dirty = true ∧
    dirtyRs.all (covered σpush [] O2 G1) = true := by heavy_decide
theorem ok_O2_F1 : edgeOk2 σpush O2 F1 3 wO2.S0 O2.dirty = true ∧
    dirtyRs.all (covered σpush [] O2 F1) = true := by heavy_decide
theorem ok_F1_G1 : callOk2 [] [] [] F1 G1 3 wF1.S0 limR climS [] = true ∧
    (F1.dirty ++ limR ++ climS).all (covered [] [] F1 G1) = true ∧
    wF1.S0.reg .rsp = some (.ptr 0 0) ∧ wF1.S0.reg .rdi = some (.ptr 1 48) := by heavy_decide
theorem ok_G1_H1 : edgeOk2 [(49, .load 1 56 8), (61, pendS)] G1 H1 3 wG1.S0 G1.dirty = true ∧
    dirtyRs.all (covered [(49, .load 1 56 8), (61, pendS)] [] G1 H1) = true := by heavy_decide
theorem ok_H1_J : edgeOk2 [] H1 J 3 wH1.S0 H1.dirty = true ∧ dirtyRs.all (covered [] [] H1 J) = true := by
  heavy_decide

/-! ## `read b` -/

theorem ok_J_P2 : edgeOk2 (σown ++ [(60, slotA 57), (45, usedS 57)]) J P2 3 wJ.S0 J.dirty = true ∧
    dirtyRs.all (covered (σown ++ [(60, slotA 57), (45, usedS 57)]) [] J P2) = true := by heavy_decide
theorem ok_J_V2a : edgeOk2 [] J V2 3 wJ.S1 J.dirty = true ∧ dirtyRs.all (covered [] [] J V2) = true := by
  heavy_decide
theorem ok_J_V2b : edgeOk2 [] J V2 3 wJ.S2 J.dirty = true ∧ dirtyRs.all (covered [] [] J V2) = true := by
  heavy_decide
theorem ok_V2_O3 : callOk2 [] [(.rax, 46)] [] V2 O3 3 wV2.S0 limR climS [] = true ∧
    (V2.dirty ++ limR ++ climS).all (covered [] (exOf [(.rax, 46)] []) V2 O3) = true ∧
    wV2.S0.reg .rsp = some (.ptr 0 0) ∧ wV2.S0.reg .rdi = some (.ptr 1 0) ∧
    wV2.S0.reg .rsi = some (.un .trunc .W32 (.var 7)) := by heavy_decide
theorem ok_P2_C2o : edgeOk2 [(63, cellS 57)] P2 C2o 4 wP2.S0 P2.dirty = true ∧
    dirtyRs.all (covered [(63, cellS 57)] [] P2 C2o) = true := by heavy_decide
theorem ok_C2o_X : edgeOk2 (σx (.load 4 0 8) (.load 4 8 8) (.load 4 16 8)) C2o X 3 wC2o.S3 C2o.dirty = true ∧
    dirtyRs.all (covered (σx (.load 4 0 8) (.load 4 8 8) (.load 4 16 8)) [] C2o X) = true := by
  heavy_decide
theorem ok_C2o_M : edgeOk2 (σvb 4) C2o M 3 wC2o.S4 C2o.dirty = true ∧
    dirtyRs.all (covered (σvb 4) [] C2o M) = true := by heavy_decide
theorem ok_O3_C2v : edgeOk2 (σown ++ [(63, .var 46), (45, usedS 57)]) O3 C2v 3 wO3.S0 O3.dirty = true ∧
    dirtyRs.all (covered (σown ++ [(63, .var 46), (45, usedS 57)]) [] O3 C2v) = true := by heavy_decide
theorem ok_C2v_Q2a : edgeOk2 (σvb 3) C2v Q2 3 wC2v.S0 C2v.dirty = true ∧
    dirtyRs.all (covered (σvb 3) [] C2v Q2) = true := by heavy_decide
theorem ok_C2v_Q2b : edgeOk2 (σvb 3) C2v Q2 3 wC2v.S1 C2v.dirty = true ∧
    dirtyRs.all (covered (σvb 3) [] C2v Q2) = true := by heavy_decide
theorem ok_Q2_O4 : callOk2 [] [(.rax, 63)] [] Q2 O4 3 wQ2.S0 limR climS [] = true ∧
    (Q2.dirty ++ limR ++ climS).all (covered [] (exOf [(.rax, 63)] []) Q2 O4) = true ∧
    wQ2.S0.reg .rsp = some (.ptr 0 0) ∧ wQ2.S0.reg .rdi = some (.ptr 1 0) ∧
    wQ2.S0.reg .rsi = some (.un .trunc .W32 (.var 7)) := by heavy_decide
theorem ok_O4_G2 : edgeOk2 σpush O4 G2 3 wO4.S0 O4.dirty = true ∧
    dirtyRs.all (covered σpush [] O4 G2) = true := by heavy_decide
theorem ok_O4_F2 : edgeOk2 σpush O4 F2 3 wO4.S0 O4.dirty = true ∧
    dirtyRs.all (covered σpush [] O4 F2) = true := by heavy_decide
theorem ok_F2_G2 : callOk2 [] [] [] F2 G2 3 wF2.S0 limR climS [] = true ∧
    (F2.dirty ++ limR ++ climS).all (covered [] [] F2 G2) = true ∧
    wF2.S0.reg .rsp = some (.ptr 0 0) ∧ wF2.S0.reg .rdi = some (.ptr 1 48) := by heavy_decide
theorem ok_G2_H2 : edgeOk2 [(49, .load 1 56 8), (61, pendS)] G2 H2 3 wG2.S0 G2.dirty = true ∧
    dirtyRs.all (covered [(49, .load 1 56 8), (61, pendS)] [] G2 H2) = true := by heavy_decide
theorem ok_H2_M : edgeOk2 [] H2 M 3 wH2.S0 H2.dirty = true ∧ dirtyRs.all (covered [] [] H2 M) = true := by
  heavy_decide
theorem ok_H2_X : edgeOk2 (σx (.var 22) (.var 23) (.var 24)) H2 X 3 wH2.S1 H2.dirty = true ∧
    dirtyRs.all (covered (σx (.var 22) (.var 23) (.var 24)) [] H2 X) = true := by heavy_decide

/-! ## The product -/

theorem ok_M_A : edgeOk2 σM M A 3 wM.S0 M.dirty = true ∧ dirtyRs.all (covered σM [] M A) = true := by
  heavy_decide
theorem ok_A_B : edgeOk2 σA A B 3 wA.S0 A.dirty = true ∧ dirtyRs.all (covered σA [] A B) = true := by
  heavy_decide
theorem ok_B_X : edgeOk2 σB B X 3 wB.S0 B.dirty = true ∧ dirtyRs.all (covered σB [] B X) = true := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
