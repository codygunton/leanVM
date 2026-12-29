module

public import ProverAsm.Bus.X64.TableInputs.Scaled.Cuts
public import ProverAsm.Bus.X64.Sret.Cut
public import ProverAsm.Bus.X64.Sret.Prod
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.TableInputs.Scaled.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.BusFormScaled

/-!
# `BusForm::scaled`: the walks and their edges

One walk from each cut, and the checks of its leaves: the ghosts of each edge (`σ…`), the products' networks (`net…`),
the words stored (`st…`).
-/

namespace ProverAsm.Bus.X64.TableInputs.Scaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes ProverAsm.Bus.X64.Sret
open ProverX64V3Clmul.Bus.BusFormScaled (code)
open ProverAsm.Bus.X64.BalanceCallees.FoldHalves (laneOf)

set_option Elab.async false

@[expose] public section

/-- `n` elements of `8 (a + 1)` bytes, as the code computes it. -/
def bytesS (n : Sym) (a : Nat) : Sym :=
  .bin .add .W64 (.bin .mul .W64 n (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 n (.lit 8)) (.lit a))

/-- No coefficient: the address `8`. -/
def σ0k : List (Nat × Sym) := [(20, .load 2 16 8), (25, .lit 8), (22, .load 2 40 8)]

/-- The first call of `malloc`. -/
def σM1 : List (Nat × Sym) := [(20, .load 2 16 8), (21, .load 2 8 8)]

/-- `w`'s limbs. -/
def σW : List (Nat × Sym) := [(30, .load 3 0 8), (31, .load 3 8 8), (34, .load 3 16 8)]

/-- To the first loop. -/
def σH1 : List (Nat × Sym) := σW ++ [(27, .lit 16), (28, .var 20), (40, .var 21), (41, .var 25)]

/-- To the second loop. -/
def σH2 : List (Nat × Sym) := σW ++ [(27, .lit 32), (28, .var 22), (40, .var 23), (41, .var 26)]

/-- A loop's back edge, `rd` bytes on. -/
def σB (rd : Nat) : List (Nat × Sym) :=
  [(27, .bin .add .W64 (.lit rd) (.var 27)), (28, .bin .sub .W64 (.var 28) (.lit 1)),
    (40, .bin .add .W64 (.var 40) (.lit rd)), (41, .bin .add .W64 (.var 41) (.lit rd))]

/-- The first loop's end. -/
def σE1 : List (Nat × Sym) := [(22, .load 2 40 8)]

/-- The second call of `malloc`. -/
def σM2 : List (Nat × Sym) := [(23, .load 2 32 8)]

/-- To the second loop's reduction. -/
def σQ2 (S : SState) : List (Nat × Sym) :=
  [(50, laneOf S .mm4 0), (51, laneOf S .mm4 1)] ++ σL S .mm7 .mm6 .mm5

/-- No product: the address `8`. -/
def σZ : List (Nat × Sym) := σW ++ [(26, .lit 8)]

end

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wPm1 := run code (jumpTable code) cuts pm1.i pm1.S
sym_walk wHd1 := run code (jumpTable code) cuts hd1.i hd1.S
sym_walk wRq1 := run code (jumpTable code) cuts rq1.i rq1.S
sym_walk wNk := run code (jumpTable code) cuts nk.i nk.S
sym_walk wPm2 := run code (jumpTable code) cuts pm2.i pm2.S
sym_walk wHd2 := run code (jumpTable code) cuts hd2.i hd2.S
sym_walk wRq2 := run code (jumpTable code) cuts rq2.i rq2.S
sym_walk wZ2 := run code (jumpTable code) cuts z2.i z2.S
sym_walk wFin := run code (jumpTable code) cuts fin.i fin.S
sym_walk wRqf := run code (jumpTable code) cuts rqf.i rqf.S

public section

theorem okE0 : edgeOk2 σ0k entry nk 2 wEntry.S0 dirt = true := by decide +kernel
theorem okE1 : edgeOk2 σ0k entry z2 2 wEntry.S0 dirt = true := by decide +kernel
theorem okE2 : callOk2 σM1 [(.rax, 25)] [] entry pm1 pm1.rs.length wEntry.S1 dirt [] [] = true := by decide +kernel
theorem ckE2 : callCk fsz 72 entry pm1 wEntry.S1 dirt = true := by decide +kernel
theorem rdiE : wEntry.S1.reg .rdi = some (bytesS (.load 2 16 8) 2) := by decide +kernel
theorem rdiP1 : wPm1.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem okP1 : edgeOk2 σH1 pm1 hd1 2 wPm1.S1 [] = true := by decide +kernel
theorem okH1 : edgeOk2 (σL wHd1.S0 .mm6 .mm5 .mm4) hd1 rq1 2 wHd1.S0 [] = true := by decide +kernel
theorem netH1 : nets wHd1.S0 .mm6 .mm5 .mm4 (ld 6 0) = true := by decide +kernel
theorem okB1 : edgeOk2 (σB 24) rq1 hd1 2 wRq1.S0 [(7, 0, 24)] = true := by decide +kernel
theorem okB1z : edgeOk2 σE1 rq1 z2 2 wRq1.S1 [(7, 0, 24)] = true := by decide +kernel
theorem okB1k : edgeOk2 σE1 rq1 nk 2 wRq1.S1 [(7, 0, 24)] = true := by decide +kernel
theorem stB1 : storedW wRq1.S0 7 0 (prodW loA) = true ∧ storedW wRq1.S1 7 0 (prodW loA) = true := by decide +kernel
theorem okNk : callOk2 σM2 [(.rax, 26)] [] nk pm2 pm2.rs.length wNk.S0 dirt [] [] = true := by decide +kernel
theorem ckNk : callCk fsz 72 nk pm2 wNk.S0 dirt = true := by decide +kernel
theorem rdiNk : wNk.S0.reg .rdi = some (bytesS (.var 22) 4) := by decide +kernel
theorem rdiP2 : wPm2.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem okP2 : edgeOk2 σH2 pm2 hd2 2 wPm2.S1 [] = true := by decide +kernel
theorem okH2 : edgeOk2 (σQ2 wHd2.S0) hd2 rq2 2 wHd2.S0 [] = true := by decide +kernel
theorem netH2 : nets wHd2.S0 .mm7 .mm6 .mm5 (ld 6 16) = true := by decide +kernel
theorem colH2 : laneOf wHd2.S0 .mm4 0 = .load 6 0 8 ∧ laneOf wHd2.S0 .mm4 1 = .load 6 8 8 := by decide +kernel
theorem okB2 : edgeOk2 (σB 40) rq2 hd2 2 wRq2.S0 [(7, 0, 40)] = true := by decide +kernel
theorem okB2f : edgeOk2 [] rq2 fin 2 wRq2.S1 [(7, 0, 40)] = true := by decide +kernel
theorem stB2 : storedW wRq2.S0 7 0 [.var 50, .var 51] = true ∧ storedW wRq2.S0 7 16 (prodW loB) = true ∧
    storedW wRq2.S1 7 0 [.var 50, .var 51] = true ∧ storedW wRq2.S1 7 16 (prodW loB) = true := by decide +kernel
theorem okZ : edgeOk2 σZ z2 fin 2 wZ2.S0 [] = true := by decide +kernel
theorem okF : edgeOk2 (σL wFin.S0 .mm4 .mm1 .mm0) fin rqf 2 wFin.S0 [] = true := by decide +kernel
theorem netF : nets wFin.S0 .mm4 .mm1 .mm0 (ld 2 48) = true := by decide +kernel
theorem okR : exitOk fsz rqf.toCut wRqf.S0 (.var 16) [(1, 0, 72)] = true := by decide +kernel
theorem stR : storedW wRqf.S0 1 0 [.var 20, .var 25, .var 20, .var 22, .var 26, .var 22] = true ∧
    storedW wRqf.S0 1 48 (prodW loA) = true := by decide +kernel

/-- The checks of the edges between the cuts. -/
theorem cks : edgeCk fsz 72 entry nk dirt = true ∧ edgeCk fsz 72 entry z2 dirt = true ∧
    edgeCk fsz 72 pm1 hd1 [] = true ∧ edgeCk fsz 72 hd1 rq1 [] = true ∧
    edgeCk fsz 72 rq1 hd1 [(7, 0, 24)] = true ∧ edgeCk fsz 72 rq1 z2 [(7, 0, 24)] = true ∧
    edgeCk fsz 72 rq1 nk [(7, 0, 24)] = true ∧ edgeCk fsz 72 pm2 hd2 [] = true ∧
    edgeCk fsz 72 hd2 rq2 [] = true ∧ edgeCk fsz 72 rq2 hd2 [(7, 0, 40)] = true ∧
    edgeCk fsz 72 rq2 fin [(7, 0, 40)] = true ∧ edgeCk fsz 72 z2 fin [] = true ∧ edgeCk fsz 72 fin rqf [] = true ∧
    limsOk fsz 72 rqf [(1, 0, 72)] = true ∧ limsOk fsz 72 rq1 [(7, 0, 24)] = true ∧
    limsOk fsz 72 rq2 [(7, 0, 40)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.TableInputs.Scaled
