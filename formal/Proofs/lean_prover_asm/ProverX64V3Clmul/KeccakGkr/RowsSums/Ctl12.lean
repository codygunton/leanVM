module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts12
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Div
public meta import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts12
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure12

/-!
# `Closure12`'s control flow: its walks and their edges (x86-64)

The walks from every cut but those inside a pair's and a single row's code, and the edges between them: `g…` the next cut's ghosts, `k…` the edge.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12
open ProverAsm.Commit.X64.RunLayers (learnOk)

set_option Elab.async false

sym_walk wE := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts entry.i entry.S
sym_walk w14 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c14.i c14.S
sym_walk w23 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c23.i c23.S
sym_walk w48 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c48.i c48.S
sym_walk w84 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c84.i c84.S
sym_walk w96 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c96.i c96.S
sym_walk w111 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c111.i c111.S
sym_walk w131 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c131.i c131.S
sym_walk w159 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c159.i c159.S
sym_walk w697 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c697.i c697.S
sym_walk w705 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c705.i c705.S
sym_walk w732 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c732.i c732.S
sym_walk w932 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c932.i c932.S
sym_walk w938 := run OpenRowsAndSumsClosure12.code (jumpTable OpenRowsAndSumsClosure12.code) cuts c938.i c938.S

/-! ## The edges' ghosts and checks -/

public section

/-- The addresses of a pair's elements and rows, and of a single row's. -/
def pairσ : List (Nat × Sym) :=
  [(70, ad (ad (.var 53) (ml (x3 (.bin .and .W32 (.var 65) (.lit 14))) 8)) (.lit 72)), (71, ad (.var 45) (ml (x3 (.bin .shr .W64 tS (.lit 4))) 8)),
    (72, ad (ad (.var 66) (ad (.var 47) (.var 58))) (.lit (2 ^ 64 - 40))), (73, ad (ad (.var 66) (ad (.var 49) (.var 58))) (.lit (2 ^ 64 - 40))),
    (74, ad (ad (ad (.var 59) (.var 51)) (ml (.var 66) 2)) (.lit (2 ^ 64 - 88))), (75, ad (.var 54) (ml (.var 66) 4))]

def oddσ : List (Nat × Sym) :=
  [(70, ad (ad (.var 53) (ml (x3 (.bin .and .W32 (.un .trunc .W32 (.var 76)) (.lit 15))) 8)) (.lit 72)),
    (71, ad (.var 45) (ml (x3 (.bin .shr .W64 (.var 76) (.lit 4))) 8)), (72, ad (.var 78) (.var 47)), (73, ad (.var 78) (.var 49)),
    (74, ad (.var 77) (.var 51)), (75, .var 79)]

/-- The slot's and the headers' addresses. -/
def slotσ : List (Nat × Sym) :=
  [(26, ad (.var 31) (.bin .shl .W64 (.var 38) (.lit 7))), (40, ad (.var 81) (.lit 8)), (41, ad (.var 82) (.lit 8)), (42, ad (.var 83) (.lit 8)),
    (43, ad (.var 85) (.lit 8)), (44, .var 84)]


theorem k14_23 : edgeC slotσ c14 c23' 10 w14.S0 limF limF c23'.aliases = true := by decide +kernel

@[expose] def g23_48e : List (Nat × Sym) := mkσG 27 c48 w23.S0

theorem k23_48e : edgeC g23_48e c23 c48 16 w23.S0 [(0, 0, 416), (10, 0, 104)] limF [(.var 39, 10, 0), (.var 29, 10, 8)] = true := by decide +kernel

@[expose] def g23_48f : List (Nat × Sym) := mkσG 27 c48 w23.S1

theorem k23_48f : edgeC g23_48f c23 c48 16 w23.S1 [(0, 0, 416), (10, 0, 104)] limF [(.var 39, 10, 0), (.var 29, 10, 8)] = true := by decide +kernel

@[expose] def g48_96 : List (Nat × Sym) := mkσG 27 c96 w48.S0

theorem k48_96 : edgeC g48_96 c48 c96 16 w48.S0 limF limF [] = true := by decide +kernel


theorem k84_938 : edgeC [] c84 c938 16 w84.S0 limF limF [] = true := by decide +kernel

@[expose] def g84_96 : List (Nat × Sym) := mkσG 27 c96 w84.S0

theorem k84_96 : edgeC g84_96 c84 c96 16 w84.S0 limF limF [] = true := by decide +kernel


theorem k96_130 : edgeC [] c96 c130 16 w96.S0 limF limF [] = true := by decide +kernel


theorem k96_110 : edgeC [] c96 c110 16 w96.S1 limF limF [] = true := by decide +kernel

@[expose] def g111_705 : List (Nat × Sym) := mkσG 27 c705 w111.S1

theorem k111_705 : edgeC g111_705 c111 c705 16 w111.S1 limF limF [] = true := by decide +kernel

@[expose] def g111_159 : List (Nat × Sym) := mkσG 27 c159 w111.S2

theorem k111_159 : edgeC g111_159 c111 c159 16 w111.S2 limF limF [] = true := by decide +kernel

@[expose] def g131_705 : List (Nat × Sym) := mkσG 27 c705 w131.S0

theorem k131_705 : edgeC g131_705 c131 c705 16 w131.S0 limF limF [] = true := by decide +kernel

@[expose] def g131_159 : List (Nat × Sym) := mkσG 27 c159 w131.S1

theorem k131_159 : edgeC g131_159 c131 c159 16 w131.S1 limF limF [] = true := by decide +kernel


theorem k159_188 : edgeC pairσ c159 c188' 16 w159.S6 limF limF alP = true := by decide +kernel

@[expose] def g697_159 : List (Nat × Sym) := mkσG 27 c159 w697.S0

theorem k697_159 : edgeC g697_159 c697 c159 16 w697.S0 limF limF [] = true := by decide +kernel

@[expose] def g697_705 : List (Nat × Sym) := mkσG 27 c705 w697.S0

theorem k697_705 : edgeC g697_705 c697 c705 16 w697.S0 limF limF [] = true := by decide +kernel


theorem k705_84 : edgeC [] c705 c84 16 w705.S0 limF limF [] = true := by decide +kernel

@[expose] def g705_732 : List (Nat × Sym) := mkσG 27 c732 w705.S1

theorem k705_732 : edgeC g705_732 c705 c732 16 w705.S1 limF limF [] = true := by decide +kernel


theorem k732_751 : edgeC oddσ c732 c751' 16 w732.S3 limF limF alO = true := by decide +kernel


theorem k932_84 : edgeC [] c932 c84 16 w932.S0 limF limF [] = true := by decide +kernel

theorem k110 : edgeC [] c110 c111 16 (afterDiv 86 87 c110.S) limF limF [] = true := by decide +kernel

theorem k130 : edgeC [] c130 c131 16 (afterDiv 86 87 c130.S) limF limF [] = true := by decide +kernel

theorem kX : exitOk fsz c938.toCut w938.S0 (.var 16) limF = true := by decide +kernel

theorem learn23 : learnOk c23' (headW ++ (10, 0, 80) :: slotW) = true := by decide +kernel

theorem learn188 : learnOk c188' pairW = true := by decide +kernel

theorem learn751 : learnOk c751' oddW = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
