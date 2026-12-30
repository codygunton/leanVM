module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts1
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Div
public meta import ProverX64V3Clmul.KeccakGkr.RowsSums.Cuts1
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1

/-!
# `Closure1`'s control flow: its walks and their edges (x86-64)

The walks from every cut but those inside a pair's and a single row's code, and the edges between them: `g…` the next cut's ghosts, `k…` the edge.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1
open ProverAsm.Commit.X64.RunLayers (learnOk)

set_option Elab.async false

sym_walk wE := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts entry.i entry.S
sym_walk w14 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c14.i c14.S
sym_walk w23 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c23.i c23.S
sym_walk w45 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c45.i c45.S
sym_walk w78 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c78.i c78.S
sym_walk w89 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c89.i c89.S
sym_walk w103 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c103.i c103.S
sym_walk w124 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c124.i c124.S
sym_walk w150 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c150.i c150.S
sym_walk w774 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c774.i c774.S
sym_walk w780 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c780.i c780.S
sym_walk w806 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c806.i c806.S
sym_walk w1028 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c1028.i c1028.S
sym_walk w1035 := run OpenRowsAndSumsClosure1.code (jumpTable OpenRowsAndSumsClosure1.code) cuts c1035.i c1035.S

/-! ## The edges' ghosts and checks -/

public section

/-- The addresses of a pair's elements and rows, and of a single row's. -/
def pairσ : List (Nat × Sym) := [(70, ad (ad (.var 45) (ml (.var 66) 2)) (.lit (2 ^ 64 - 376))), (71, .var 67)]

def oddσ : List (Nat × Sym) := [(70, ad (.var 77) (.var 45)), (71, .var 79)]

/-- The slot's, the header's and the challenge's addresses. -/
def slotσ : List (Nat × Sym) :=
  [(26, ad (.var 31) (.bin .shl .W64 (.var 38) (.lit 7))), (40, ad (.var 53) (.lit 8)), (41, .var 81)]


theorem k14_23 : edgeC slotσ c14 c23' 10 w14.S0 limF limF c23'.aliases = true := by decide +kernel

@[expose] def g23_45e : List (Nat × Sym) := mkσG 27 c45 w23.S0

theorem k23_45e : edgeC g23_45e c23 c45 13 w23.S0 [(0, 0, 496), (10, 0, 104)] limF [(.var 39, 10, 0), (.var 29, 10, 8)] = true := by decide +kernel

@[expose] def g23_45f : List (Nat × Sym) := mkσG 27 c45 w23.S1

theorem k23_45f : edgeC g23_45f c23 c45 13 w23.S1 [(0, 0, 496), (10, 0, 104)] limF [(.var 39, 10, 0), (.var 29, 10, 8)] = true := by decide +kernel

@[expose] def g45_89 : List (Nat × Sym) := mkσG 27 c89 w45.S0

theorem k45_89 : edgeC g45_89 c45 c89 13 w45.S0 limF limF [] = true := by decide +kernel


theorem k78_1035 : edgeC [] c78 c1035 13 w78.S0 limF limF [] = true := by decide +kernel

@[expose] def g78_89 : List (Nat × Sym) := mkσG 27 c89 w78.S0

theorem k78_89 : edgeC g78_89 c78 c89 13 w78.S0 limF limF [] = true := by decide +kernel


theorem k89_123 : edgeC [] c89 c123 13 w89.S0 limF limF [] = true := by decide +kernel


theorem k89_102 : edgeC [] c89 c102 13 w89.S1 limF limF [] = true := by decide +kernel

@[expose] def g103_780 : List (Nat × Sym) := mkσG 27 c780 w103.S1

theorem k103_780 : edgeC g103_780 c103 c780 13 w103.S1 limF limF [] = true := by decide +kernel

@[expose] def g103_150 : List (Nat × Sym) := mkσG 27 c150 w103.S2

theorem k103_150 : edgeC g103_150 c103 c150 13 w103.S2 limF limF [] = true := by decide +kernel

@[expose] def g124_780 : List (Nat × Sym) := mkσG 27 c780 w124.S0

theorem k124_780 : edgeC g124_780 c124 c780 13 w124.S0 limF limF [] = true := by decide +kernel

@[expose] def g124_150 : List (Nat × Sym) := mkσG 27 c150 w124.S1

theorem k124_150 : edgeC g124_150 c124 c150 13 w124.S1 limF limF [] = true := by decide +kernel


theorem k150_164 : edgeC pairσ c150 c164' 13 w150.S3 limF limF alP = true := by decide +kernel

@[expose] def g774_150 : List (Nat × Sym) := mkσG 27 c150 w774.S0

theorem k774_150 : edgeC g774_150 c774 c150 13 w774.S0 limF limF [] = true := by decide +kernel

@[expose] def g774_780 : List (Nat × Sym) := mkσG 27 c780 w774.S0

theorem k774_780 : edgeC g774_780 c774 c780 13 w774.S0 limF limF [] = true := by decide +kernel


theorem k780_78 : edgeC [] c780 c78 13 w780.S0 limF limF [] = true := by decide +kernel

@[expose] def g780_806 : List (Nat × Sym) := mkσG 27 c806 w780.S1

theorem k780_806 : edgeC g780_806 c780 c806 13 w780.S1 limF limF [] = true := by decide +kernel


theorem k806_813 : edgeC oddσ c806 c813' 13 w806.S1 limF limF alO = true := by decide +kernel


theorem k1028_78 : edgeC [] c1028 c78 13 w1028.S0 limF limF [] = true := by decide +kernel

theorem k102 : edgeC [] c102 c103 13 (afterDiv 86 87 c102.S) limF limF [] = true := by decide +kernel

theorem k123 : edgeC [] c123 c124 13 (afterDiv 86 87 c123.S) limF limF [] = true := by decide +kernel

theorem kX : exitOk fsz c1035.toCut w1035.S0 (.var 16) limF = true := by decide +kernel

theorem learn23 : learnOk c23' (headW ++ (10, 0, 80) :: slotW) = true := by decide +kernel

theorem learn164 : learnOk c164' (pairW 4) = true := by decide +kernel

theorem learn813 : learnOk c813' (pairW 2) = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
