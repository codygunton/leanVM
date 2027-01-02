module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundCuts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Kit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer

/-!
# The position rounds of `prove_layer`: the walks and the edges of a round outside its two loops (x86-64)
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr
open ProverAsm.Commit.X64.RunLayers (learnOk)
open Pair (c8408 c9020)
open Fold (c9096 c9302)

set_option Elab.async false

sym_walk_shared w8373 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8373.i c8373.S
sym_walk_shared w8380 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8380W.i c8380W.S
sym_walk_shared w8389 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c8389.i c8389.S
sym_walk_shared w9020 := run ProverProveLayer.code ProverProveLayer.jumpTargets [] c9020.i c9020.S
sym_walk_shared w9034 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9034.i c9034.S
sym_walk_shared w9037 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9037.i c9037.S
sym_walk_shared w9040 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9040W.i c9040W.S
sym_walk_shared w9059 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9059W.i c9059W.S
sym_walk_shared w9082 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9082.i c9082.S
sym_walk_shared w9302 := run ProverProveLayer.code ProverProveLayer.jumpTargets [8373, 9317] c9302W.i c9302W.S
sym_walk_shared w9316 := run ProverProveLayer.code ProverProveLayer.jumpTargets cuts c9316.i c9316.S

public section

@[expose] section

/-- The ghosts of a place, from those before it. -/
def σ8380W : List (Nat × Sym) := [(71, .bin .add .W64 (.var 54) (.bin .shl .W64 (.bin .add .W64 (.var 61) (.bin .mul .W64 (.var 61) (.lit 2))) (.lit 5)))]

def σ8389 : List (Nat × Sym) := [(61, .bin .add .W64 (.var 61) (.lit 1))]

def halfS : Sym := .bin .shr .W64 (.var 61) (.lit 1)

def σ8408 : List (Nat × Sym) :=
  [(55, .lit 0), (56, .bin .add .W64 (.bin .shl .W64 halfS (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 halfS (.lit 6)) (.lit 2))), (57, halfS)] ++ (List.range 12).map fun i ↦ (160 + i, .lit 0)

def σ9040 : List (Nat × Sym) := [(19, .label "free@GOTPCREL")]

def σ9059 : List (Nat × Sym) :=
  [(72, .bin .add .W64 (.var 41) (.bin .mul .W64 (.bin .add .W64 (.var 42) (.bin .mul .W64 (.var 42) (.lit 2))) (.lit 8))), (19, .label "malloc@GOTPCREL")]

def σ9082 : List (Nat × Sym) :=
  [(42, .bin .add .W64 (.var 42) (.lit 1)), (59, .bin .add .W64 (.bin .shl .W64 (.var 57) (.lit 5)) (.bin .mul .W64 (.bin .shl .W64 (.var 57) (.lit 5)) (.lit 2)))]

def σ9096 : List (Nat × Sym) := [(55, .lit 0)]

def σ8373 : List (Nat × Sym) := [(39, .var 57), (54, .var 60), (61, .var 57), (58, .bin .add .W64 (.var 58) (.lit 1))]

/-- The ranges that a leaf writes. -/
def l8373 : List (Nat × Nat × Nat) := [(0, 8, 16), (0, 1408, 1416)]
def l8380 : List (Nat × Nat × Nat) := [(0, 1280, 1288), (1, 0, 96)]
def l8389 : List (Nat × Nat × Nat) := [(0, 168, 176), (0, 448, 456), (0, 256, 264)]
def l9020 : List (Nat × Nat × Nat) := [(0, 8, 16), (0, 11472, 11568)]
def l9040 : List (Nat × Nat × Nat) := [(0, 8, 16), (1, 0, 8)]
def l9059 : List (Nat × Nat × Nat) := [(0, 8, 16), (0, 1344, 1352), (1, 0, 24)]
def l9082 : List (Nat × Nat × Nat) := [(0, 176, 184)]
def l9316 : List (Nat × Nat × Nat) := [(0, 1264, 1288)]
def lC : List (Nat × Nat × Nat) := [(0, 8, 16)]

end

theorem k8389 : edgeT [] c8373 c8389 1 w8373.S0 l8373 [] [] = true := by decide +kernel

theorem b8380 : backT [] [] c8373 c8380 w8373.S1 l8373 [(0, 16), (1264, 1280)] = true := by decide +kernel

theorem k8380W : learnOk c8380 [(0, 1264, 39), (0, 1272, 54)] = true ∧ edgeT σ8380W c8380L c8380W 1 c8380L.S [] c8380W.aliases [] = true := by decide +kernel

theorem k8389' : edgeT σ8389 c8380W c8389 1 w8380.S0 l8380 [] [] = true := by decide +kernel

theorem k8408 : edgeT σ8408 c8389 c8408 1 w8389.S1 l8389 [] [] = true := by decide +kernel

theorem b9034 : backT [] [] c9020 c9034 w9020.S0 l9020 [(0, 16)] = true := by decide +kernel

theorem b9037 : backT [] [] c9034 c9037 w9034.S0 lC [(0, 16)] = true := by decide +kernel

theorem b9040 : backT [] [] c9037 c9040 w9037.S0 lC [(0, 16)] = true := by decide +kernel

theorem k9040 : edgeT σ9040 c9040 c9040R 1 c9040.S [] c9040R.aliases [] = true := by decide +kernel

theorem b9059 : backT [] [] c9040W c9059 w9040.S0 l9040 [(0, 16), (1776, 1800)] [(1, 0, 8)] = true := by decide +kernel

theorem k9059 : learnOk c9059 chalW = true ∧ edgeT σ9059 c9059L c9059R 1 c9059L.S [] c9059R.aliases [] = true := by decide +kernel

theorem b9082 : backT σ9082 [(.rax, 60)] c9059W c9082 w9059.S1 l9059 [(0, 16)] = true := by decide +kernel

theorem k9096 : edgeT σ9096 c9082 c9096 1 w9082.S1 l9082 [] [] = true := by decide +kernel

theorem k9302 : edgeT σ9040 c9302 c9302R 1 c9302.S [] c9302R.aliases [] = true := by decide +kernel

theorem b9316 : backT [] [] c9302W c9316 w9302.S1 lC [(0, 16)] = true := by decide +kernel

theorem k8373 : edgeT σ8373 c9316 c8373 1 w9316.S0 l9316 [] [] = true := by decide +kernel

theorem k9317 : edgeT σ8373 c9316 c9317 1 w9316.S0 l9316 [] [] = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round
