module

public import ProverAsm.Whir.X64.PcsOpen.Cuts
public meta import ProverAsm.Whir.X64.PcsOpen.Cuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.PcsOpen

/-!
# `pcs::open`'s walks and their edges

A walk from each cut (`w42` from `c42`), and for each leaf that the proof uses the check that it is at the next cut:
`e47` is the edge to `c47`. The other leaves are on paths that no admissible input takes.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

/-- Register `r` in the state `S`. -/
abbrev rv (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- A callee's return slot. -/
abbrev dR : Nat × Nat × Nat := (0, 0, 8)

/-! ## The configuration -/

sym_walk w0 := run code (jumpTable code) cuts entry.i entry.S
sym_walk w42 := run code (jumpTable code) cuts c42.i c42.S
sym_walk w45 := run code (jumpTable code) cuts c45.i c45.S
sym_walk w47 := run code (jumpTable code) cuts c47.i c47.S
sym_walk w49 := run code (jumpTable code) cuts c49.i c49.S
sym_walk w59 := run code (jumpTable code) cuts c59.i c59.S
sym_walk w61 := run code (jumpTable code) cuts c61.i c61.S
sym_walk w73 := run code (jumpTable code) cuts (c73 (.lit 4) [.var 22]).i (c73 (.lit 4) [.var 22]).S
sym_walk w83 := run code (jumpTable code) cuts (c83 (.lit 4) [.lit 6]).i (c83 (.lit 4) [.lit 6]).S
sym_walk w112 := run code (jumpTable code) cuts (c112 (.lit 8) rates4).i (c112 (.lit 8) rates4).S

/-- The folds of the levels `1` to `4`. -/
def folds4 : List Sym := [.lit 6, .lit 4, .lit 4, .lit 4]

sym_walk w122 := run code (jumpTable code) cuts (c122 (.lit 8) folds4).i (c122 (.lit 8) folds4).S

def σ42 : List (Nat × Sym) :=
  [(21, .load 1 224 8), (22, .load 1 232 8), (30, rv w0.S5 .rcx), (31, rv w0.S5 .rax),
    (32, mkAdd64 (rv w0.S5 .rcx) (rv w0.S5 .rax))]

theorem e42 : edgeOk2 σ42 entry c42 6 w0.S5 [dF] = true := by decide +kernel

def σ45 : List (Nat × Sym) := [(23, .load 6 0 8), (24, .load 6 8 8)]

theorem e45 : edgeOk2 σ45 c42 c45 6 w42.S0 [dF] = true := by decide +kernel

theorem e47 : callOk2 [] [(.rax, 25)] [] c45 c47 6 w45.S0 [dR] [] [] = true := by decide +kernel

theorem e335 : edgeOk2 [] c47 (stopC 335 340 []) 1 w47.S0 [] = true := by decide +kernel

theorem e49 : edgeOk2 [] c47 c49 6 w47.S0 [] = true := by decide +kernel

theorem e59 : callOk2 [] [(.rax, 26)] [] c49 c59 7 w49.S0 [dF, (6, 0, 8)] [] [] = true := by decide +kernel

theorem e341 : edgeOk2 [] c59 (stopC 341 345 []) 1 w59.S0 [] = true := by decide +kernel

theorem e61 : edgeOk2 [] c59 c61 7 w59.S0 [] = true := by decide +kernel

/-- The ghosts at the first call of `grow_one`: the full block. -/
def σ72 : List (Nat × Sym) := [(27, .ptr 7 0)]

theorem e72 : edgeOk2 σ72 c61 d72 7 w61.S0 [dF, (7, 0, 8)] = true := by decide +kernel

theorem e73 : callOk2 [] [] [(0, 88, 29), (0, 96, 28)] d72 b73 7 d72.S [] [(0, 88, 104)] [] = true := by decide +kernel

theorem f73 : edgeOk2 [] b73 n73 7 b73.S [] = true := by decide +kernel

def σ82 : List (Nat × Sym) := [(35, mkAdd64 (.var 22) (.lit 3)), (31, .ptr 6 0)]

theorem e82 : edgeOk2 σ82 (c73 (.lit 4) [.var 22]) d82 7 w73.S0 [dF, (7, 0, 32)] = true := by decide +kernel

theorem e83 : callOk2 [] [] [(0, 24, 29), (0, 32, 30)] d82 b83 7 d82.S [] [(0, 24, 40)] [] = true := by decide +kernel

theorem f83 : edgeOk2 [] b83 n83 7 b83.S [] = true := by decide +kernel

/-- The ghosts at the ladder's end: `n` levels, capacities `c`. -/
def σ123 (n c : Nat) : List (Nat × Sym) :=
  [(40, .ptr 6 0), (41, .ptr 7 0), (42, .lit n), (43, .lit c), (44, .lit c)]

theorem e123a : edgeOk2 (σ123 3 4) (c83 (.lit 4) [.lit 6]) c123 6 w83.S0 [dF, (6, 0, 32), (7, 0, 32)] = true := by
  decide +kernel

theorem e123b : edgeOk2 (σ123 4 4) (c83 (.lit 4) [.lit 6]) c123 6 w83.S1 [dF, (6, 0, 32), (7, 0, 32)] = true := by
  decide +kernel

def σ111 : List (Nat × Sym) :=
  [(33, rv w83.S2 .rbx), (34, rv w83.S2 .r13), (36, rv w83.S1 .r13), (39, .ptr 6 0)]

theorem e111 : edgeOk2 σ111 (c83 (.lit 4) [.lit 6]) d111 7 w83.S2 [dF, (6, 0, 32), (7, 0, 32)] = true := by
  decide +kernel

theorem e112 : callOk2 [] [] [(0, 88, 31), (0, 96, 32)] d111 b112 7 d111.S [] [(0, 88, 104)] [] = true := by
  decide +kernel

theorem f112 : edgeOk2 [] b112 n112 7 b112.S [] = true := by decide +kernel

def σ121 : List (Nat × Sym) := [(37, rv w112.S0 .rax), (31, .ptr 6 0)]

theorem e121 : edgeOk2 σ121 (c112 (.lit 8) rates4) d121 7 w112.S0 [dF, (7, 0, 64)] = true := by decide +kernel

theorem e122 : callOk2 [] [] [(0, 24, 39), (0, 32, 38)] d121 b122 7 d121.S [] [(0, 24, 40)] [] = true := by
  decide +kernel

theorem f122 : edgeOk2 [] b122 n122 7 b122.S [] = true := by decide +kernel

theorem e123c : edgeOk2 (σ123 5 8) (c122 (.lit 8) folds4) c123 6 w122.S0 [dF, (6, 0, 64), (7, 0, 64)] = true := by
  decide +kernel

theorem e123d : edgeOk2 (σ123 6 8) (c122 (.lit 8) folds4) c123 6 w122.S1 [dF, (6, 0, 64), (7, 0, 64)] = true := by
  decide +kernel

/-! ## The claims -/

sym_walk w123 := run code (jumpTable code) cuts c123.i c123.S
sym_walk w169 := run code (jumpTable code) cuts c169.i c169.S
sym_walk w198 := run code (jumpTable code) cuts c198.i c198.S
sym_walk w209 := run code (jumpTable code) cuts c209.i c209.S
sym_walk w216 := run code (jumpTable code) cuts c216.i c216.S
sym_walk w221 := run code (jumpTable code) cuts c221.i c221.S
sym_walk w229 := run code (jumpTable code) cuts c229.i c229.S
sym_walk w239 := run code (jumpTable code) cuts c239.i c239.S

def σ169 : List (Nat × Sym) :=
  [(46, rv w123.S2 .r15), (61, rv w123.S2 .rbx), (47, .load 1 168 8), (48, .load 1 176 8), (49, .load 1 184 8),
    (50, .load 1 192 8)]

theorem e169 : callOk2 σ169 [(.rax, 45)] [] c123 c169 6 w123.S2 [dF] [] [] = true := by decide +kernel

/-- RBX, the size that `raw_vec::handle_error` reports. -/
abbrev rbxR (j : Nat) : List (Reg64 × Sym) := [(.rbx, .var j)]

/-- The call of `raw_vec::handle_error` with a capacity overflow. -/
theorem e156 : edgeOk2 [] c123 (stopC 156 160 []) 1 w123.S3 [dF] = true := by decide +kernel

theorem e371 : edgeOk2 [] c169 (stopC 371 160 (rbxR 61)) 1 w169.S0 [] = true := by decide +kernel

theorem e221a : edgeOk2 [] c169 c221 6 w169.S1 [dF] = true := by decide +kernel

def σ198a : List (Nat × Sym) := [(51, .lit 32), (52, .lit 0), (53, .var 2), (54, .var 45)]

theorem e198a : edgeOk2 σ198a c169 c198 6 w169.S2 [dF] = true := by decide +kernel

/-- The next claim's ghosts. -/
def σ198 : List (Nat × Sym) :=
  [(51, mkAdd64 (.var 51) (.lit 56)), (52, mkAdd64 (.var 52) (.lit 1)), (53, mkAdd64 (.var 53) (.lit 56)),
    (54, mkAdd64 (.var 54) (.lit 56))]

theorem e221b : edgeOk2 [] c198 c221 6 w198.S0 [dF, (7, 0, 56)] = true := by decide +kernel

theorem e198b : edgeOk2 σ198 c198 c198 6 w198.S0 [dF, (7, 0, 56)] = true := by decide +kernel

def σ209 : List (Nat × Sym) :=
  [(56, rv w198.S1 .rbx), (57, .load 6 8 8), (58, .load 6 16 8), (59, .load 6 24 8)]

theorem e209 : callOk2 σ209 [(.rax, 55)] [] c198 c209 8 w198.S1 [dF] [] [] = true := by decide +kernel

theorem e378 : edgeOk2 [] c209 (stopC 378 382 (rbxR 56)) 1 w209.S0 [] = true := by decide +kernel

theorem e216 : callOk2 [] [] [] c209 c216 8 w209.S1 [dR] [] [] = true := by decide +kernel

theorem e221c : edgeOk2 [] c216 c221 6 w216.S0 [dF, (7, 0, 56)] = true := by decide +kernel

theorem e198c : edgeOk2 σ198 c216 c198 6 w216.S0 [dF, (7, 0, 56)] = true := by decide +kernel

def σ229 : List (Nat × Sym) := [(61, rv w221.S1 .rbx)]

theorem e229 : callOk2 σ229 [(.rax, 60)] [] c221 c229 6 w221.S1 [dR] [] [] = true := by decide +kernel

theorem e376 : edgeOk2 [] c229 (stopC 376 382 (rbxR 61)) 1 w229.S0 [] = true := by decide +kernel

def σ239 : List (Nat × Sym) := [(62, mkAdd64 (.var 45) (mkBin .mul .W64 (.var 8) (.lit 56)))]

theorem e239 : callOk2 σ239 [] [] c229 c239 6 w229.S1 [dR] [] [] = true := by decide +kernel

def σ266 : List (Nat × Sym) := [(63, .ptr 0 (-16))]

theorem e266 : callOk2 σ266 [] [] c239 c266 6 w239.S1 [dF, (6, 0, 56)] [] [] = true := by decide +kernel

/-! ## The opening and the return -/

sym_walk w266 := run code (jumpTable code) cuts c266.i c266.S
sym_walk w278 := run code (jumpTable code) cuts c278.i c278.S
sym_walk w290 := run code (jumpTable code) cuts c290.i c290.S
sym_walk w295 := run code (jumpTable code) cuts c295.i c295.S
sym_walk w296 := run code (jumpTable code) cuts c296.i c296.S
sym_walk w301 := run code (jumpTable code) cuts (cEnd 301 306).i (cEnd 301 306).S
sym_walk w306 := run code (jumpTable code) cuts (cEnd 306 311).i (cEnd 306 311).S
sym_walk w311 := run code (jumpTable code) cuts (cEnd 311 0).i (cEnd 311 0).S

theorem e278 : callOk2 [] [(.rax, 70)] [] c266 c278 6 w266.S0 [dR, (6, 0, 16)] [] [] = true := by decide +kernel

def σ290a : List (Nat × Sym) := [(71, rv w278.S1 .r12), (72, .var 46), (73, rv w278.S1 .rbx), (74, .var 45)]

theorem e290a : edgeOk2 σ290a c278 c290 6 w278.S1 [] = true := by decide +kernel

/-- The next claim's ghosts. -/
def σ290 : List (Nat × Sym) :=
  [(71, mkAdd64 (.var 71) (.lit 56)), (72, rv w290.S0 .r15), (74, mkAdd64 (.var 74) (.lit 56))]

theorem e290b : edgeOk2 σ290 c290 c290 6 w290.S0 [] = true := by decide +kernel

theorem e296b : edgeOk2 [] c290 c296 6 w290.S0 [] = true := by decide +kernel

theorem e295 : callOk2 [] [] [] c290 c295 6 w290.S1 [dR] [] [] = true := by decide +kernel

theorem e290c : edgeOk2 σ290 c295 c290 6 w295.S0 [] = true := by decide +kernel

theorem e296c : edgeOk2 [] c295 c296 6 w295.S0 [] = true := by decide +kernel

theorem e301 : callOk2 [] [] [] c296 (cEnd 301 306) 6 w296.S1 [dR] [] [] = true := by decide +kernel

theorem e306 : callOk2 [] [] [] (cEnd 301 306) (cEnd 306 311) 6 w301.S1 [dR] [] [] = true := by decide +kernel

theorem e311 : callOk2 [] [] [] (cEnd 306 311) (cEnd 311 0) 6 w306.S1 [dR] [] [] = true := by decide +kernel

theorem eExit : exitOk 336 (cEnd 311 0).toCut w311.S0 (.var 16) [] = true := by decide +kernel

/-! ## The stops -/

sym_walk w335 := run code (jumpTable code) cuts (stopC 335 340 []).i (stopC 335 340 []).S
sym_walk w341 := run code (jumpTable code) cuts (stopC 341 345 []).i (stopC 341 345 []).S
sym_walk w371 := run code (jumpTable code) cuts (stopC 371 160 (rbxR 61)).i (stopC 371 160 (rbxR 61)).S
sym_walk w376 := run code (jumpTable code) (cuts.filter (· != 378)) (stopC 376 382 (rbxR 61)).i (stopC 376 382 (rbxR 61)).S
sym_walk w378 := run code (jumpTable code) cuts (stopC 378 382 (rbxR 56)).i (stopC 378 382 (rbxR 56)).S
sym_walk w156 := run code (jumpTable code) cuts (stopC 156 160 []).i (stopC 156 160 []).S

end

end ProverAsm.Whir.X64.PcsOpen
