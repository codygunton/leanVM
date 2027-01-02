module

public import ProverAsm.Whir.Rec.Weights.DenseWalks
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Weights.DenseWalks
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The dense expansion of the queries: the walks over its loop (x86-64)

Directives 5199 to 5434 of the recursive prover, for a query `q`: the values of the normalized subspace polynomials at `q` (to 5287), the tensor of the low ones (to 5350), its copy into the query's column of `low` (to 5369), and the
tensor of the high ones behind the other queries' in `high` (to 5194).
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

def cutsE : List Nat := [5194, 5199, 5214, 5240, 5252, 5276, 5287, 5310, 5335, 5345, 5350, 5356, 5369, 5393, 5398, 5424, 5434, 8892, 8908, 8911, 8966, 9149]

/-- The field's constant in the frame, and its table at the region `r`. -/
def redW : List Write := [fw 48 (.lit 27), fw 56 (.lit 0)]
def tabW (r : Nat) : List Write := [⟨r, 0, 8, .lit 4709207666867968768⟩, ⟨r, 8, 8, .lit 11061596826530399192⟩]
def tabL (r : Nat) : List (Kraken.Label × Nat) := [(".LCPI660_1", r)]
def frA (os : List Nat) : List (Sym × Nat) := os.map fun o ↦ alignFactAt 0 (o + 8) 16

/-- A query starts (directive 5199): R15 its number, R12 its address. -/
def qaQ : Cut2 where
  i := 5199
  rs := [(17, 7832), (19, 8), (22, 8)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 18), (.r12, .var 19)]
  words := [fw 160 (.var 20), fw 248 (.var 21), fw 72 (.var 22), fw 120 (.var 24), fw 656 (.var 25), ⟨1, 0, 8, .var 23⟩]
  aliases := [(.var 19, 1, 0), (.var 22, 2, 0)]
  bounds := frA [48]

/-- The subspace polynomial `R14 + 1` at the query is next (directive 5214), from the one before, in RAX. -/
def qaP : Cut2 where
  i := 5214
  rs := [(17, 7832), (25, 8), (26, 8), (27, 16)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 18), (.rax, .var 19), (.r13, .var 20), (.rcx, .var 21), (.rbx, .var 22), (.rdx, .var 23)]
  words := [fw 128 (.var 24)] ++ redW ++ tabW 3
  labels := tabL 3
  aliases := [(wAt 24 18, 1, 0), (.bin .add .W64 (wAt 20 18) (.lit 8), 2, 0)]
  bounds := frA [48] ++ [alignFactAt 3 0 16]

/-- The values are normalized next (directive 5240). -/
def qaM : Cut2 where
  i := 5240
  rs := [(17, 7832), (23, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18), (.r13, .var 19), (.rcx, .var 20)]
  words := [fw 528 (.var 21), fw 520 (.var 22)] ++ redW ++ tabW 1
  labels := tabL 1
  bounds := frA [48] ++ [alignFactAt 1 0 16]

/-- Two values (directive 5252), from RAX on. -/
def qaMl : Cut2 where
  i := 5252
  rs := [(17, 7832), (23, 16), (24, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r13, .var 19), (.rcx, .var 20), (.rdx, .var 21)]
  words := [fw 528 (.var 22)] ++ redW
  vregs := [(.mm4, [.lit 4709207666867968768, .lit 11061596826530399192]), (.mm5, [.lit 27, .lit 0])]
  aliases := [(wAt 19 18, 1, 0), (wAt 20 18, 2, 0)]
  bounds := frA [48]

/-- The last value (directive 5276). -/
def qaMr : Cut2 where
  i := 5276
  rs := [(17, 7832), (23, 8), (24, 8), (25, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r13, .var 19), (.rcx, .var 20)]
  words := redW ++ tabW 3
  labels := tabL 3
  aliases := [(wAt 19 18, 1, 0), (wAt 20 18, 2, 0)]
  bounds := frA [48] ++ [alignFactAt 3 0 16]

/-- The low tensor starts (directive 5287): R13 the values, R12 the query's address. -/
def qaU : Cut2 where
  i := 5287
  rs := [(17, 7832), (22, 8)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 20), (.r12, .var 23)]
  words := [fw 552 (.var 18), fw 160 (.var 19), fw 288 (.var 21), fw 296 (.var 22)]
  aliases := [(.var 22, 1, 0)]
  ret := 5296

/-- The next factor of the low tensor (directive 5310): R13 its address, RBX the tensor's size. -/
def qaV : Cut2 where
  i := 5310
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 18), (.rbx, .var 19)]
  words := [⟨1, 0, 8, .var 20⟩]
  aliases := [(.var 18, 1, 0)]
  bounds := frA [96]

/-- The entry `R14` of the low tensor times the factor is pushed (directive 5335). -/
def qaW : Cut2 where
  i := 5335
  rs := [(17, 7832), (26, 8), (27, 8), (28, 16)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 18), (.rbx, .var 19), (.rbp, .var 20), (.rax, .var 21), (.r13, .var 24), (.r12, .var 25)]
  words := [fw 96 (.var 22), fw 104 (.lit 0), fw 288 (.var 23), fw 296 (.var 21)] ++ redW ++ tabW 3
  labels := tabL 3
  aliases := [(wAt 21 18, 1, 0), (wAt 21 19, 2, 0)]
  bounds := frA [16, 48, 96] ++ [alignFactAt 3 0 16]
  ret := 5344

/-- The low tensor is made (directive 5345). -/
def qaX : Cut2 where
  i := 5345
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18), (.r15, .var 20)]
  words := [fw 200 (.var 19), fw 296 (.var 21)]

/-- It is made of no factor (directive 5350). -/
def qaXo : Cut2 where
  i := 5350
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 19), (.r15, .var 20), (.rax, .var 21)]
  words := []

/-- The entry `RCX` of the low tensor is copied into the query's column (directive 5356). -/
def qaY : Cut2 where
  i := 5356
  rs := [(17, 7832), (25, 8), (26, 8)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 18), (.r15, .var 19), (.rax, .var 20), (.rbx, .var 21)]
  words := [fw 456 (.var 22), fw 272 (.var 23), fw 264 (.var 24), ⟨1, 0, 8, .var 27⟩]
  aliases := [(wAt 20 18, 1, 0), (.bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.var 19) (.bin .mul .W64 (.var 22) (.var 18))) (.lit 8)), 2, 0)]

/-- The high tensor starts (directive 5369). -/
def qaZ : Cut2 where
  i := 5369
  rs := [(17, 7832), (27, 8)]
  regs := [(.rsp, .ptr 0 8), (.r8, .var 18), (.r12, .var 19)]
  words := [fw 552 (.var 20), fw 160 (.var 21), fw 152 (.var 22), fw 136 (.var 23), fw 144 (.var 24), fw 72 (.var 25)]
  aliases := [(wAt 24 22, 1, 0)]
  ret := 5379

/-- The next factor of the high tensor (directive 5398). -/
def qaF : Cut2 where
  i := 5398
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 18), (.rbp, .var 19), (.r15, .var 20)]
  words := [⟨1, 0, 8, .var 21⟩]
  aliases := [(.var 18, 1, 0)]
  bounds := frA [96]

/-- The entry `R14` of the high tensor times the factor is pushed (directive 5424). -/
def qaG : Cut2 where
  i := 5424
  rs := [(17, 7832), (26, 8), (27, 8), (28, 16)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 18), (.rbx, .var 19), (.rbp, .var 20), (.rax, .var 21)]
  words := [fw 96 (.var 22), fw 104 (.lit 0), fw 136 (.var 23), fw 144 (.var 21)] ++ redW ++ tabW 3
  labels := tabL 3
  aliases := [(wAt 21 18, 1, 0), (wAt 21 19, 2, 0)]
  bounds := frA [16, 48, 96] ++ [alignFactAt 3 0 16]
  ret := 5433

/-- A factor is done (directive 5393). -/
def qaH : Cut2 where
  i := 5393
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 18), (.rbx, .var 19), (.r13, .var 20)]
  words := []

/-- A query is done (directive 5194). -/
def qaE : Cut2 where
  i := 5194
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 216 (.var 18), fw 200 (.var 19), fw 720 (.var 20)]

sym_walk qwQ := run code jtD cutsE qaQ.i qaQ.S
sym_walk qwP := run code jtD cutsE qaP.i qaP.S
sym_walk qwM := run code jtD cutsE qaM.i qaM.S
sym_walk qwMl := run code jtD cutsE qaMl.i qaMl.S
sym_walk qwMr := run code jtD cutsE qaMr.i qaMr.S
sym_walk qwU := run code jtD cutsE qaU.i qaU.S
sym_walk qwV := run code jtD cutsE qaV.i qaV.S
sym_walk qwW := run code jtD cutsE qaW.i qaW.S
sym_walk qwX := run code jtD cutsE qaX.i qaX.S
sym_walk qwXo := run code jtD cutsE qaXo.i qaXo.S
sym_walk qwY := run code jtD cutsE qaY.i qaY.S
sym_walk qwZ := run code jtD cutsE qaZ.i qaZ.S
sym_walk qwF := run code jtD cutsE qaF.i qaF.S
sym_walk qwG := run code jtD cutsE qaG.i qaG.S
sym_walk qwH := run code jtD cutsE qaH.i qaH.S
sym_walk qwE := run code jtD cutsE qaE.i qaE.S

end

end ProverAsm.Whir.Rec.Weights
