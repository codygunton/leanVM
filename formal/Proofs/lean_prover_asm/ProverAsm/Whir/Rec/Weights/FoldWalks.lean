module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The folded rows: the templates (x86-64)

The cuts of the stretch from the opened rows (directive 4367) to `AtFolded` (4641): the span's drop, the values' buffer, for each row a copy that is folded in place and freed, the weighted sum.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jt : List (Nat × Nat) := [(4394, 7621), (4399, 4410), (4408, 4414), (4409, 7623), (4417, 4557), (4428, 4449), (4448, 4557), (4454, 9144), (4467, 4474), (4468, 4429), (4473, 8987), (4478, 4469), (4497, 8992),
  (4551, 4495), (4555, 4474), (4556, 4429), (4566, 4632), (4630, 4574), (4631, 4637), (4640, 8899)]

def cuts : List Nat := [7621, 7623, 9144, 4390, 4429, 4449, 4474, 4495, 4557, 4574, 4637, 4641, 8899, 8987, 8992]

/-- The rows are opened (directive 4367): R15 a scratch place, R12 is 1. -/
def at0 : Cut2 where
  i := 4367
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .lit 1), (.r15, .ptr 0 3144)]
  words := [fw 400 (.lit 2), fw 432 (.lit 0)]
  ret := 4375

/-- The span is dropped (directive 4375): R14 the number of the opened scalars; the challenges' number, the queries' number. -/
def at1 : Cut2 where
  i := 4375
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .lit 1), (.r14, .var 18)]
  words := [fw 704 (.var 19), fw 1872 (.var 20)]

/-- The rows are counted (directive 4390): R11 their number, RDX the number of the folds. -/
def atN : Cut2 where
  i := 4390
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r11, .var 18)]
  words := [fw 1864 (.var 19), fw 536 (.lit 384307168202282325)]
  ret := 4404

/-- `__rust_alloc` returned the values' buffer (directive 4404). -/
def at2 : Cut2 where
  i := 4404
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r14, .lit 8)]
  words := [fw 40 (.var 19), fw 48 (.var 20), fw 16 (.var 20), fw 696 (.var 22)]

/-- The values' buffer was refused (directive 7623): R14 the alignment. -/
def atV : Cut2 where
  i := 7623
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit 8)]
  words := []
  ret := 7627

/-- A row's copy was refused (directive 9144). -/
def atC : Cut2 where
  i := 9144
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 9148

/-- A row starts (directive 4449): R13 its number, RBX its bytes. -/
def at3 : Cut2 where
  i := 4449
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18)]
  words := []
  ret := 4453

/-- `__rust_alloc` returned the row's copy (directive 4453). -/
def at4 : Cut2 where
  i := 4453
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 19), (.rbx, .var 20), (.r13, .var 21)]
  words := [fw 48 (.var 22), fw 224 (.var 23), ⟨1, 0, 8, .label "memcpy"⟩]
  labels := [("memcpy@GOTPCREL", 1)]
  ret := 4464

/-- The row is copied (directive 4464). -/
def at5 : Cut2 where
  i := 4464
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 128 (.var 18), fw 96 (.var 19), fw 16 (.var 20)]

/-- A fold starts (directive 4474): RDX the challenge, RSI the scalars left. -/
def at6 : Cut2 where
  i := 4474
  rs := [(17, 7832), (18, 24)]
  regs := [(.rsp, .ptr 0 8), (.rdx, .ptr 1 0), (.rsi, .var 19)]
  words := []

/-- A pair starts (directive 4495): R12 the copy, R9 the bytes folded; the pair in region 2, the folded scalar's place in region 3, for the first pair in region 2 too. -/
def at7 (x : Bool) : Cut2 where
  i := 4495
  rs := [(17, 7832), (18, 16), (19, 48)] ++ if x then [] else [(20, 24)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 21), (.r9, if x then .lit 0 else .var 22), (.r8, .var 23), (.rdx, .var 24), (.rax, .var 25), (.r14, .var 26), (.rcx, .var 27)]
  words := []
  vregs := [(.mm0, [.var 100, .var 101, .var 102, .var 103, .var 104, .var 105, .var 106, .var 107]), (.mm1, [.var 108, .var 109, .var 110, .var 111, .var 112, .var 113, .var 114, .var 115]), (.mm2, [.var 116, .var 117, .var 118, .var 119, .var 120, .var 121, .var 122, .var 123])]
  labels := [(".LCPI660_0", 1)]
  bounds := [alignFactAt 1 0 16]
  aliases := if x then [(.var 21, 2, 0)] else
    [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 2)), 2, 0), (.bin .add .W64 (.var 21) (.var 22), 3, 0)]

/-- A row is folded (directive 4429): its value is the copy's first scalar. -/
def at8 : Cut2 where
  i := 4429
  rs := [(17, 7832), (18, 8), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.r12, .ptr 2 0), (.r13, .var 20)]
  words := [⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  bounds := [alignFactAt 0 3144 16]
  ret := 4437

/-- The copy is freed (directive 4437): the value goes to its place, region 1. -/
def at9 : Cut2 where
  i := 4437
  rs := [(17, 7832), (18, 24)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 19), (.rbx, .var 20)]
  words := [fw 176 (.var 21), fw 40 (.var 22), fw 120 (.var 23)]
  bounds := [alignFactAt 0 3144 16]
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 19) (.bin .mul .W64 (.var 19) (.lit 2))) (.lit 8)), 1, 0)]

/-- All rows are folded (directive 4557), R11 their number. -/
def at10 : Cut2 where
  i := 4557
  rs := [(17, 7832), (18, 16)]
  regs := [(.rsp, .ptr 0 8), (.r11, .var 19)]
  words := [fw 2160 (.var 20), fw 2168 (.var 19), fw 656 (.var 22), fw 176 (.var 23)]
  labels := [(".LCPI660_0", 1)]
  bounds := [alignFactAt 1 0 16]

/-- A value is added (directive 4574): the value in region 1, its power of `λ` in region 2. -/
def at11 : Cut2 where
  i := 4574
  rs := [(17, 7832), (18, 24), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.r9, .var 20), (.rsi, .var 21), (.rax, .var 22), (.r11, .var 23)]
  words := [fw 40 (.var 21)]
  vregs := [(.mm8, [.var 100, .var 101, .var 102, .var 103, .var 104, .var 105, .var 106, .var 107]), (.mm9, [.var 108, .var 109, .var 110, .var 111, .var 112, .var 113, .var 114, .var 115])]
  aliases := [(.bin .add .W64 (.var 20) (.var 22), 1, 16), (.bin .add .W64 (.var 21) (.var 22), 2, 16)]

/-- The sum is there (directive 4637), R10 the rows of the opened commitment's codeword. -/
def at12 : Cut2 where
  i := 4637
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r10, .var 18)]
  words := []
  vregs := [(.mm9, [.var 100, .var 101, .var 102, .var 103, .var 104, .var 105, .var 106, .var 107])]
  bounds := [alignFactAt 0 2872 16]

sym_walk w0 := run code jt cuts at0.i at0.S
sym_walk w1 := run code jt cuts at1.i at1.S
sym_walk wN := run code jt cuts atN.i atN.S
sym_walk w2 := run code jt cuts at2.i at2.S
sym_walk w3 := run code jt cuts at3.i at3.S
sym_walk w4 := run code jt cuts at4.i at4.S
sym_walk wV := run code jt cuts atV.i atV.S
sym_walk wC := run code jt cuts atC.i atC.S
sym_walk w5 := run code jt cuts at5.i at5.S
sym_walk w6 := run code jt cuts at6.i at6.S
sym_walk w7t := run code jt cuts (at7 true).i (at7 true).S
sym_walk w7f := run code jt cuts (at7 false).i (at7 false).S
sym_walk w8 := run code jt cuts at8.i at8.S
sym_walk w9 := run code jt cuts at9.i at9.S
sym_walk w10 := run code jt cuts at10.i at10.S
sym_walk w11 := run code jt cuts at11.i at11.S
sym_walk w12 := run code jt cuts at12.i at12.S

/-! ## The ranges that the walks write -/

def lim0 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 3144, 3184)]
def lim1 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 56, 64), (0, 104, 112), (0, 176, 184), (0, 1512, 1520)]
def limN : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 48, 56), (0, 208, 216), (0, 1544, 1552)]
def lim2 : List (Nat × Nat × Nat) := [(0, 88, 96), (0, 128, 144), (0, 184, 192), (0, 200, 208)]
def limC : List (Nat × Nat × Nat) := [(0, 0, 8)]
def lim8 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 3144, 3168)]

theorem w_lims : writesWithin w0.S0 lim0 = true ∧ writesWithin w1.S0 lim1 = true ∧ writesWithin wN.S3 limN = true ∧ writesWithin w2.S1 lim2 = true ∧ writesWithin w3.S0 limC = true ∧
    writesWithin w4.S1 limC = true ∧ writesWithin w5.S0 [] = true ∧ writesWithin w6.S1 [] = true := by decide +kernel

theorem w7_lims : ([w7t.S1, w7t.S2].all fun S ↦ writesWithin S [(2, 0, 24)]) = true ∧ ([w7f.S1, w7f.S2].all fun S ↦ writesWithin S [(3, 0, 24)]) = true := by decide +kernel

theorem w8_lims : writesWithin w8.S0 lim8 = true ∧ writesWithin w9.S0 [(1, 0, 24)] = true ∧ writesWithin w10.S1 [(0, 48, 56)] = true ∧ writesWithin w11.S0 [] = true  ∧ writesWithin w12.S0 [(0, 2872, 2888)] = true := by decide +kernel

end

end ProverAsm.Whir.Rec.Weights
