module

public import ProverAsm.Whir.Rec.Weights.FoldWalks
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The dense expansion of the queries: the walks of its setup (x86-64)

From the choice of the arm (directive 4697) the code calls `eval_sk_at_vks`, inverts each of its values (to directive 4743), and makes four buffers: `low` and `sks`, zeroed, `high` and `tensor`, empty.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way, to the end of the tensors. -/
def jtD : List (Nat × Nat) := [(4708, 8980), (4711, 4739), (4718, 9390), (4721, 4729), (4728, 4735), (4732, 4722), (4734, 4724), (4738, 4743), (4764, 7796), (4768, 4783), (4776, 4786), (4777, 7798), (4782, 4870), (4788, 4797),
(4813, 7932), (4816, 5067), (4822, 5070), (4823, 7934), (5082, 8322), (5084, 5131), (5093, 5135), (5094, 8324), (5137, 5146), (5145, 5150), (5149, 5153), (5162, 8360), (5168, 8362), (5176, 5434),
(5193, 5199), (5198, 5434), (5208, 5287), (5212, 5240), (5216, 8911), (5239, 5214), (5242, 5287), (5244, 5247), (5246, 5276), (5273, 5252), (5275, 5287), (5291, 8892), (5293, 5296), (5301, 5350),
(5306, 5310), (5309, 5345), (5316, 5335), (5334, 5307), (5337, 8908), (5341, 5319), (5344, 5317), (5349, 5352), (5362, 9149), (5368, 5356), (5372, 8966), (5376, 5379), (5386, 5194), (5390, 5398),
(5397, 5194), (5400, 5391), (5405, 5424), (5423, 5393), (5426, 8908), (5430, 5408), (5433, 5406), (5445, 8438), (5447, 5888), (5455, 8440), (5458, 5890), (5459, 8440)]

def cutsD : List Nat := [4724, 4729, 4739, 4743, 4783, 4797, 5067, 5070, 5131, 5135, 5146, 5153, 5199, 5434, 7796, 7798, 7932, 7934, 8322, 8324, 8360, 8362, 8980, 9390]

/-- The address of word `i` from `b`. -/
def wAt (b i : Nat) : Sym := .bin .add .W64 (.var b) (.bin .mul .W64 (.var i) (.lit 8))

/-- The dense arm starts (directive 4697): RDI the result's place, RSI the number of variables. -/
def atS : Cut2 where
  i := 4697
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 0 344), (.rsi, .var 18)]
  words := []
  ret := 4699

/-- `eval_sk_at_vks` returned (directive 4699): R14 the number of the powers of `λ`; the values' buffer and their number, the number of variables, the queries' number. -/
def atT : Cut2 where
  i := 4699
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 22)]
  words := [fw 344 (.var 19), fw 352 (.var 20), fw 160 (.var 21), fw 168 (.var 22)]
  ret := 4716

/-- `__rust_alloc` returned the inverses' buffer (directive 4716). -/
def atA : Cut2 where
  i := 4716
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18)]
  words := [fw 128 (.var 19)]

/-- It was refused (directive 9390). -/
def atAx : Cut2 where
  i := 9390
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 9394

/-- A value is inverted next (directive 4729): RBX its number, R13 the values' number, R14 their buffer, R15 the inverses'. -/
def atI : Cut2 where
  i := 4729
  rs := [(17, 7832), (23, 8), (25, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18), (.r13, .var 21), (.r14, .var 20), (.r15, .var 22)]
  words := [fw 600 (.var 24)]
  aliases := [(wAt 20 18, 1, 0), (wAt 22 18, 2, 0)]
  ret := 4734

/-- `F64::inv` returned (directive 4734). -/
def atK : Cut2 where
  i := 4734
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []

/-- The inverse is in RAX (directive 4724). -/
def atJ : Cut2 where
  i := 4724
  rs := [(17, 7832), (25, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 19), (.rbx, .var 18), (.r13, .var 21), (.r14, .var 20), (.r15, .var 22)]
  words := [fw 600 (.var 24)]
  aliases := [(wAt 22 18, 1, 0)]

sym_walk wS := run code jtD cutsD atS.i atS.S
sym_walk wT := run code jtD cutsD atT.i atT.S
sym_walk wA := run code jtD cutsD atA.i atA.S
sym_walk wAx := run code jtD cutsD atAx.i atAx.S
sym_walk wI := run code jtD cutsD atI.i atI.S
sym_walk wK := run code jtD cutsD atK.i atK.S
sym_walk wJ := run code jtD cutsD atJ.i atJ.S

end

end ProverAsm.Whir.Rec.Weights
