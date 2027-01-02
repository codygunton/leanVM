module

public import ProverAsm.Whir.Rec.Weights.GlueWalks
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import ProverAsm.Whir.Rec.Commit.Walks5
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The sparse arm's plan: the templates of its loops (x86-64)

Directives 5531 to 5887: for each replica a copy of its windows' marks, for each layer the blocks that hold a mark, with their twiddles. The two `Vec`s of the plan are at `256(%rsp)` and `136(%rsp)`.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps. -/
def jtO : List (Nat × Nat) := [(5530, 6712), (5542, 8386), (5544, 8386), (5546, 9126), (5561, 5577), (5576, 5526), (5588, 5879), (5673, 5691), (5690, 5879), (5698, 8382), (5700, 8382), (5704, 5713), (5708, 5721), (5711, 5706), (5712, 5686),
  (5720, 5686), (5731, 5743), (5734, 9248), (5742, 5859), (5864, 5674), (5868, 5674), (5883, 5562), (5887, 5562)]

def cutsO : List Nat := [5531, 5562, 5577, 5674, 5686, 5691, 5706, 5721, 5743, 5859, 5879, 6712, 8382, 8386, 9126, 9248]

/-- A replica starts (directive 5531): 18 the replica, 19 the rows, 20 the windows, 21 the windows' marks, 22 the live rows. Region 1 the GOT slot of `memcpy`. -/
def qA : Cut2 where
  i := 5531
  rs := [(17, 7832), (23, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 864 (.var 18), fw 456 (.var 19), fw 392 (.var 20), fw 40 (.var 19), fw 384 (.var 21), fw 96 (.var 22), ⟨1, 0, 8, .label "memcpy"⟩]
  labels := [("memcpy@GOTPCREL", 1)]
  ret := 5553

/-- The marks are copied (directive 5553). -/
def qB : Cut2 where
  i := 5553
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1904 (.lit 10)]

/-- A layer starts (directive 5577): 18 the layer, 19 the rows, 20 the steps of a replica, 21 the replica, 22 the live rows, 23 the byte tables. -/
def qC : Cut2 where
  i := 5577
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rdx, .var 18), (.rcx, .bin .add .W64 (.lit 10) (.var 18))]
  words := [fw 456 (.var 19), fw 360 (.var 20), fw 864 (.var 21), fw 96 (.var 22), fw 1904 (.lit 10), fw 2472 (.var 23)]

/-- A block (directive 5691): 18 the block, 19 the rows of a block, 20 its first live row, 21 the live rows, 22 the rows.  -/
def qD : Cut2 where
  i := 5691
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 18), (.rbx, .var 19), (.rbp, .var 20)]
  words := [fw 40 (.var 22), fw 96 (.var 21)]
  ret := 5719

/-- A row of a short block (directive 5706): 18 the row in the block, 19 the rows of a block, 20 the block's first live row, 21 the mark. -/
def qS : Cut2 where
  i := 5706
  rs := [(17, 7832), (22, 1)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.rbx, .var 19), (.rbp, .var 20)]
  words := [⟨1, 0, 1, .var 21⟩]
  aliases := [(.bin .add .W64 (.var 20) (.var 18), 1, 0)]

/-- `memchr_aligned` returned (directive 5719). -/
def qM : Cut2 where
  i := 5719
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18)]
  words := []

/-- A block with a live row (directive 5721). Region 1 the GOT slot of `memset`. -/
def qF : Cut2 where
  i := 5721
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨1, 0, 8, .label "memset"⟩]
  labels := [("memset@GOTPCREL", 1)]
  ret := 5727

/-- `memset` returned (directive 5727): 18 the twiddle of the replica's first block, 19 the block, 20 the layer with the window's, 21 the domain's logarithm, 22 the layer's byte tables. -/
def qG0 : Cut2 where
  i := 5727
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 128 (.var 18), fw 16 (.var 19), fw 216 (.var 20), fw 248 (.var 21), fw 656 (.var 22)]

/-- There may be no room for a pair (directive 5859): 18 the twiddle, 19 the number of the blocks, 20 the pairs, 21 their capacity. -/
def qH : Cut2 where
  i := 5859
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 18), (.r14, .var 19)]
  words := [fw 272 (.var 20), fw 256 (.var 21)]
  ret := 5868

/-- There is room for a pair (directive 5674, or 5868 after the `Vec` has grown): 18 the twiddle, 19 the number of the blocks, 20 the pairs, 21 their place, 22 the block. Region 1 is the new pair. -/
def qP (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7832), (23, 16)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 18), (.r13, .var 19), (.r14, .var 20)]
  words := [fw 264 (.var 21), fw 16 (.var 22)]
  aliases := [(.bin .add .W64 (.var 21) (.bin .shl .W64 (.var 20) (.lit 4)), 1, 0)]

/-- A block is done (directive 5686): 18 the block after it, 19 the number of the blocks, 20 the rows of a block, 21 the block's first live row. -/
def qN : Cut2 where
  i := 5686
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.rbp, .var 21), (.r14, .var 19)]
  words := [fw 48 (.var 18)]

/-- The blocks of a layer are done (directive 5879): 18 the pairs, 19 the ends, 20 their capacity. -/
def qK : Cut2 where
  i := 5879
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 272 (.var 18), fw 152 (.var 19), fw 136 (.var 20)]
  ret := 5887

/-- There is room for an end (directive 5562, or 5887 after the `Vec` has grown): 18 the pairs, 19 the ends, 20 their place, 21 the next layer, 22 the steps of a replica, 23 the next replica, 24 their number, 25 the layer with the window's. Region 1 is the new end. -/
def qE (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7832), (26, 8)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 18), (.rbx, .var 19)]
  words := [fw 144 (.var 20), fw 872 (.var 21), fw 360 (.var 22), fw 2448 (.var 23), fw 2456 (.var 24), fw 440 (.var 25)]
  aliases := [(.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 19) (.lit 8)), 1, 0)]

end

end ProverAsm.Whir.Rec.Sparse
