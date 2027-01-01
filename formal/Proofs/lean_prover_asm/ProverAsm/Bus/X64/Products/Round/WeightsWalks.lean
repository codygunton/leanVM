module

public import ProverAsm.Bus.X64.Products.Kit.Walk
public import ProverAsm.Contract.Bus.Callees
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public meta import ProverAsm.Bus.X64.Products.Kit.Walk
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# The next message's weights: the walks

From directive 5433 the code builds `SplitEq::new` of the point's coordinates from `r + 2` on: `eq_table` of the low ones (5453), a block for the low factors eight at a time (5467), the copy of those factors with their
lanes in columns (6194 to 6227), and `eq_table` of the high ones (6236). At 6251 the `SplitEq` is at 1728.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)

set_option Elab.async false

namespace Weights

@[expose] public section

/-- **A cut of this stretch** at directive `i`, with the registers `rs` and the words `ws`. RBP is ghost 18 and R13 ghost 19. -/
def cut (i ret : Nat) (rs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := [(17, 3080)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 19)] ++ rs
  words := ws
  ret := ret

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) := [(5437, 9091), (5460, 6184), (5469, 6187), (5471, 6189), (6186, 6228), (6191, 9287), (6227, 6194)]

def cuts : List Nat := [9091, 6194, 6228, 6251]

/-- The start: RBX is the round (ghost 20); the length of the point is ghost 21, its address ghost 22. -/
def start : Cut2 := cut 5433 5454 [(.rbx, .var 20)] [fw 504 (.var 21), fw 496 (.var 22)]

/-- The number of the coordinates that are left, and of the low ones of them. -/
def leftS : Sym := .bin .sub .W64 (.var 21) (.bin .add .W64 (.lit 2) (.var 20))

@[inherit_doc leftS] def minS : Sym := .ite (.cmp .ult .W64 leftS (.lit 3)) leftS (.lit 3)

@[inherit_doc leftS] def halfS : Sym := .bin .sub .W64 leftS (.bin .shr .W64 leftS (.lit 1))

@[inherit_doc leftS] def lowS : Sym := .ite (.or (.cmp .ult .W64 minS halfS) (.cmp .eq .W64 minS halfS)) halfS minS

/-- The address of the first coordinate that is left. -/
def fromS : Sym :=
  .bin .add .W64 (.var 22) (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.lit 2) (.var 20)) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 20)) (.lit 2))) (.lit 3))

/-- After the first `eq_table`: R12 is the address of the coordinates, R14 their number, R15 the number of the low ones. Region 1 is the GOT slot of `posix_memalign`, at ghost 23; the table's address is ghost 24 and its
length ghost 25. -/
def low : Cut2 where
  i := 5454
  rs := [(17, 3080), (23, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 19), (.r12, .var 20), (.r14, .var 21), (.r15, .var 22)]
  words := [⟨1, 0, 8, .label "posix_memalign"⟩, fw 1480 (.var 24), fw 1488 (.var 25)]
  labels := [(gotLabel "posix_memalign", 1)]
  ro := [1]
  ret := 5468

/-- The number of the groups of eight, and the bytes of the block for them. -/
def eightsS : Sym := .bin .shr .W64 (.var 25) (.lit 3)

@[inherit_doc eightsS] def bytesS : Sym := .bin .add .W64 (.bin .shl .W64 eightsS (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 eightsS (.lit 6)) (.lit 2))

/-- After `posix_memalign`: its answer is ghost 21, the block's address, at 672, ghost 23. -/
def given : Cut2 := cut 5468 9291 [(.r12, .var 20), (.r15, .var 22), (.rbx, .var 24), (.rax, .var 21)] [fw 672 (.var 23), fw 128 (.var 25), fw 96 (.var 26)]

/-- **The head of the copy of the low factors (6194)**: region 1 is the eight factors of this turn, at ghost 26, whose words are ghosts 30 to 53, and region 2 the 192 bytes for them, at ghost 27. RAX is 160 more than their
offset, and RCX the number of the turns that are left. -/
def lanes : Cut2 where
  i := 6194
  rs := [(17, 3080), (26, 192), (27, 192)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 19), (.r12, .var 20), (.r14, .var 21), (.r15, .var 22), (.rbx, .var 23), (.rax, .var 24), (.rcx, .var 25)]
  words := (List.range 24).map fun i ↦ ⟨1, 8 * i, 8, .var (30 + i)⟩
  aliases := [(.bin .add .W64 (.var 23) (.var 24), 1, 160), (.bin .add .W64 (.var 21) (.var 24), 2, 160)]
  bounds := [alignFact 2 32]
  ro := [1]

/-- The word `v`, as the code puts it together from its halves. -/
def joinS (v : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 v) (.bin .shl .W64 (.bin .shr .W64 v (.lit 32)) (.lit 32))

/-- The low factors are copied (6228). The number of the coordinates is at 160, and the capacity of the table of the low factors at 1472. -/
def high : Cut2 := cut 6228 6237 [(.r12, .var 20), (.r14, .var 21), (.r15, .var 22), (.rbx, .var 23)] [fw 160 (.var 24), fw 1472 (.var 25)]

/-- The address of the first high coordinate. -/
def highS : Sym := .bin .add .W64 (.var 20) (.bin .mul .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))) (.lit 8))

/-- After the second `eq_table`, whose `Vec` is at 672. -/
def last : Cut2 := cut 6237 0 [(.r12, .var 20), (.r14, .var 21), (.r15, .var 22), (.rbx, .var 23)] [fw 224 (.var 24), fw 128 (.var 25), fw 672 (.var 26), fw 680 (.var 27), fw 688 (.var 28)]

sym_walk wStart := run code jt cuts start.i start.S
sym_walk wLow := run code jt cuts low.i low.S
sym_walk wGiven := run code jt cuts given.i given.S
sym_walk wLanes := run code jt cuts lanes.i lanes.S
sym_walk wHigh := run code jt cuts high.i high.S
sym_walk wLast := run code jt cuts last.i last.S

end

end Weights

end ProverAsm.Bus.X64.Products.Round
