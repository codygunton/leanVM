module

public import ProverAsm.Whir.Rec.Zero.JobWalks
public meta import ProverAsm.Whir.Rec.Zero.JobWalks
import ProverAsm.Heavy

/-!
# The walks between the lifted weight and the folded lanes' job (x86-64)

From directive 1729 to 1930: the rings' tables are dropped, `eq_table` makes the lanes' weights, a loop over the lanes (two at a time, `atF4`; the last one of an odd number alone, `atF5`) fills the vector of the lanes, the
output is allocated, the closure and the chain of pointers are laid out.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

def cutsF : List Nat := [1732, 1736, 1750, 1754, 1755, 1763, 1764, 1777, 1846, 1861, 1883, 1895, 1910, 1914, 1930, 8419, 8424, 8431, 8433]

/-- The rings' tables are dropped (directive 1729). -/
def atF0 : Cut2 where
  i := 1729
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 1732

/-- `eq_table` is called (directive 1732): 18 and 19 the challenges' buffer and their number. -/
def atF1 : Cut2 where
  i := 1732
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1384 (.var 18), fw 1392 (.var 19)]
  ret := 1736

/-- The lanes' weights are there (directive 1736): 18 the words of a lane, 19 and 20 the stack's buffer and length, 21 and 22 the weights' buffer and number. -/
def atF2 : Cut2 where
  i := 1736
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1400 (.var 18), fw 1176 (.var 19), fw 1184 (.var 20), fw 1688 (.var 21), fw 1696 (.var 22)]

/-- After the division: RAX is the number of the lanes. -/
def atF2d : Cut2 where
  i := 1755
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.rcx, .var 19)]
  words := []
  ret := 1777

/-- The lanes' vector is allocated, or refused (directive 1777). -/
def atF3 : Cut2 where
  i := 1777
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r13, .var 19), (.rbp, .var 20)]
  words := []

/-- Two lanes (directive 1861): their weights are region 1, their places region 2; 20 is the first one's index. -/
def atF4 : Cut2 where
  i := 1861
  rs := [(17, 7832), (18, 48), (19, 80)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r8, .ptr 2 72), (.rsi, .var 20), (.rdi, .var 21), (.r11, .var 22), (.r9, .var 23), (.r10, .var 24), (.rdx, .var 25), (.rax, .var 26)]
  words := (List.range 6).map fun j ↦ ⟨1, 8 * j, 8, .var (27 + j)⟩

/-- The last lane (directive 1883): its weight is region 1, its place region 2; 20 is its index. -/
def atF5 : Cut2 where
  i := 1883
  rs := [(17, 7832), (18, 24), (19, 40)]
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 20), (.r15, .var 21), (.rcx, .var 22), (.r12, .var 23), (.rbp, .var 24), (.rdx, .var 25), (.rax, .var 26)]
  words := (List.range 3).map fun j ↦ ⟨1, 8 * j, 8, .var (27 + j)⟩
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 8)), 1, 0), (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 4))) (.lit 8)), 2, 0)]

/-- The vector is filled (directive 1895): the output is allocated. -/
def atF6 : Cut2 where
  i := 1895
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.rcx, .var 19), (.rbp, .var 20)]
  words := [fw 536 (.var 21)]
  ret := 1910

/-- After the call (directive 1910). -/
def atF7 : Cut2 where
  i := 1910
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.rbp, .var 19), (.r15, .ptr 0 3144)]
  words := [fw 8 (.var 20)]

/-- The allocations were refused; R14 is the alignment. -/
def atFE (i r : Nat) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit 8)]
  words := []
  ret := r

sym_walk wF0 := run code jtZ cutsF atF0.i atF0.S
sym_walk wF1 := run code jtZ cutsF atF1.i atF1.S
sym_walk wF2 := run code jtZ cutsF atF2.i atF2.S
sym_walk wF2d := run code jtZ cutsF atF2d.i atF2d.S
sym_walk wF3 := run code jtZ cutsF atF3.i atF3.S
sym_walk wF4 := run code jtZ cutsF atF4.i atF4.S
sym_walk wF5 := run code jtZ cutsF atF5.i atF5.S
sym_walk wF6 := run code jtZ cutsF atF6.i atF6.S
sym_walk wF7 := run code jtZ cutsF atF7.i atF7.S
sym_walk wFE1 := run code jtZ cutsF (atFE 1764 1768).i (atFE 1764 1768).S
sym_walk wFE2 := run code jtZ cutsF (atFE 8433 8437).i (atFE 8433 8437).S

end

end ProverAsm.Whir.Rec.Zero
