module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# A table's first active round, fewer than eight rows a half: the walks (1641 to 2017 or 2024)
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit ProverAsm.Runtime
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Bus.X64.Table.Prove
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- **Fewer than eight rows a half** (1641): the buffer of the columns' values. Region 1 is the GOT slot of `posix_memalign`. Ghosts: 20 the number of columns. -/
def valsT : Cut2 where
  i := 1641
  ret := 1662
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .ptr 0 712)]
  words := [fw 96 (.var 20), ⟨1, 0, 8, .label "posix_memalign"⟩]
  labels := [(gotLabel "posix_memalign", 1)]
  ro := [1]

/-- **Back from `posix_memalign`** (1662). Ghosts: 20 its answer, 21 the address that it stored, 22 the number of columns, 23 their slice. -/
def valsBackT : Cut2 where
  i := 1662
  ret := 5570
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 20), (.rbx, .ptr 0 712)]
  words := [fw 704 (.var 21), fw 96 (.var 22), fw 352 (.var 23)]

/-- **A column of `n` rows** (1833). Region 1 is its entry of the slice, region 2 its words, region 3 its place. Ghosts: 22 the offset in RAX, 23 the columns left, 24 the slice, 25 the buffer, from 30 the words. -/
def colT (n : Nat) : Cut2 where
  i := 1833
  rs := [(17, 3848), (19, 16), (20, 8 * n), (21, 64)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 22), (.rcx, .var 23), (.r15, .var 24)]
  words := [fw 32 (.var 25), ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .lit n⟩] ++ (List.range n).map fun j ↦ ⟨2, 8 * j, 8, .var (30 + j)⟩
  aliases := [(.bin .add .W64 (.var 24) (.var 22), 1, 8), (.bin .add .W64 (.var 25) (.bin .mul .W64 (.var 22) (.lit 4)), 3, 32)]
  bounds := [(.bin .and .W64 (.ptr 3 0) (.lit 15), 1)]
  ro := [1, 2]

/-- **All columns are there** (1913): the buffer of the state. Region 1 is the GOT slot of `posix_memalign`. Ghosts: 20 the width. -/
def smallStateT : Cut2 where
  i := 1913
  ret := 1930
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .ptr 0 712)]
  words := [fw 1304 (.var 20), ⟨1, 0, 8, .label "posix_memalign"⟩]
  labels := [(gotLabel "posix_memalign", 1)]
  ro := [1]

/-- **Back from it** (1930). Ghosts: 20 its answer, 21 the address that it stored. -/
def smallBufT : Cut2 where
  i := 1930
  ret := 5577
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 20), (.rbx, .ptr 0 712)]
  words := [fw 704 (.var 21)]

/-- **`entries` is called** (1940). Ghosts: 20 the state's buffer, 21 the buffer of the values, 22 the number of columns, 23 the width. -/
def entCallT : Cut2 where
  i := 1940
  ret := 1948
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 20), (.rbx, .ptr 0 712)]
  words := [fw 32 (.var 21), fw 96 (.var 22), fw 432 (.var 23)]

/-- **The first `message_small`** (1948), in the wider area of `BodyKit.Pushed`: region 0 starts 64 bytes lower. Ghosts: 20 the state's buffer, 21 the address of the `Form`, 22 the width, 23 and 24 the weights, 25 the half of the rows. -/
def msgOneT : Cut2 where
  i := 1948
  ret := 1958
  rs := [(17, 3912)]
  regs := [(.rsp, .ptr 0 72), (.rbp, .var 18), (.r15, .var 20), (.rbx, .var 26), (.r13, .var 21)]
  words := [fw (432 + 64) (.var 22), fw (1024 + 64) (.var 23), fw (896 + 64) (.var 24), fw (1008 + 64) (.var 25)]

/-- **Back from it** (1958), with the two arguments still on the stack. Ghosts: 20 to 25 the message's words, 26 the state's buffer, 27 the address of the `Form`, 28 the width, 29 and 30 the weights, 31 RBX. -/
def msgOneBackT : Cut2 where
  i := 1958
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 (-8)), (.rbp, .var 18), (.rbx, .var 31), (.r13, .var 27)]
  words := [fw 704 (.var 20), fw 712 (.var 21), fw 720 (.var 22), fw 728 (.var 23), fw 736 (.var 24), fw 744 (.var 25), fw 528 (.var 26), fw 432 (.var 28), fw 1024 (.var 29), fw 896 (.var 30)]
  bounds := frameBounds [(352, 16), (704, 16), (720, 16), (544, 16), (96, 16)]

/-- **The second one** (1972), in the wider area. Ghosts: 20 the half of the rows. -/
def msgTwoT : Cut2 where
  i := 1972
  ret := 1975
  rs := [(17, 3912)]
  regs := [(.rsp, .ptr 0 72), (.rbp, .var 18)]
  words := [fw (1008 + 64) (.var 20)]

/-- **Back from it** (1975). Region 1 is the GOT slot of `free`. Ghosts: 20 to 22 the message's first words, 23 the values' buffer, 24 their number. -/
def msgTwoBackT : Cut2 where
  i := 1975
  ret := 1984
  rs := [(17, 3848), (25, 8)]
  regs := [(.rsp, .ptr 0 (-8)), (.rbp, .var 18)]
  words := [fw 704 (.var 20), fw 712 (.var 21), fw 720 (.var 22), fw 32 (.var 23), fw 160 (.var 24), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  bounds := frameBounds [(704, 16), (320, 16)]
  ro := [1]

/-- **The values are freed** (1984). Ghosts: 20 the buffer of the right sides' `Vec`s, 21 their number, 28 and 29 the low limbs of the quadratic coefficient. -/
def rightsT : Cut2 where
  i := 1984
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := [fw 456 (.var 20), fw 464 (.var 21), fw 96 (.var 28), fw 104 (.var 29)]
  bounds := frameBounds [(96, 16)]

/-- **The head of the loop that frees the right sides** (1998). Region 1 is the GOT slot of `free`, region 2 the `Vec`. Ghosts: 21 the right sides left, 22 its capacity, 23 its buffer. -/
def dropT : Cut2 where
  i := 1998
  ret := 2003
  rs := [(17, 3848), (19, 8), (20, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .ptr 2 8), (.rbx, .var 21)]
  vregs := [(.mm13, eight (.var 28) (.var 29) 49)]
  words := [⟨1, 0, 8, .label "free"⟩, ⟨2, 0, 8, .var 22⟩, ⟨2, 8, 8, .var 23⟩]
  labels := [(gotLabel "free", 1)]
  ro := [1, 2]

/-- **A right side is freed** (2003). Ghosts: 20 the address in R13, 21 the right sides left. -/
def droppedT : Cut2 where
  i := 2003
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 20), (.rbx, .var 21)]
  words := [fw 96 (.var 28), fw 104 (.var 29)]
  bounds := frameBounds [(96, 16)]

/-- **All are freed** (2005): their `Vec`s are next. Region 1 is the GOT slot of `free`. Ghosts: 21 the capacity, 22 the buffer. -/
def vecT : Cut2 where
  i := 2005
  ret := 2010
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  vregs := [(.mm13, eight (.var 28) (.var 29) 49)]
  words := [fw 448 (.var 21), fw 32 (.var 22), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ro := [1]

/-- **It is freed** (2010). -/
def vecBackT : Cut2 where
  i := 2010
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := [fw 96 (.var 28), fw 104 (.var 29)]
  bounds := frameBounds [(96, 16)]

/-- **The endpoints' high limbs are put together** (2011). Ghosts: 20 and 21 the high limbs of both, 22 a word that is not used, 23 the capacity of the linear part. -/
def highsT : Cut2 where
  i := 2011
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  vregs := [(.mm13, eight (.var 28) (.var 29) 49)]
  words := [fw 952 (.var 23), fw 544 (.var 20), fw 552 (.var 22), fw 896 (.var 21)]
  bounds := frameBounds [(544, 16), (32, 16)]

sym_walk wVals := run code jumpTargets [1702, 5564] valsT.i valsT.S
sym_walk wValsBack := run code jumpTargets [1833, 1913] valsBackT.i valsBackT.S
sym_walk wCol2 := run code jumpTargets [1833, 1913] (colT 2).i (colT 2).S
sym_walk wCol4 := run code jumpTargets [1833, 1913] (colT 4).i (colT 4).S
sym_walk wCol8 := run code jumpTargets [1833, 1913] (colT 8).i (colT 8).S
sym_walk wSmallState := run code jumpTargets [1938, 5571] smallStateT.i smallStateT.S
sym_walk wSmallBuf := run code jumpTargets [1940] smallBufT.i smallBufT.S
sym_walk wEntCall := run code jumpTargets [] entCallT.i entCallT.S
sym_walk wMsgOne := run code jumpTargets [] msgOneT.i msgOneT.S
sym_walk wMsgOneBack := run code jumpTargets [1972] msgOneBackT.i msgOneBackT.S
sym_walk wMsgTwo := run code jumpTargets [] msgTwoT.i msgTwoT.S
sym_walk wMsgTwoBack := run code jumpTargets [1984] msgTwoBackT.i msgTwoBackT.S
sym_walk wRights := run code jumpTargets [1998, 2005] rightsT.i rightsT.S
sym_walk wDrop := run code jumpTargets [1998, 2005] dropT.i dropT.S
sym_walk wDropped := run code jumpTargets [1998, 2005] droppedT.i droppedT.S
sym_walk wVec := run code jumpTargets [2011] vecT.i vecT.S
sym_walk wVecBack := run code jumpTargets [2011] vecBackT.i vecBackT.S
sym_walk wHighs := run code jumpTargets [2017, 2024] highsT.i highsT.S

end

end ProverAsm.Bus.X64.Table.Prove.Msg
