module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The weights of the next round (2931 to 2963): the walks

The code adds the upper half of the weights to the lower one: three words in a step (2954), or twelve (5038). Ghost 17 of a template is the frame's start, 18 is RBP.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Mix

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- All lanes of a vector register, as ghosts from `i` on. -/
def lanes8 (i : Nat) : List Sym := (List.range 8).map fun j ↦ .var (i + j)

/-- **The messages are summed.** Ghosts: 19 and 20 R15 and R11, 21 the number of weights, 22 their address, 23 `zeta[m]`'s address, 30 and 38 the lanes of two registers. -/
def sumT : Cut2 where
  i := 2931
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 19), (.r11, .var 20)]
  vregs := [(.mm0, lanes8 30), (.mm1, lanes8 38)]
  words := [fw 1296 (.var 21), fw 1288 (.var 22)]
  bounds := frameBounds [(480, 16), (384, 16)]

/-- **Twenty pairs or more**: the code compares addresses before it adds by vectors. Ghosts: 24 the half, 25 the number of pairs. -/
def manyT : Cut2 where
  i := 4923
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 19), (.r11, .var 20), (.rdx, .var 22), (.rax, .var 24), (.rcx, .var 25)]
  words := [fw 536 (.var 20)]

/-- **One pair.** Region 1 is the lower element, region 2 the upper one. Ghosts: 24 the half, 25 the pairs left, 26 the distance; 30 to 35 the words. -/
def pairT : Cut2 where
  i := 2954
  rs := [(17, 3848), (27, 24), (28, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 19), (.r11, .var 20), (.rdx, .ptr 1 16), (.rsi, .var 26), (.rax, .var 24), (.rcx, .var 25)]
  words := [⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 31⟩, ⟨1, 16, 8, .var 32⟩, ⟨2, 0, 8, .var 33⟩, ⟨2, 8, 8, .var 34⟩, ⟨2, 16, 8, .var 35⟩]
  aliases := [(.bin .add .W64 (.ptr 1 16) (.var 26), 2, 16)]
  ro := [2]

/-- **Four pairs.** Regions 1 and 2 are the two windows of 96 bytes. Ghosts: 22 the address of the weights, 29 that of the upper half, 26 the bytes done, 23 the bytes to do, 21 the pairs to do by vectors; 30 to 53 the words. -/
def fourT : Cut2 where
  i := 5038
  rs := [(17, 3848), (27, 96), (28, 96)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 19), (.r11, .var 20), (.rdx, .var 22), (.rsi, .var 29), (.r9, .var 26), (.rdi, .var 23), (.r8, .var 21), (.rax, .var 24), (.rcx, .var 25)]
  words := (List.range 12).map (fun j ↦ ⟨1, 8 * j, 8, .var (30 + j)⟩) ++ (List.range 12).map fun j ↦ ⟨2, 8 * j, 8, .var (42 + j)⟩
  aliases := [(.bin .add .W64 (.var 22) (.var 26), 1, 0), (.bin .add .W64 (.var 29) (.var 26), 2, 0)]
  ro := [2]

sym_walk wSum := run code jumpTargets [2954, 2963, 4923] sumT.i sumT.S
sym_walk wMany := run code jumpTargets [2954, 5038] manyT.i manyT.S
sym_walk wPair := run code jumpTargets [2954, 2963] pairT.i pairT.S
sym_walk wFour := run code jumpTargets [2954, 2963, 5038] fourT.i fourT.S

end

end ProverAsm.Bus.X64.Table.Prove.Mix
