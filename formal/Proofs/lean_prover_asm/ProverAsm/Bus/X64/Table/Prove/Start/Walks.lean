module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The head of `table_sumcheck::prove`: the walks of its code from the entry to the loop that builds the tables

- `pushT`: the entry (directive 0). Region `0` is the 48 bytes of the pushed registers and the return address.
- `headT`: RSP is at the frame (directive 10). Region `0` is the frame, `1` the six inputs, `2` the slot of `malloc`.
- `nullT`, `bufT`: after `malloc(1344)` (directive 34). Regions `1` to `3` are the three constants.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.TableSumcheckProve

@[expose] public section

/-- Word `o(%rsp)` of the frame, whose region starts 8 bytes lower. -/
abbrev fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

def pushT : Cut2 where
  i := 0
  ret := 1
  rs := [(17, 56)]
  regs := [(.rsp, .ptr 0 48), (.rbp, .var 18), (.r15, .var 19), (.r14, .var 20), (.r13, .var 21), (.r12, .var 22), (.rbx, .var 23), (.rsi, .var 24), (.r8, .var 25), (.rcx, .var 26), (.rdx, .var 27), (.rdi, .var 28)]
  words := []

def headT : Cut2 where
  i := 10
  ret := 34
  rs := [(17, 3848), (18, 576), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 20), (.rsi, .ptr 1 0), (.r8, .var 21), (.rcx, .var 22), (.rdx, .var 23), (.rdi, .var 24)]
  words := [⟨1, 88, 8, .var 25⟩, ⟨1, 184, 8, .var 26⟩, ⟨1, 280, 8, .var 27⟩, ⟨1, 376, 8, .var 28⟩, ⟨1, 472, 8, .var 29⟩, ⟨1, 568, 8, .var 30⟩, ⟨2, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 2)]
  ro := [1, 2]

def bufT : Cut2 where
  i := 34
  ret := 84
  rs := [(17, 3848), (18, 8), (19, 8), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 21), (.r14, .var 22), (.rax, .var 23)]
  words := [⟨1, 0, 8, .lit 4⟩, ⟨2, 0, 8, .lit (2 ^ 63)⟩, ⟨3, 0, 8, .lit 8⟩]
  labels := [(".LCPI336_1", 1), (".LCPI336_2", 2), (".LCPI336_3", 3)]
  bounds := [alignFactAt 0 904 32, alignFactAt 0 1032 32, alignFactAt 0 1448 32]
  ro := [1, 2, 3]

sym_walk wPush := run code jumpTargets [10] pushT.i pushT.S
sym_walk wHead := run code jumpTargets [34] headT.i headT.S
sym_walk wBuf := run code jumpTargets [84] bufT.i bufT.S

end

end ProverAsm.Bus.X64.Table.Prove.Start

