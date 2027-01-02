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
# The loop that sends a table's values (5302 to 5392): the walks

Ghost 17 of a template is the frame's start, 18 is RBP.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Send

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The values are computed.** Ghosts: 19 the values' address, 20 their bytes' number, 21 the transcript's address, 22 the table's index. -/
def evalsT : Cut2 where
  i := 5302
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 19), (.r12, .var 20), (.r13, .var 22)]
  words := [fw 440 (.var 21)]

/-- **The head of the loop.** Region 1 is the `ProverState`, region 2 the value to send. Ghosts: 21 the table's index, 22 the sponge's place, 23 the first word of the sponge's state for a challenge that waits,
24 to 26 the limbs of the value, 27 the proof's capacity, 28 its address, 29 its length. -/
def sendT : Cut2 where
  i := 5307
  ret := 5321
  rs := [(17, 3848), (19, 288), (20, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .ptr 2 0), (.rcx, .ptr 1 0), (.r13, .var 21)]
  words := [fw 440 (.ptr 1 0), ⟨1, 0, 8, .lit 0⟩, ⟨1, 232, 8, .var 22⟩, ⟨2, 0, 8, .var 24⟩, ⟨2, 8, 8, .var 25⟩, ⟨2, 16, 8, .var 26⟩]
  ro := [2]

/-- **Back from `duplex`**: no scalar waits. -/
def backT : Cut2 where
  i := 5321
  rs := [(17, 3848), (19, 288)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .ptr 1 0), (.r14, .var 20), (.r13, .var 21), (.r15, .var 24), (.r12, .var 26)]
  words := [fw 384 (.var 25), ⟨1, 232, 8, .lit 0⟩]

/-- **The value is absorbed** in the sponge, with `n` scalars waiting. Ghosts: 20 the value's address, 21 the table's index, 24 to 26 the limbs, 27 the proof's capacity, 29 its length. -/
def storeT (n : Nat) : Cut2 where
  i := 5323
  ret := 5357
  rs := [(17, 3848), (19, 288)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdi, .lit n), (.r14, .var 20), (.r13, .var 21), (.r15, .var 24), (.rbx, .var 25), (.r12, .var 26)]
  words := [fw 440 (.ptr 1 0), fw 1120 (.ptr 1 240), ⟨1, 232, 8, .lit n⟩, ⟨1, 240, 8, .var 27⟩, ⟨1, 256, 8, .var 29⟩]

/-- **Back from the growth** of the proof. -/
def growT : Cut2 where
  i := 5357
  rs := [(17, 3848), (19, 288)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 20), (.r13, .var 21), (.r15, .var 24), (.rbx, .var 25), (.r12, .var 26)]
  words := [fw 440 (.ptr 1 0), ⟨1, 256, 8, .var 29⟩]
  ro := [1]

/-- **The value's bytes are written** at the proof's end, region 2. Ghosts: 20 the value's address, 21 the table's index, 22 the values' end, 23 the number of rounds, 24 to 26 the limbs, 28 the proof's address, 29
its length, 30 the tables' address. -/
def pushT : Cut2 where
  i := 5338
  rs := [(17, 3848), (19, 288), (27, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rsi, .var 29), (.r14, .var 20), (.r13, .var 21), (.r15, .var 24), (.rbx, .var 25), (.r12, .var 26)]
  words := [fw 440 (.ptr 1 0), ⟨1, 248, 8, .var 28⟩, fw 192 (.var 22), fw 632 (.var 23), fw 480 (.var 30)]
  aliases := [(.bin .add .W64 (.var 28) (.var 29), 2, 0)]

sym_walk wEvals := run code jumpTargets [5307] evalsT.i evalsT.S
sym_walk wSend := run code jumpTargets [5323, 5603] sendT.i sendT.S
sym_walk wBack := run code jumpTargets [5323] backT.i backT.S
sym_walk wStore0 := run code jumpTargets [5338, 5589] (storeT 0).i (storeT 0).S
sym_walk wStore1 := run code jumpTargets [5338, 5589] (storeT 1).i (storeT 1).S
sym_walk wStore2 := run code jumpTargets [5338, 5589] (storeT 2).i (storeT 2).S
sym_walk wStore3 := run code jumpTargets [5338, 5589] (storeT 3).i (storeT 3).S
sym_walk wGrow := run code jumpTargets [5338] growT.i growT.S
sym_walk wPush := run code jumpTargets [5307, 5392] pushT.i pushT.S

end

end ProverAsm.Bus.X64.Table.Prove.Send
