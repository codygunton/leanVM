module

public import ProverAsm.Bus.X64.Products.Round.LastCuts
import all ProverAsm.Bus.X64.Products.Round.LastCuts
import all ProverAsm.Bus.X64.Products.Two.RunsCuts
public import ProverAsm.Bus.X64.Products.Two.LoopCuts
public import ProverAsm.Bus.X64.Products.Frame

/-!
# The fold of a tree below 1024 rows, with its next message: the code (6371 to 7074, and 7336 to 7409)

A turn for the tree `t`: the challenge is copied and a block for the folded rows is taken, the runs of ones are halved in line twice (`Halve`: the folded rows' runs and those of their pairs), `fold_and_message_scalar`'s task is
called in turn for each 16 pairs and its messages are summed, and the old buffers and the pairs' runs are freed. After the third tree the messages go to their places.
-/

namespace ProverAsm.Bus.X64.Products.Round.Scal

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.Products.Two (both zeroC errL)
open ProverAsm.Bus.X64.Products.Round.Last (at0 tr)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The cuts where a walk stops. The places from 6625, 6705 and 6906 on are not reached. -/
def cuts : List Nat := [6371, 6413, 6504, 6625, 6686, 6705, 7028, 7035, 7045, 7050, 7056, 7062, 7336, 8474]

/-- **The head** (6371). Ghosts: 20 the number of the tree's values, 21 to 23 the challenge. -/
def atHead (t : Nat) : Cut2 where
  i := 6371
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r14, at0 (648 + 8 * t)), (.r15, .lit t)]
  words := [fw (648 + 8 * t) (at0 (tr t)), fw (tr t + 16) (.var 20), fw 2256 (.var 21), fw 2264 (.var 22), fw 2272 (.var 23)]
  bounds := frameBounds [(2256, 16), (1680, 16)]
  ret := 6394

/-- **`__rust_alloc` was refused** (6394). -/
def atNull : Cut2 where
  i := 6394
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := [fw 128 (.lit 8)]
  ret := 8897

/-- **`__rust_alloc` returned** the block at ghost 20. Ghost 21 is the number of the folded rows; the runs are at ghost 22, as many as ghost 23. -/
def atBlock (t : Nat) : Cut2 where
  i := 6394
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.rbx, .var 21), (.r12, at0 (tr t)), (.r14, at0 (648 + 8 * t))]
  words := [fw (tr t + 80) (.var 22), fw (tr t + 88) (.var 23)]

/-- **The runs are halved** (6498): their `Vec` is ghosts 20 to 22. -/
def atRows : Cut2 where
  i := 6498
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 20), (.rax, .var 21), (.r14, .var 22)]
  words := []

/-- **The halved runs are halved** (6589): their `Vec` is ghosts 20 to 22. The new block is ghost 23, the number of the folded rows ghost 24. -/
def atPairs (t : Nat) : Cut2 where
  i := 6589
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 20), (.rax, .var 21), (.rdi, .var 22)]
  words := [fw 40 (.var 23), fw 2616 (.var 24), fw 56 (.lit t), fw 48 (at0 (tr t))]
  bounds := frameBounds [(128, 32), (160, 32), (224, 32)]

/-- **The head of the loop over the tasks** (6686): ghost 20 is the task. -/
def atTask : Cut2 where
  i := 6686
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20)]
  words := []
  ret := 6692

/-- The places of the twelve words of the gathered message. -/
def accOff : List Nat := [128, 136, 144, 152, 160, 168, 176, 184, 224, 232, 240, 248]

/-- **The task's message is at 1472** (6692), as the ghosts from 22 on; the gathered one is those from 34 on. Ghost 20 is the task, 21 the number of the tasks. -/
def atSum : Cut2 where
  i := 6692
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r12, .var 21)]
  words := ((List.range 12).map fun i ↦ fw (1472 + 8 * i) (.var (22 + i))) ++ (List.range 12).map fun i ↦ fw (accOff.getD i 0) (.var (34 + i))
  bounds := frameBounds [(128, 32), (160, 32), (224, 32), (1472, 32)]

/-- **A buffer's free**, with the registers `xs` and the words `fs`: the capacity and the address, ghosts 20 and 21, are at `o`. Region 1 is the GOT slot. -/
def atFree (i ret o : Nat) (xs : List (Reg64 × Sym)) (fs : List (Nat × Sym)) : Cut2 where
  i := i
  rs := [(17, frameSize), (18, 8)]
  regs := (.rsp, .ptr 0 8) :: xs
  words := ⟨1, 0, 8, .label "free"⟩ :: fw o (.var 20) :: fw (o + 8) (.var 21) :: fs.map fun x ↦ fw x.1 x.2
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := ret

/-- **The values are freed** (7035): the new ones are at ghost 20; ghost 21 is their number, 22 the number of the rows; the halved runs' `Vec` is ghosts 23 to 25. -/
def atStore (t : Nat) : Cut2 where
  i := 7035
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rbx, at0 (tr t)), (.r14, .var 20)]
  words := [fw 336 (.var 21), fw (tr t + 96) (.var 22), fw 2128 (.var 23), fw 2136 (.var 24), fw 2144 (.var 25)]
  bounds := frameBounds [(1472, 16)]

/-- **The runs are freed** (7050): the new ones' `Vec`, ghosts 20 to 22, goes into the state. -/
def atOnes (t : Nat) : Cut2 where
  i := 7050
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1472 (.var 20), fw 1480 (.var 21), fw 1488 (.var 22), fw 464 (at0 (tr t + 72))]
  bounds := frameBounds [(1472, 16)]

/-- **The pairs' runs are freed** (7062): the message, the ghosts from 20 on, goes to its place. -/
def atNext (t : Nat) : Cut2 where
  i := 7062
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r15, .lit t)]
  words := (List.range 12).map fun i ↦ fw (accOff.getD i 0) (.var (20 + i))
  bounds := frameBounds [(128, 32), (160, 32), (224, 32)]

/-- **The three trees are folded** (7336): their messages are the ghosts from 20 on. -/
def atMove : Cut2 where
  i := 7336
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := (List.range 36).map fun i ↦ fw (672 + 8 * i) (.var (20 + i))

end

end ProverAsm.Bus.X64.Products.Round.Scal
