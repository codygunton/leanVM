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
open ProverAsm.Bus.X64.Products (famsLabel)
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
  ret := 8897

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

/-! ## What the walks give -/

/-- The ranges of the frame that a turn writes, besides the state of the tree and its message. -/
def wrF : List (Nat × Nat) :=
  [(40, 64), (96, 104), (128, 192), (224, 256), (304, 312), (336, 344), (384, 392), (464, 472), (992, 1056), (1216, 1280), (1344, 1368), (1440, 1448), (1472, 1568), (1680, 1704), (2128, 2152), (2448, 2456), (2616, 2624), (2936, 2944)]
@[inherit_doc wrF] def wr (t : Nat) : List (Nat × Nat) := wrF ++ [(tr t, tr t + 24), (tr t + 72, tr t + 104), (672 + 96 * t, 672 + 96 * t + 96)]

/-- The number of the folded rows, from that of the values. -/
def rowsS : Sym := .bin .add .W64 (.bin .shr .W64 (.var 20) (.lit 3)) (.ite (.cmp .bit .W32 (.var 20) (.lit 2)) (.lit 1) (.lit 0))

/-- The bytes of `a` rows. -/
def bytesS (a : Sym) : Sym := .bin .add .W64 (.bin .shl .W64 a (.lit 5)) (.bin .mul .W64 (.bin .shl .W64 a (.lit 5)) (.lit 2))

def wHead (t : Nat) : List Want :=
  [{ dead := true, conds := [(.cmp .eq .W64 rowsS (.lit 0), true)] },
    { call := true, stop := some (.call rustAllocLabel 6394), conds := [(.cmp .eq .W64 rowsS (.lit 0), false)], regs := [(.rdi, bytesS rowsS), (.rsi, .lit 8), (.rbx, rowsS), (.r12, at0 (tr t)), (.r14, at0 (648 + 8 * t))] ++ both
      wr := [(56, 64), (128, 136), (1680, 1704), (2616, 2624)], words := [(56, .lit t), (128, .lit 8), (1680, .var 21), (1688, .var 22), (1696, .var 23), (2616, rowsS)] }]

def wNull : List Want := [{ call := true, stop := some (.call errL 8897), regs := (.rdi, .lit 8) :: both }]

def wBlock (t : Nat) : List Want :=
  [{ stop := some (.at 6413), regs := [(.rcx, .var 22), (.rax, .bin .shl .W64 (.var 23) (.lit 4)), (.rdx, .bin .add .W64 (.var 22) (.bin .shl .W64 (.var 23) (.lit 4)))] ++ both, wr := [(40, 56), (336, 344), (384, 392), (464, 472), (1440, 1448)]
     words := [(40, .var 20), (48, at0 (tr t)), (336, .bin .mul .W64 (.var 21) (.lit 4)), (464, at0 (tr t + 72)), (1440, at0 (656 + 8 * t))] },
    { dead := true, conds := [(.not (zeroC (.var 20)), false)] }]

def wRows : List Want :=
  [{ stop := some (.at 6504), regs := [(.rax, .var 21), (.r14, .bin .shl .W64 (.var 22) (.lit 4)), (.rcx, .bin .add .W64 (.var 21) (.bin .shl .W64 (.var 22) (.lit 4)))] ++ both, wr := [(2128, 2152)], words := [(2128, .var 20), (2136, .var 21), (2144, .var 22)] }]

/-- The number of the pairs of folded rows, and that of the tasks. -/
def pairsS : Sym := .bin .sub .W64 (.var 24) (.bin .shr .W64 (.var 24) (.lit 1))
@[inherit_doc pairsS] def tasksS : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 pairsS (.lit 4)) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.bin .and .W32 pairsS (.lit 15)) (.lit 1)) (.lit 1) (.lit 0))

/-- Whether a pool is not asked for. -/
def fewC : SBool := .or (.cmp .ult .W64 (.var 24) (.lit 2047)) (.cmp .eq .W64 (.var 24) (.lit 2047))

def wPairs (t : Nat) : List Want :=
  [{ dead := true, conds := [(zeroC (.var 24), true)] },
    { stop := some (.at 6686), conds := [(zeroC (.var 24), false)], regs := [(.rbx, .lit 0), (.r12, tasksS), (.r14, .var 23), (.r15, .lit t)] ++ both, wr := [(128, 192), (224, 256), (992, 1056), (1216, 1280), (1344, 1368), (2448, 2456), (2936, 2944)]
      words := ((List.range 12).map fun i ↦ (accOff.getD i 0, .lit 0)) ++ [(1344, .var 20), (1352, .var 21), (1360, .var 22), (2448, pairsS), (2936, .var 23), (1216, at0 2448), (1224, at0 2616), (1232, at0 2128), (1240, at0 (tr t)), (1248, at0 1680), (1256, at0 1344), (1264, at0 1728),
        (1272, at0 2936)] },
    { dead := true, conds := [(fewC, false)] }]

/-- RBX is `a`, and R12, R14 and R15 stay. -/
def four (a : Sym) : List (Reg64 × Sym) := [(.rbx, a), (.r12, .reg .r12), (.r14, .reg .r14), (.r15, .reg .r15)] ++ both

def wTask : List Want := [{ call := true, stop := some (.call famsLabel 6692), regs := [(.rdi, at0 1472), (.rsi, at0 1216), (.rdx, .var 20)] ++ four (.var 20) }]

/-- The gathered message with the task's. -/
def sumV : List (Nat × Sym) := (List.range 12).map fun i ↦ (accOff.getD i 0, .bin .xor .W64 (.var (34 + i)) (.var (22 + i)))

def wSum : List Want :=
  let n : Sym := .bin .add .W64 (.var 20) (.lit 1)
  let w : Want := { wr := [(128, 192), (224, 256)], words := sumV }
  [{ w with stop := some (.at 6686), conds := [(.not (.cmp .eq .W64 (.var 21) n), true)], regs := [(.rbx, n), (.r12, .var 21), (.r14, .reg .r14), (.r15, .reg .r15)] ++ both },
    { w with stop := some (.at 7028), conds := [(.not (.cmp .eq .W64 (.var 21) n), false)], regs := [(.r14, .reg .r14), (.r15, .reg .r15)] ++ both }]

def wFree (ret : Nat) (ks : List (Reg64 × Sym)) : List Want :=
  [{ stop := some (.at ret), conds := [(.cmp .eq .W64 (.var 20) (.lit 0), true)], regs := ks ++ both },
    { call := true, stop := some (.call "free" ret), conds := [(.cmp .eq .W64 (.var 20) (.lit 0), false)], regs := (.rdi, .var 21) :: (ks ++ both) }]

def wStore (t : Nat) : List Want :=
  [{ stop := some (.at 7045), regs := [(.rbx, at0 (tr t)), (.r15, .reg .r15)] ++ both, wr := [(1472, 1496), (tr t, tr t + 24), (tr t + 96, tr t + 104)]
     words := [(tr t, .var 21), (tr t + 8, .var 20), (tr t + 16, .var 21), (tr t + 96, .bin .shr .W64 (.var 22) (.lit 1)), (1472, .var 23), (1480, .var 24), (1488, .var 25)] }]

def wOnes (t : Nat) : List Want := [{ stop := some (.at 7056), regs := (.r15, .reg .r15) :: both, wr := [(tr t + 72, tr t + 96)], words := [(tr t + 72, .var 20), (tr t + 80, .var 21), (tr t + 88, .var 22)] }]

def wNext (t : Nat) : List Want :=
  [{ stop := some (.at (if t = 2 then 7336 else 6371)), regs := [(.r14, .reg .r14), (.r15, .lit (t + 1))] ++ both, wr := [(672 + 96 * t, 672 + 96 * t + 96)], words := (List.range 12).map fun i ↦ (672 + 96 * t + 8 * i, .var (20 + i)) }]

/-- The places of the three messages. -/
def moveL : List (Nat × Nat) := ProverAsm.Bus.X64.Products.Frame.messageOff.map fun o ↦ (o, o + 8)

def wMove : List Want := [{ stop := some (.at 8474), regs := both, wr := moveL, words := (List.range 36).map fun i ↦ (ProverAsm.Bus.X64.Products.Frame.messageOff.getD i 0, .var (20 + i)) }]

end

end ProverAsm.Bus.X64.Products.Round.Scal
