module

public import ProverAsm.Whir.Rec.Commit.Walks1
public meta import ProverAsm.Whir.Rec.Commit.Walks1

/-!
# A level's next commitment: the walks of the encode (x86-64)

From the builder's `new` (directive 2520) to directive 2780. A row of the codeword has 48 words: each level after the first has four folds. The code takes the plan of the encode. If the plan has a gathered pass, it
allocates the codeword and calls `transform` (2698). If every layer is deep, it calls `DeepPass::with_message` (2750) and keeps a copy of the message.

The divisions (2528, 2543, 2594, 2669, 2674) are single steps: a walk stops before each, and the next one starts after it.

Ghosts: 19 the logarithm of the message's rows; 20 the scalars of the polynomial; 21 the rate, 22 its low six bits; 23, 24 the two thread counts of `TOPOLOGY`; 35 the plan's parallel logarithm; 36 the deep pass's
layers; 37 the codeword's logarithm; 38, 39 the first deep layer, before and after the rate's floor; 27 the message's address.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

def jtE : List (Nat × Nat) := [(2525, 2530), (2529, 2532), (2538, 2551), (2540, 2545), (2544, 2547), (2554, 2576), (2557, 6688), (2575, 2578), (2591, 2596), (2603, 2628), (2615, 7565), (2617, 2659), (2624, 7567),
  (2627, 2661), (2630, 2604), (2633, 2604), (2635, 2717), (2639, 6801), (2658, 2719), (2666, 2671), (2670, 2675), (2678, 8797), (2705, 8804), (2716, 2780), (2759, 7567)]

def cutsE : List Nat := [2780, 6688, 6801, 7565, 7567, 8797, 8804, 2528, 2543, 2551, 2578, 2594, 2604, 2661, 2669, 2674, 2675, 2719]

/-- `TOPOLOGY`'s label. -/
abbrev topoL : Label := "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY"

/-- The vtable of `commit_keeping`'s sink. -/
abbrev sinkL : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.193"

/-- **`new` returned** (directive 2520). -/
def atB : Cut2 where
  i := 2520
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18), (.r13, .lit 48), (.r15, .ptr 0 1176)]
  words := [fw 88 (.var 20)]
  ret := 2523

/-- **The logarithm of the message's rows** (directive 2523), in RAX. -/
def atL : Cut2 where
  i := 2523
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 19), (.r13, .lit 48)]
  words := []

/-- After the first division (directive 2529): `2^18 / 48`. -/
def atD1 : Cut2 where
  i := 2529
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 5461), (.rbx, .var 19), (.r13, .lit 48)]
  words := []

/-- After the second division (directive 2544): `2^17 / 48`. -/
def atD2 : Cut2 where
  i := 2544
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 2730), (.rcx, .lit 2), (.r13, .lit 48)]
  words := []

/-- **The deep pass's layers** (block `_390`, directive 2551), in R15. -/
def atF : Cut2 where
  i := 2551
  rs := [(17, 7840), (30, 20)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 19)]
  words := [fw 16 (.var 21), ⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩, ⟨1, 16, 4, .lit 0⟩]
  labels := [(topoL, 1)]
  ret := 2572

/-- The logarithm of the threads (directive 2572), in RAX. -/
def atT1 : Cut2 where
  i := 2572
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 34), (.rbx, .var 37)]
  words := []

/-- **The parallel logarithm** (block `_395`, directive 2578), in RAX. -/
def atP : Cut2 where
  i := 2578
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 35), (.rbx, .var 37), (.r13, .lit 48), (.r15, .var 36)]
  words := [fw 16 (.var 21)]

/-- After the third division (directive 2595): the plan is made, RCX the first deep layer, R15 with the rate's floor. -/
def atD3 : Cut2 where
  i := 2595
  rs := [(17, 7840), (30, 20)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 2730), (.rcx, .var 38), (.r15, .var 39), (.rbx, .var 37), (.r13, .lit 48), (.r14, .var 22)]
  words := [fw 16 (.var 21), fw 88 (.var 20), ⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩, ⟨1, 16, 4, .lit 0⟩]
  labels := [(topoL, 1)]
  ret := 2654

/-- The threads' logarithm again (directive 2654), R14 the message's words. -/
def atT2 : Cut2 where
  i := 2654
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 34), (.rbx, .var 37), (.r14, .var 26)]
  words := []

/-- **Way A** (block `_398`, directive 2604): R8 the message's words, R14 the rate's low bits. -/
def atA0 : Cut2 where
  i := 2604
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r8, .var 26), (.r13, .lit 48), (.r14, .var 22)]
  words := []
  ret := 2623

/-- The codeword's buffer is allocated (directive 2623). -/
def atA1 : Cut2 where
  i := 2623
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.r15, .var 26)]
  words := []

/-- Block `_409` (directive 2661): RBP the codeword's words, RBX its buffer, R8 the message's words. -/
def atA2 : Cut2 where
  i := 2661
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.r8, .var 26), (.rbp, .var 32), (.r13, .lit 48)]
  words := []

/-- Block `_412` (directive 2675), after the division: no remainder. -/
def atA3 : Cut2 where
  i := 2675
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rdx, .lit 0), (.rbx, .var 31), (.r8, .var 26), (.rbp, .var 32), (.r13, .lit 48), (.r14, .ptr 0 296)]
  words := [fw 16 (.var 21), fw 96 (.var 27)]
  ret := 2699

/-- **`transform` returned** (directive 2699): its codeword at 3136. -/
def atA4 : Cut2 where
  i := 2699
  rs := [(17, 7840), (30, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r14, .ptr 0 296), (.r15, .ptr 0 3144)]
  words := [fw 3136 (.var 40), fw 3144 (.var 41), fw 3152 (.var 42), fw 3160 (.var 43), fw 3168 (.var 44), ⟨0, 3184, 1, .lit 1⟩, ⟨1, 0, 8, .label "memcpy"⟩]
  labels := [(gotLabel "memcpy", 1)]

/-- **Way B** (block `_417`, directive 2719): RAX the parallel logarithm, R8 the message's words, R15 the first deep layer, R12 the deep layers. -/
def atB0 : Cut2 where
  i := 2719
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 35), (.rbx, .var 37), (.rbp, .lit 2730), (.r8, .var 26), (.r12, .var 36), (.r13, .lit 48), (.r15, .var 39)]
  words := [fw 16 (.var 21), fw 96 (.var 27)]
  ret := 2751

/-- `with_message` returned (directive 2751). -/
def atB1 : Cut2 where
  i := 2751
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 88 (.var 20)]
  ret := 2758

/-- The copy's buffer is allocated (directive 2758), R12 its bytes. -/
def atB2 : Cut2 where
  i := 2758
  rs := [(17, 7840), (30, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.r12, .var 33)]
  words := [fw 96 (.var 27), ⟨1, 0, 8, .label "memcpy"⟩]
  labels := [(gotLabel "memcpy", 1)]
  ret := 2766

/-- The message is copied (directive 2766). -/
def atB3 : Cut2 where
  i := 2766
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 37), (.rbp, .var 31), (.r12, .label "memcpy"), (.r13, .lit 48), (.r15, .var 39)]
  words := [fw 16 (.var 21), fw 128 (.var 45), fw 176 (.var 26)]

sym_walk wB := run code jtE cutsE atB.i atB.S
sym_walk wL := run code jtE cutsE atL.i atL.S
sym_walk wD1 := run code jtE cutsE atD1.i atD1.S
sym_walk wD2 := run code jtE cutsE atD2.i atD2.S
sym_walk wF := run code jtE cutsE atF.i atF.S
sym_walk wT1 := run code jtE cutsE atT1.i atT1.S
sym_walk wP := run code jtE cutsE atP.i atP.S
sym_walk wD3 := run code jtE cutsE atD3.i atD3.S
sym_walk wT2 := run code jtE cutsE atT2.i atT2.S
sym_walk wA0 := run code jtE cutsE atA0.i atA0.S
sym_walk wA1 := run code jtE cutsE atA1.i atA1.S
sym_walk wA2 := run code jtE cutsE atA2.i atA2.S
sym_walk wA3 := run code jtE cutsE atA3.i atA3.S
sym_walk wA4 := run code jtE cutsE atA4.i atA4.S
sym_walk wB0 := run code jtE cutsE atB0.i atB0.S
sym_walk wB1 := run code jtE cutsE atB1.i atB1.S
sym_walk wB2 := run code jtE cutsE atB2.i atB2.S
sym_walk wB3 := run code jtE cutsE atB3.i atB3.S

end

end ProverAsm.Whir.Rec.Commit
