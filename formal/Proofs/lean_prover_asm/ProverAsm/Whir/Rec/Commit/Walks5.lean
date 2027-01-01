module

public import ProverAsm.Whir.Rec.Commit.Walks3
public meta import ProverAsm.Whir.Rec.Commit.Walks3

/-!
# A level's next commitment: the walks of the out-of-domain value (x86-64)

The workers' slots from directive 2842 to 2944 (their block and their first words), the dispatch on one thread (3065), and from 3073 to 3209: the sum of the slots, and the value sent.

Ghosts: 23, 24 the two thread counts; 25 the number of slots; 26 their bytes, 27 their address; 28 the scalars of the polynomial; 29 the chunks; 40 to 42 the sum so far.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

def jtO : List (Nat × Nat) := [(2854, 6601), (2871, 7572), (2873, 2884), (2881, 2889), (2883, 2891), (2888, 2896), (2895, 7574), (2898, 2935), (2904, 2907), (2906, 2925), (2922, 2914), (2924, 2935), (2934, 2930),
  (2946, 8819), (2950, 6691), (2955, 3065), (2959, 3065), (3067, 3072), (3075, 3126), (3080, 3163), (3090, 3101), (3100, 3120), (3106, 3110), (3115, 3091), (3119, 3091), (3124, 3169), (3125, 3184), (3134, 3184),
  (3171, 3176), (3175, 3180), (3186, 3193)]

def cutsO : List Nat := [6601, 7572, 7574, 8819, 6691, 2896, 2914, 2925, 2930, 2935, 2960, 3065, 3072, 3101, 3120, 3169, 3184, 3193]

abbrev topoW : List Write := [⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩, ⟨1, 16, 4, .lit 0⟩]

/-- **The equality table is made** (block `_428`, directive 2842). -/
def atO0 : Cut2 where
  i := 2842
  rs := [(17, 7840), (30, 20), (31, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 512 (.var 28), ⟨2, 0, 8, .label "posix_memalign"⟩] ++ topoW
  labels := [(topoL, 1), (gotLabel "posix_memalign", 2)]
  ret := 2880

/-- `posix_memalign` returned (directive 2880). -/
def atO1 : Cut2 where
  i := 2880
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r15, .var 25)]
  words := [fw 3136 (.var 27)]

/-- Block `_436` (directive 2896): the slots' block at 16, their number in R15. -/
def atO2 : Cut2 where
  i := 2896
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 23), (.rbp, .var 24), (.r15, .var 25)]
  words := [fw 16 (.var 27)]

/-- The loop over four slots (directive 2914): RCX slots are done, RDX their last. Region `1`: the next four. -/
def atZ4 : Cut2 where
  i := 2914
  rs := [(17, 7840), (30, 512)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 32), (.rcx, .var 33), (.rdx, .var 34), (.rsi, .ptr 1 384)]
  words := []

/-- The last slots (directive 2925): RAX how many, RCX the first. -/
def atZ1 : Cut2 where
  i := 2925
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 32), (.rcx, .var 33)]
  words := [fw 16 (.var 27)]

/-- The loop over one slot (directive 2930). Region `1`: the slot. -/
def atZ : Cut2 where
  i := 2930
  rs := [(36, 8)]
  regs := [(.rax, .var 32), (.rcx, .var 33), (.rdx, .var 35)]
  words := []
  aliases := [(mkAdd64 (mkAdd64 (.var 33) (mkBin .mul .W64 (.var 35) (.lit 1))) (.lit 0), 0, 0)]

/-- **The slots are empty** (block `_444`, directive 2935). Region `2`: the thread's `IN_TASK`. -/
def atO3 : Cut2 where
  i := 2935
  rs := [(17, 7840), (30, 20), (31, 1)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 28), (.r15, .var 25)]
  words := [fw 8 (.ptr 2 0), fw 16 (.var 27), ⟨2, 0, 1, .lit 0⟩] ++ topoW
  labels := [(topoL, 1)]

/-- **One claim for all** (block `_469`, directive 3065): RBX the chunks. -/
def atI : Cut2 where
  i := 3065
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 29)]
  words := []
  ret := 3072

/-- **The chunks are done** and `IN_TASK` is clear again (directive 3074). -/
def atO4 : Cut2 where
  i := 3074
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 26), (.r15, .var 25)]
  words := [fw 16 (.var 27), fw 96 (.var 37)]

/-- The sum over two slots (directive 3101): RAX the first. Region `1`: the two slots, each its tag and its three words. -/
def atS2 : Cut2 where
  i := 3101
  rs := [(17, 7840), (30, 256)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.rcx, .var 33), (.r11, .var 41), (.rbp, .var 40), (.r13, .var 42)]
  words := [⟨1, 0, 1, .var 50⟩, ⟨1, 8, 8, .var 51⟩, ⟨1, 16, 8, .var 52⟩, ⟨1, 24, 8, .var 53⟩, ⟨1, 128, 1, .var 54⟩, ⟨1, 136, 8, .var 55⟩, ⟨1, 144, 8, .var 56⟩, ⟨1, 152, 8, .var 57⟩]

/-- After the loop (directive 3120). -/
def atS : Cut2 where
  i := 3120
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 43), (.r14, .var 26), (.rbp, .var 40), (.r11, .var 41), (.r13, .var 42)]
  words := [fw 96 (.var 37)]

/-- The last slot (directive 3169). Region `1`: the slot. -/
def atS1 : Cut2 where
  i := 3169
  rs := [(17, 7840), (30, 32)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r14, .var 40), (.r11, .var 41), (.r13, .var 42)]
  words := [⟨1, 0, 1, .var 50⟩, ⟨1, 8, 8, .var 51⟩, ⟨1, 16, 8, .var 52⟩, ⟨1, 24, 8, .var 53⟩]

/-- **The sum is made** (block `_492`, directive 3184): R14, R11, R13; RSI is not zero where there is a block to free. -/
def atE : Cut2 where
  i := 3184
  rs := [(17, 7840), (30, 8)]
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 37), (.r14, .var 40), (.r11, .var 41), (.r13, .var 42)]
  words := [fw 16 (.var 27), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ret := 3191

/-- The slots' block is free (directive 3191). -/
def atE1 : Cut2 where
  i := 3191
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 41), (.rbp, .var 40)]
  words := []

/-- Block `_494` (directive 3193). -/
def atE2 : Cut2 where
  i := 3193
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 40), (.r11, .var 41), (.r13, .var 42), (.r15, .ptr 0 3144)]
  words := [fw 7824 (.var 24)]
  ret := 3201

/-- `observe` returned (directive 3201). -/
def atE3 : Cut2 where
  i := 3201
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 40), (.r13, .var 42), (.r15, .ptr 0 3144)]
  words := [fw 1944 (.var 41), fw 7824 (.var 24)]
  ret := 3208

/-- `send` returned (directive 3208). -/
def atE4 : Cut2 where
  i := 3208
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 7824 (.var 24)]
  ret := 3210

sym_walk wO0 := run code jtO cutsO atO0.i atO0.S
sym_walk wO1 := run code jtO cutsO atO1.i atO1.S
sym_walk wO2 := run code jtO cutsO atO2.i atO2.S
sym_walk wZ4 := run code jtO cutsO atZ4.i atZ4.S
sym_walk wZ1 := run code jtO cutsO atZ1.i atZ1.S
sym_walk wZ := run code jtO cutsO atZ.i atZ.S
sym_walk wO3 := run code jtO cutsO atO3.i atO3.S
sym_walk wI := run code jtO cutsO atI.i atI.S
sym_walk wO4 := run code jtO cutsO atO4.i atO4.S
sym_walk wS2 := run code jtO cutsO atS2.i atS2.S
sym_walk wS := run code jtO cutsO atS.i atS.S
sym_walk wS1 := run code jtO cutsO atS1.i atS1.S
sym_walk wE := run code jtO cutsO atE.i atE.S
sym_walk wE1 := run code jtO cutsO atE1.i atE1.S
sym_walk wE2 := run code jtO cutsO atE2.i atE2.S
sym_walk wE3 := run code jtO cutsO atE3.i atE3.S
sym_walk wE4 := run code jtO (3209 :: cutsO) atE4.i atE4.S

end

end ProverAsm.Whir.Rec.Commit
