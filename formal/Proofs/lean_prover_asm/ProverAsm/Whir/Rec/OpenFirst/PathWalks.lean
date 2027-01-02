module

public import ProverAsm.Whir.Rec.OpenFirst.GroupWalks
public meta import ProverAsm.Whir.Rec.OpenFirst.GroupWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: the loop over the tree's levels, the walks (x86-64)

Directives 3977 to 4284: the list of the tokens becomes a `Vec` (at 1168), and for each level of the tree, from the leaves up (4010):

- for each known node (4053) its sibling is searched among the known nodes (4064, 4074). One that is not known is a node of the tree (4101) or, below the tree's cut, of the local tree, in the group that a second
  search finds (4089, 4109). Its digest goes to a new block (4123), and the block to the list (4037), which grows where it is full (4135);
- the known nodes become their parents, in place: of two siblings the second one is dropped (4137 to 4222), and each number is halved, 16 a turn (4243), 4 a turn (4269) or one by one (4278).

`pI`: what holds at directive `I`. Region `0` is the frame with the stack argument, the others parts of held blocks (ghosts from `60` on).
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The cuts where the walks stop. -/
def pcuts : List Nat := [4001, 4003, 4010, 4037, 4049, 4053, 4064, 4074, 4089, 4109, 4120, 4126, 4137, 4144, 4157, 4160, 4170, 4176, 4185, 4188, 4198, 4206, 4223, 4243, 4269, 4278, 4284, 9067, 9097, 9100, 9111, 9116]

def pjt : List (Nat × Nat) := [(3985, 4284), (4000, 4010), (4009, 4284), (4012, 4001), (4036, 4053), (4052, 4137), (4057, 4060), (4059, 4074), (4073, 4064), (4076, 4049), (4078, 4100), (4083, 4106), (4085, 9100), (4098, 4089), (4099, 4109), (4103, 9116), (4105, 4120), (4111, 9097), (4118, 9111), (4125, 9067), (4132, 4037), (4136, 4037), (4143, 4223), (4147, 4154), (4152, 4170), (4153, 4223), (4159, 4215), (4165, 4157), (4169, 4219), (4175, 4185), (4180, 4183), (4187, 4198), (4190, 4001), (4193, 4223), (4197, 4188), (4203, 4206), (4211, 4194), (4214, 4194), (4218, 4221), (4228, 4278), (4233, 4236), (4235, 4263), (4258, 4243), (4260, 4003), (4262, 4278), (4275, 4269), (4277, 4003), (4282, 4278), (4283, 4003), (9071, 9498), (9078, 8925), (9081, 9087), (9096, 9498), (9110, 9498), (9122, 9498)]

/-- The address of word `i` at `b`. -/
def pw (b i : NativeRustcX64.Sym) : NativeRustcX64.Sym := .bin .add .W64 b (.bin .mul .W64 i (.lit 8))

def p3977 : Cut2 := tB 3977 [] [(.rbp, .var 18), (.r8, .var 19), (.r10, .var 20)] [520, 3136, 3144, 48, 1640, 440] [] [] [1168]
def p4010 : Cut2 := tB 4010 [] [(.rbp, .var 18), (.r8, .var 19), (.r10, .var 20)] [16, 520, 872, 440] [] []

/-- The registers that stay over the siblings' turns: the known nodes, their number, the cut, the turn's node, the end. -/
def rP : List (Reg64 × NativeRustcX64.Sym) := [(.rbp, .var 18), (.r8, .var 19), (.r10, .var 20), (.r15, .var 21), (.r9, .var 22)]
def p4053 : Cut2 := tB 4053 [8] rP [] [⟨1, 0, 8, .var 40⟩] [(.var 21, 1, 0)]
/-- The search among the known nodes: RCX is its start, RAX its length, RBX the sibling. -/
def p4064 : Cut2 := tB 4064 [8] (rP ++ [(.rbx, .var 23), (.rcx, .var 24), (.rax, .var 25)]) [] [⟨1, 0, 8, .var 40⟩] [(pw (.var 18) (.bin .add .W64 (.bin .shr .W64 (.var 25) (.lit 1)) (.var 24)), 1, 0)]
def p4074 : Cut2 := tB 4074 [8] (rP ++ [(.rbx, .var 23), (.rcx, .var 24)]) [16, 40, 248, 200, 224, 216, 208] [⟨1, 0, 8, .var 40⟩] [(pw (.var 18) (.var 24), 1, 0)]
/-- The search among the groups: RCX is its start, RDX its length, RAX the group, R8 the list, R9 the logarithm of a group's nodes. -/
def p4089 : Cut2 := tB 4089 [8] [(.rbp, .var 18), (.r15, .var 21), (.rbx, .var 23), (.rcx, .var 24), (.rdx, .var 25), (.rax, .var 26), (.r8, .var 27), (.r9, .var 28)] [] [⟨1, 0, 8, .var 40⟩]
  [(pw (.var 27) (.bin .add .W64 (.bin .shr .W64 (.var 25) (.lit 1)) (.var 24)), 1, 0)]
def p4109 : Cut2 := tB 4109 [8] [(.rbp, .var 18), (.r15, .var 21), (.rbx, .var 23), (.rcx, .var 24), (.rax, .var 26), (.r8, .var 27), (.r9, .var 28)] [176, 128, 120, 168] [⟨1, 0, 8, .var 40⟩] [(pw (.var 27) (.var 24), 1, 0)]
/-- The node is at `32 · RBX` from R12. -/
def p4120 : Cut2 where
  i := 4120
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 19), (.r15, .var 20), (.rbx, .var 21), (.r12, .var 22)]
  words := [⟨1, 0, 8, .label "malloc"⟩]
  labels := [("malloc@GOTPCREL", 1)]
  ret := 4124
def p4124 : Cut2 := tB 4124 [] [(.rax, .var 19), (.rbp, .var 18), (.r15, .var 21), (.rbx, .var 23), (.r12, .var 24)] [] [] []
/-- The digest's block is there. -/
def p4126 : Cut2 := tB 4126 [32, 32] [(.rax, .var 19), (.rbp, .var 18), (.r15, .var 21), (.rbx, .var 23), (.r12, .var 24)] [1184, 1168] []
  [(.bin .add .W64 (.var 24) (.bin .shl .W64 (.var 23) (.lit 5)), 1, 0), (.var 19, 2, 0)] (ret := 4136)
/-- `grow_one` returned. -/
def p4136 : Cut2 := tB 4136 [] [(.rbp, .var 18), (.r15, .var 21), (.rbx, .var 23), (.r13, .var 19)] [] [] []
/-- The digest's block, at R13, goes to the list, at place RBX. -/
def p4037 : Cut2 := tB 4037 [24] [(.rbp, .var 18), (.r15, .var 21), (.rbx, .var 23), (.r13, .var 19)] [1176, 48, 96, 560] []
  [(.bin .add .W64 (.var 2176) (.bin .mul .W64 (.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 23) (.lit 2))) (.lit 8)), 1, 0)]
def p4049 : Cut2 := tB 4049 [] rP [] [] []
def p9067 : Cut2 := tB 9067 [] [] [] [] [] (ret := 9071)

/-- The siblings are done. -/
def p4137 : Cut2 := tB 4137 [] [(.rbp, .var 18), (.r8, .var 19)] [7824, 72] [] []
/-- The registers that stay while the nodes' siblings are dropped. -/
def rD : List (Reg64 × NativeRustcX64.Sym) := [(.rbp, .var 18), (.r8, .var 19), (.r15, .var 20), (.rbx, .var 21)]
def p4144 : Cut2 := tB 4144 [16] rD [] [⟨1, 0, 8, .var 40⟩, ⟨1, 8, 8, .var 41⟩] [(.var 18, 1, 0)]
/-- The search for the first two siblings. -/
def p4157 : Cut2 := tB 4157 [] (rD ++ [(.rdx, .var 22), (.rcx, .var 23)]) [360] [] []
def p4160 : Cut2 := tB 4160 [16] (rD ++ [(.rdx, .var 22), (.rcx, .var 23)]) [] [⟨1, 0, 8, .var 40⟩, ⟨1, 8, 8, .var 41⟩] [(pw (.var 18) (.var 22), 1, -8)]
/-- RDX nodes are read and RAX are kept. -/
def p4170 : Cut2 := tB 4170 [] (rD ++ [(.rdx, .var 22), (.rax, .var 23)]) [] [] []
/-- The regions of a step: the two places at the end of the kept nodes, and the node that is read. -/
def wD : List Write := [⟨1, 0, 8, .var 40⟩, ⟨2, 0, 8, .var 41⟩]
def p4176 : Cut2 := tB 4176 [16, 8] (rD ++ [(.rdx, .var 22), (.rax, .var 23), (.rcx, .var 24)]) [] wD [(pw (.var 18) (.var 23), 1, 8), (pw (.var 18) (.var 22), 2, 0)]
def p4185 : Cut2 := tB 4185 [] (rD ++ [(.rdx, .var 22), (.rax, .var 23), (.rcx, .var 24)]) [] [] []
def p4198 : Cut2 := tB 4198 [16, 8] (rD ++ [(.rdx, .var 22), (.rax, .var 23)]) [] wD [(pw (.var 18) (.var 23), 1, 8), (pw (.var 18) (.var 22), 2, 0)]
def p4206 : Cut2 := tB 4206 [16, 8] (rD ++ [(.rdx, .var 22), (.rax, .var 23)]) [] wD [(pw (.var 18) (.var 23), 1, 8), (pw (.var 18) (.var 22), 2, -8)]
def p4188 : Cut2 := tB 4188 [] (rD ++ [(.rax, .var 23)]) [] [] []

/-- The registers that stay while the numbers are halved: RAX is their number, RCX their end. -/
def rH : List (Reg64 × NativeRustcX64.Sym) := [(.rbp, .var 18), (.rax, .var 19), (.r15, .var 20), (.rbx, .var 21), (.rcx, .var 22)]
def p4223 : Cut2 := tB 4223 [] rH [192] [] []
def p4243 : Cut2 := tB 4243 [128] (rH ++ [(.rdx, .var 23), (.rdi, .var 24), (.r9, .var 25), (.r8, .var 26)]) [] [] [(pw (.var 18) (.var 26), 1, 0)]
def p4269 : Cut2 := tB 4269 [32] (rH ++ [(.rdx, .var 23), (.rdi, .var 24), (.r9, .var 25), (.r8, .var 26)]) [] [] [(pw (.var 18) (.var 24), 1, 0)]
def p4278 : Cut2 := tB 4278 [8] (rH ++ [(.r9, .var 25)]) [] [] [(.var 25, 1, 0)]
/-- The level is done. -/
def p4003 : Cut2 := tB 4003 [] [(.rbp, .var 18), (.rax, .var 19), (.r15, .var 20), (.rbx, .var 21)] [16, 528] [] []

sym_walk q3977 := run code pjt [3978] p3977.i p3977.S
/-- The operand of the `tzcnt` at 3978. -/
def tzSrc : RegOrMem Width.W64 := .mem ⟨some (.reg .rsp), none, .int64 520⟩
/-- The state after this `tzcnt`, with its zero flag, which the executor leaves unknown. -/
def afterTz (v : NativeRustcX64.Sym) (S : SState) : SState := (S.setFlags ⟨none, some (.cmp .eq .W64 (.un .ctz .W64 v) (.lit 0)), none, none⟩).setReg .rax (some (.un .ctz .W64 v))
sym_walk q3979 := run code pjt pcuts 3979 (afterTz (.var (1000 + 520)) q3977.S0)
sym_walk q4010 := run code pjt pcuts p4010.i p4010.S
sym_walk q4053 := run code pjt pcuts p4053.i p4053.S
sym_walk q4064 := run code pjt pcuts p4064.i p4064.S
sym_walk q4074 := run code pjt pcuts p4074.i p4074.S
sym_walk q4089 := run code pjt pcuts p4089.i p4089.S
sym_walk q4109 := run code pjt pcuts p4109.i p4109.S
sym_walk q4120 := run code pjt pcuts p4120.i p4120.S
sym_walk q4124 := run code pjt pcuts p4124.i p4124.S
sym_walk q4126 := run code pjt pcuts p4126.i p4126.S
sym_walk q4136 := run code pjt pcuts p4136.i p4136.S
sym_walk q4037 := run code pjt pcuts p4037.i p4037.S
sym_walk q4049 := run code pjt pcuts p4049.i p4049.S
sym_walk q9067 := run code pjt pcuts p9067.i p9067.S
sym_walk q4137 := run code pjt pcuts p4137.i p4137.S
sym_walk q4144 := run code pjt pcuts p4144.i p4144.S
sym_walk q4157 := run code pjt pcuts p4157.i p4157.S
sym_walk q4160 := run code pjt pcuts p4160.i p4160.S
sym_walk q4170 := run code pjt pcuts p4170.i p4170.S
sym_walk q4176 := run code pjt pcuts p4176.i p4176.S
sym_walk q4185 := run code pjt pcuts p4185.i p4185.S
sym_walk q4198 := run code pjt pcuts p4198.i p4198.S
sym_walk q4206 := run code pjt pcuts p4206.i p4206.S
sym_walk q4188 := run code pjt pcuts p4188.i p4188.S
sym_walk q4223 := run code pjt pcuts p4223.i p4223.S
sym_walk q4243 := run code pjt pcuts p4243.i p4243.S
sym_walk q4269 := run code pjt pcuts p4269.i p4269.S
sym_walk q4278 := run code pjt pcuts p4278.i p4278.S
sym_walk q4003 := run code pjt pcuts p4003.i p4003.S

end

end ProverAsm.Whir.Rec.OpenFirst
