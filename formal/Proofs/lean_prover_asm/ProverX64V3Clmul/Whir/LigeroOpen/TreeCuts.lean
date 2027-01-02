module

public import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public meta import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `LigeroWitness::open`: the cuts and the walks of the local tree

The walk from `c242` is in `TreeLeaves.lean`.

`c242` after `malloc`; `c233` before the end for want of memory; `c259` the hasher's state is there, `c269` the leaves are hashed; `c275` a level is next, `c295` it is hashed; `c320` after `__rust_realloc`.

Ghosts: `51` the block, `52` the count of its nodes, `53` its bytes, `54` the cut; `55` the nodes of the last level, `56` its number, `57` twice the leaves.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)

set_option Elab.async false

@[expose] public section

/-- The words of the groups, and those that the local tree's code keeps. -/
def WL : List Write := [fw 40 (.var 34), fw 248 (.var 33), fw 208 (.var 35), fw 184 (.var 44), fw 80 (.var 27)] ++ WM
def WT : List Write := [fw 16 (.var 52), fw 160 (.var 54)] ++ WL

def c242 : Cut2 := L.cut 242 [] [] [] [(.rsp, .ptr 0 8), (.rax, .var 51), (.rbx, .var 25), (.rbp, .var 22), (.r12, .var 53), (.r13, .lit 16), (.r14, .var 44)] WT

/-- The words of the hasher's state in the frame. -/
def WZ : List Write := (List.range 25).map fun i ↦ fw (392 + 8 * i) (.lit 0)
def c259 : Cut2 := L.cut 259 [] [] [] [(.rsp, .ptr 0 8), (.rax, .lit 384), (.rbx, .var 25), (.rbp, .var 22), (.r14, .var 44), (.r15, .var 51)] (fw 24 (.var 53) :: (WZ ++ WT)) (ret := 269)
def c233 : Cut2 := L.cut 233 [] [] [] [(.rsp, .ptr 0 8), (.rdi, .lit 1)] [fw 40 (.var 34)] (ret := 236)
def c269 : Cut2 := L.cut 269 [] [] [] [(.rsp, .ptr 0 8), (.rbp, .var 22), (.r14, .var 44), (.r15, .var 51)] (fw 24 (.var 53) :: WT)

/-- The registers of the loop over the levels. -/
def RT : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 22), (.rbx, .var 55), (.r12, .label ".Lanon.8452a034753561ef8dfe2924a1481160.226"), (.r13, .var 56), (.r14, .var 57), (.r15, .var 51)]
def c275 : Cut2 := L.cut 275 [] [] [] RT (fw 24 (.var 53) :: WT) (ret := 295)
def c295 : Cut2 := L.cut 295 [] [] [] RT (fw 24 (.var 53) :: WT) (ret := 320)
def c320 : Cut2 := L.cut 320 [] [] [] [(.rsp, .ptr 0 8), (.rax, .var 36), (.rbp, .var 22), (.rbx, .var 37), (.r13, .lit 16)] WL (ret := 326)

/-- The cuts at which these walks stop, and the places that no run comes to: `231`, `348`, `1052`, `1068`. -/
def cutsT : List Nat := [231, 233, 242, 259, 269, 275, 295, 320, 348, 356, 1052, 1068]

/-- The targets of the jumps of this code. -/
def jtT : List (Nat × Nat) := [(209, 1051), (217, 355), (220, 355), (230, 237), (236, 1298), (243, 1300), (248, 1067), (296, 274), (302, 307), (306, 355), (310, 327), (312, 347), (322, 353), (326, 1298), (329, 353), (335, 183), (340, 333), (341, 1277), (346, 1020), (1302, 232)]

sym_walk w193 := run code jtT cutsT c193.i c193.S

sym_walk w259 := run code jtT cutsT c259.i c259.S

sym_walk w233 := run code jtT cutsT c233.i c233.S

sym_walk w269 := run code jtT cutsT c269.i c269.S

sym_walk w275 := run code jtT cutsT c275.i c275.S

sym_walk w295 := run code jtT cutsT c295.i c295.S

sym_walk w320 := run code jtT cutsT c320.i c320.S

end

end ProverX64V3Clmul.Whir.LigeroOpen
