module

public import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public meta import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `LigeroWitness::open`: the cuts and the walks around the sort of the queries

`c368` after `malloc`, `c1294` before the end for want of memory; `c375` the queries are copied; `c1077` fewer than 21 are to be sorted, `c1310` and `c1112` the library sorted them; `c1148` they are sorted and each is there once. The code
from `c1077` and `c1112` to `c1148` is in `Order/`.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)

set_option Elab.async false

@[expose] public section

def WQ : List Write := fw 144 (.var 43) :: fw 80 (.var 27) :: (WG ++ WM)

/-- The registers that stay. -/
def RQ : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 22), (.r14, .var 38), (.r15, .var 37)]

def c368 : Cut2 := L.cut 368 [] [] [] [(.rsp, .ptr 0 8), (.rax, .var 38), (.rbx, .var 2), (.rbp, .var 22), (.r12, .var 50), (.r13, .lit 16), (.r15, .var 37)] WQ (ret := 375)
def c1294 : Cut2 := L.cut 1294 [] [] [] [(.rsp, .ptr 0 8)] [fw 40 (.var 34)] (ret := 1298)
def c375 : Cut2 := L.cut 375 [] [] [] (RQ ++ [(.rbx, .var 2), (.r13, .lit 16)]) WQ (ret := 1310)
def c1310 : Cut2 := L.cut 1310 [] [] [] RQ WQ
def c1112 : Cut2 := L.cut 1112 [] [] [] RQ WQ
def c1077 : Cut2 := L.cut 1077 [] [] [] (RQ ++ [(.rsi, .var 2)]) WQ
def c1148 : Cut2 := L.cut 1148 [] [] [] (RQ ++ [(.r8, .var 39)]) WQ

/-- The cuts at which these walks stop, and the places that no run comes to: `380` and `1061`. -/
def cutsQ : List Nat := [368, 375, 380, 385, 1061, 1077, 1112, 1148, 1294, 1310]

/-- The targets of the jumps of this code. -/
def jtQ : List (Nat × Nat) := [(361, 1060), (364, 379), (369, 1293), (376, 1073), (378, 382), (389, 395), (1076, 1307), (1146, 1155), (1150, 384), (1292, 37), (1302, 232), (1306, 391), (1310, 1111)]

sym_walk w356 := run code jtQ cutsQ c356.i c356.S

sym_walk w368 := run code jtQ cutsQ c368.i c368.S

sym_walk w1294 := run code jtQ cutsQ c1294.i c1294.S

sym_walk w375 := run code jtQ cutsQ c375.i c375.S

sym_walk w1310 := run code jtQ cutsQ c1310.i c1310.S

sym_walk w1148 := run code jtQ cutsQ c1148.i c1148.S

end

end ProverX64V3Clmul.Whir.LigeroOpen
