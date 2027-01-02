module

public import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public meta import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `LigeroWitness::open`: the join of the tokens, the frees and the return, the cuts and the walks

From `c960`: the tokens' list becomes an iterator in the frame, and `from_iter` joins the tokens (`c975`); the blocks that are needed no more are freed (`c979`, `c984`, `c989`, `c990`, `c999`, `c1003`, `c1008`), and the result is written (from `c990`).

Ghosts: `51`, `52` and `53` the capacity, the buffer and the length of the joined bytes.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)

set_option Elab.async false

@[expose] public section

/-- The words of the end: the joined bytes' too. -/
def WEnd : List Write := [fw 352 (.var 51), fw 360 (.var 52), fw 368 (.var 53), fw 40 (.var 34), fw 248 (.var 33), fw 88 (.var 36)] ++ WE

def c975 : Cut2 := L.cut 975 [] [] [] [(.rsp, .ptr 0 8), (.rbx, .var 25), (.r14, .var 38), (.r15, .var 37)] WEnd (ret := 979)
def c979 : Cut2 := L.cut 979 [] [] [] [(.rsp, .ptr 0 8), (.rbx, .var 25), (.r15, .var 37)] WEnd (ret := 984)
def c984 : Cut2 := L.cut 984 [] [] [] [(.rsp, .ptr 0 8), (.rbx, .var 25)] WEnd (ret := 989)
def c989 : Cut2 := L.cut 989 [] [] [] [(.rsp, .ptr 0 8), (.rbx, .var 25)] WEnd
def c990 : Cut2 := L.cut 990 [] [] [(5, 48)] [(.rsp, .ptr 0 8), (.rbx, .var 25)] WEnd (aliases := [(.var 5, 4, 0)])
/-- The result is written. -/
def c999 : Cut2 := L.cut 999 [] [] [] [(.rsp, .ptr 0 8), (.rbx, .var 25)] WE (ret := 1003)
def c1003 : Cut2 := L.cut 1003 [] [] [] [(.rsp, .ptr 0 8)] WE (ret := 1008)
def c1008 : Cut2 := L.cut 1008 [] [] [] [(.rsp, .ptr 0 8)] []

sym_walk w960 := run code (jumpTable code) [] c960.i c960.S
sym_walk w975 := run code (jumpTable code) [979] c975.i c975.S
sym_walk w979 := run code (jumpTable code) [984] c979.i c979.S
sym_walk w984 := run code (jumpTable code) [989] c984.i c984.S
sym_walk w989 := run code (jumpTable code) [990] c989.i c989.S
sym_walk w990 := run code (jumpTable code) [999] c990.i c990.S
sym_walk w999 := run code (jumpTable code) [1003] c999.i c999.S
sym_walk w1003 := run code (jumpTable code) [1008] c1003.i c1003.S
sym_walk w1008 := run code (jumpTable code) [] c1008.i c1008.S

/-! ## The edges' checks -/

def m960 : List (Nat × Nat × Nat) := [(0, 360, 51), (0, 368, 52), (0, 376, 53)]

end

end ProverX64V3Clmul.Whir.LigeroOpen
