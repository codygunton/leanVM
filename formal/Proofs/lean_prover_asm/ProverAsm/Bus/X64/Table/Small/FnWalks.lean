module

public import ProverAsm.Bus.X64.Table.Small.Call
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure0Closure0Closure0
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure2Closure0
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure3Closure0
public import Bridge.ProverX64V3Clmul.Code.Bus.MessageSmallClosure4
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure0Closure0Closure0
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure2Closure0
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure3Closure0
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageSmallClosure4
public meta import ProverAsm.Bus.X64.Table.Small.GrpTabs
import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `message_small`'s rows: the walks

`array::try_from_fn` makes the eight scalars of one padded row: for `i` from `0` it calls a closure while `i` is below `half`, and the rest are zero. Its walks
go from one call's return to the next call or to the function's return. Each of the three closures is one walk.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term)
open ProverAsm.Bus.X64.Table.Fold (fL)

@[expose] public section

abbrev fnCode : List Directive := ProverX64V3Clmul.Bus.Closure0Closure0Closure0.code

/-- The offsets of the frame where `try_from_fn` stores 16 aligned bytes. -/
def fnAl : List (Sym × Nat) := [8, 40, 88, 136, 184].map (alignFactAt 0 · 16)

/-- `try_from_fn` after a call: its frame, the result, and the word with the number of rows. -/
def fnP : Ph where
  sizes := [296, 192, 8]
  ro := [2]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r12, .ptr 2 0)]
  bounds := fnAl
  lim := [(0, 0, 256), (1, 0, 192)]

/-- At its entry: its three arguments and the vtable's slot are read, too. -/
def fnE : Ph where
  sizes := [296, 192, 8, 24, 8]
  ro := [2, 3, 4]
  regs := [(.rsp, .ptr 0 288), (.rdi, .ptr 1 0), (.rsi, .ptr 3 0)]
  words := [⟨3, 0, 8, .ptr 2 0⟩, ⟨3, 16, 8, .ptr 4 (-40)⟩]
  bounds := fnAl
  lim := [(0, 0, 288), (1, 0, 192)]

/-- The address of the scalar `i` of the rows whose address is the environment's first word. -/
def rowAt (i : Sym) : Sym := .bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.bin .add .W64 i (.bin .mul .W64 i (.lit 2))) (.lit 8))

/-- A closure: the frame of `try_from_fn`, the closure's environment, the scalar that it reads, and the word `half`. -/
def clP (al : Sym) (words : List Write) : Ph where
  sizes := [296, 16, 24, 8]
  ro := [1, 2, 3]
  regs := [(.rsp, .ptr 0 0), (.rdi, .ptr 0 8), (.rsi, .ptr 1 0)]
  words := words
  aliases := [(al, 2, 0)]
  lim := [(0, 8, 32)]

end

sym_walk fn0 := run fnCode (jumpTable fnCode) [] 0 (fnE.S [])
sym_walk fn1 := run fnCode (jumpTable fnCode) [] 17 (fnP.S [])
sym_walk fn2 := run fnCode (jumpTable fnCode) [] 27 (fnP.S [])
sym_walk fn3 := run fnCode (jumpTable fnCode) [] 37 (fnP.S [])
sym_walk fn4 := run fnCode (jumpTable fnCode) [] 47 (fnP.S [])

/-! The closures: `v[i]`, `v[half + i]`, `eqr[i]`. -/

@[expose] public section

abbrev loCode : List Directive := ProverX64V3Clmul.Bus.Closure2Closure0.code
abbrev hiCode : List Directive := ProverX64V3Clmul.Bus.Closure3Closure0.code
abbrev eqCode : List Directive := ProverX64V3Clmul.Bus.MessageSmallClosure4.code

end

sym_walk cl0 := run loCode (jumpTable loCode) [] 0 ((clP (rowAt (.reg .rdx)) []).S [])
sym_walk cl1 := run hiCode (jumpTable hiCode) [] 0 ((clP (rowAt (.bin .add .W64 (.load 3 0 8) (.reg .rdx))) [⟨1, 8, 8, .ptr 3 0⟩]).S [])
sym_walk cl2 := run eqCode (jumpTable eqCode) [] 0 ((clP (rowAt (.reg .rdx)) []).S [])

end ProverAsm.Bus.X64.Table.Small
