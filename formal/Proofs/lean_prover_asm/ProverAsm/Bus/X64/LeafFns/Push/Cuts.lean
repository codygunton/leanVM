module

public import ProverAsm.Bus.X64.LeafFns.Contract
public import ProverAsm.Bus.X64.LeafFns.Kit
public import ProverAsm.Bus.X64.LeafFns.Mul
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafPushTerms
public meta import ProverAsm.Bus.X64.LeafFns.Kit
public meta import ProverAsm.Bus.X64.LeafFns.Mul
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafPushTerms
import ProverAsm.Heavy

/-!
# `leaf::push_terms`: its cuts and their checks

The regions: the frame of 112 bytes, the `Vec`'s header at RCX, the constant at R8, `w` at RSI, the coordinate at RDI, the jump table and the nibble table, the last four read only. The entry (0) jumps
on the coordinate's tag to its arm. Every arm but `Const` and `Sum` calls `add_term`, which returns to 145, where the function returns. `Sum` loops over its terms (160), a recursive call
each, which returns to 167.
-/

namespace ProverAsm.Bus.X64.LeafFns.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LeafFns.Mul
open ProverX64V3Clmul.Bus.LeafPushTerms

set_option Elab.async false

@[expose] public section

def jtL : Label := ".LJTI383_0"
def nibL : Label := ".LCPI383_0"
def labs : List (Label × Nat) := [(jtL, 28), (nibL, 16)]

/-- The bytes of a coordinate that the code reads, by its tag. -/
def sz : Nat → Nat
  | 0 | 1 | 5 => 16
  | 2 => 24
  | 4 => 8
  | _ => 32

/-- The nibble table's words. -/
def nibW : List Write := [⟨6, 0, 8, .lit tab0⟩, ⟨6, 8, 8, .lit tab1⟩]

def rest (t : Nat) : List (Nat × Nat) := [(Reg64.rcx.idx, 24), (Reg64.r8.idx, 24), (Reg64.rsi.idx, 24), (Reg64.rdi.idx, sz t)]

def bd : List (Sym × Nat) := [alignFactAt 6 0 16]

/-- The entry, for a coordinate of tag `t`. -/
def e0 (t : Nat) : Cut2 := Cut2.entry 112 (rest t) labs nibW 0 [3, 4, 5, 6] bd

/-- It, the tag, the header and the constant known. -/
def e1 (t : Nat) : Cut2 := { e0 t with words := (e0 t).words ++ [⟨4, 0, 8, .lit t⟩] ++ ldW 1 [0, 8, 16] ++ ldW 2 [0, 8, 16] }

/-- The pushed registers, and the header and the constant: ghosts 30, 40, 33 and 53 to 55. -/
def wsH : List Write := [⟨0, 112, 8, .var 16⟩, ⟨0, 104, 8, .var Reg64.rbp.idx⟩, ⟨0, 96, 8, .var Reg64.r15.idx⟩,
    ⟨0, 88, 8, .var Reg64.r14.idx⟩, ⟨0, 80, 8, .var Reg64.r13.idx⟩, ⟨0, 72, 8, .var Reg64.r12.idx⟩,
    ⟨0, 64, 8, .var Reg64.rbx.idx⟩, ⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 40⟩, ⟨1, 16, 8, .var 33⟩, ⟨2, 0, 8, .var 53⟩, ⟨2, 8, 8, .var 54⟩, ⟨2, 16, 8, .var 55⟩]

def mk (t i ret : Nat) (regs : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := (e0 t).rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := wsH ++ nibW
  labels := (e0 t).labels
  ro := [3, 4, 5, 6]
  bounds := bd
  dirty := [(0, 0, 112), (1, 0, 24), (2, 0, 24)]
  ret := ret

/-- The registers of an arm and of the loop: `w`, the constant, the list, `public`. -/
def rsA : List (Reg64 × Sym) := [(.r15, .ptr 3 0), (.r14, .ptr 2 0), (.rbx, .ptr 1 0), (.r12, .var Reg64.rdx.idx)]

/-- The arms' directives, by tag. -/
def armI : Nat → Nat
  | 0 => 17
  | 1 => 127
  | 2 => 55
  | 3 => 91
  | 4 => 52
  | 5 => 132
  | _ => 154

def arm (t : Nat) : Cut2 := mk t (armI t) 145 (rsA ++ [(.rdi, .ptr 4 0), (.rbp, .var Reg64.rbp.idx), (.r13, .var Reg64.r13.idx)])

def done (t : Nat) : Cut2 := mk t 145 0 []

/-- The loop's head: the bytes left are ghost 20, the term is ghost 21. -/
def head : Cut2 := mk 6 160 167 (rsA ++ [(.r13, .var 20), (.rdi, .var 21)])
def next : Cut2 := mk 6 167 0 (rsA ++ [(.r13, .var 20), (.rbp, .var 21)])

def cuts : List Nat := [17, 52, 55, 91, 127, 132, 154, 145, 160, 167]
abbrev J := jumpTable code

sym_walk wE0 := run code J cuts (e1 0).i (e1 0).S
sym_walk wE1 := run code J cuts (e1 1).i (e1 1).S
sym_walk wE2 := run code J cuts (e1 2).i (e1 2).S
sym_walk wE3 := run code J cuts (e1 3).i (e1 3).S
sym_walk wE4 := run code J cuts (e1 4).i (e1 4).S
sym_walk wE5 := run code J cuts (e1 5).i (e1 5).S
sym_walk wE6 := run code J cuts (e1 6).i (e1 6).S
sym_walk w0 := run code J cuts (arm 0).i (arm 0).S
sym_walk w1 := run code J cuts (arm 1).i (arm 1).S
sym_walk w2 := run code J cuts (arm 2).i (arm 2).S
sym_walk w3 := run code J cuts (arm 3).i (arm 3).S
sym_walk w4 := run code J cuts (arm 4).i (arm 4).S
sym_walk w5 := run code J cuts (arm 5).i (arm 5).S
sym_walk w6 := run code J cuts (arm 6).i (arm 6).S
sym_walk wD0 := run code J [] (done 0).i (done 0).S
sym_walk wD1 := run code J [] (done 1).i (done 1).S
sym_walk wD2 := run code J [] (done 2).i (done 2).S
sym_walk wD3 := run code J [] (done 3).i (done 3).S
sym_walk wD4 := run code J [] (done 4).i (done 4).S
sym_walk wD5 := run code J [] (done 5).i (done 5).S
sym_walk wD6 := run code J [] (done 6).i (done 6).S
sym_walk wH := run code J cuts head.i head.S
sym_walk wN := run code J cuts next.i next.S

end

end ProverAsm.Bus.X64.LeafFns.Push
