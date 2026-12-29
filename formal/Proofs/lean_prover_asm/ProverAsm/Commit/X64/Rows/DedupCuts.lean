module

public import ProverAsm.Commit.X64.Rows.SubsCuts

/-!
# `rows` of a codeword that keeps nothing: the cuts of `subs.dedup()`

The code looks for the first duplicate (310), then moves each new number down (465), two a turn. A cut has at most one
window into the block (`Window`), so the code is cut between a load at the read position and the use of the last kept
number.

- `dA` (310): the search, at position ghost 28. `dB` (320): a duplicate there. `dC` (331): an odd number is left.
- `dE` (465): the head of the second loop, at position ghost 28, with ghost 29 numbers kept. `dF` (468): with the number
  read, ghost 30. `dG` (470, 477): the second number of the turn. `dH` (471, 478): with it read, ghost 30.
- `dZ` (344): the end, with ghost 29 numbers kept.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps of the code, each with its target. -/
def jtD : List (Nat × Nat) :=
  [(306, 344), (314, 320), (317, 310), (319, 344), (323, 344), (330, 341), (334, 337), (343, 465), (464, 344),
    (469, 474), (472, 460), (473, 480), (479, 460), (483, 460)]

def cutsD : List Nat := [310, 320, 331, 344, 465, 468, 470, 471, 477, 478]

/-- A cut of `dedup`. -/
def mkD (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (al : List (Sym × Nat × Int)) : Cut2 where
  i := i
  rs := rs1 ++ rs
  regs := (.rbx, .var 38) :: subsR ++ regs
  words := pushW ++ planW ++ words
  dirty := [(0, 0, 608)]
  born := if rs == [] then [] else [7]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := (.ptr 0 616, 6, 0) :: al
  ret := 0

/-- The address of word `a` of the block. -/
def slot (a : Sym) : Sym := .bin .add .W64 (.var 24) (.bin .mul .W64 a (.lit 8))

def dA : Cut2 := mkD 310 [(33, 16)] [(.rdx, .var 28)] [] [(slot (.var 28), 7, 8)]

def dB : Cut2 := mkD 320 [] [(.rdx, .var 28), (.rax, .bin .add .W64 (.var 28) (.lit 1))] [] []

def dC : Cut2 := mkD 331 [(33, 24)]
  [(.rax, .bin .add .W64 (.var 28) (.lit 1)), (.r9, .var 28), (.rdx, .var 31), (.rcx, .var 32)] []
  [(slot (.bin .add .W64 (.var 28) (.lit 1)), 7, 16), (slot (.var 28), 7, 8)]

def dE : Cut2 := mkD 465 [(33, 16)] [(.rax, .var 28)] [⟨0, 16, 8, .var 29⟩] [(slot (.var 28), 7, 0)]

def dF : Cut2 := mkD 468 [(33, 16)] [(.rax, .var 28), (.rdx, .var 29), (.rcx, .var 30)] [] [(slot (.var 29), 7, 8)]

def dG (i : Nat) : Cut2 := mkD i [(33, 16)] [(.rax, .var 28), (.rdx, .var 29)] [] [(slot (.var 28), 7, 0)]

def dH (i : Nat) : Cut2 :=
  mkD i [(33, 16)] [(.rax, .var 28), (.rdx, .var 29), (.rcx, .var 30)] [] [(slot (.var 29), 7, 8)]

def dZ : Cut2 := mkD 344 [] [] [⟨0, 16, 8, .var 29⟩] []

end

end ProverAsm.Commit.X64.Rows
