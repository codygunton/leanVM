module

public import ProverAsm.Commit.X64.Rows.SubsCuts

/-!
# `rows` of a codeword that keeps nothing: the cuts of `dedup`

`subs.dedup()` on the sorted numbers: a scan to the first number that is equal to the one before it, then a loop that
keeps one of each run, in place, two numbers a turn (one before it if their count is odd).

The cuts, with their directives:

- `cF` (310): the scan, at number `i` (ghost 28). It reads the numbers `i - 1` and `i`.
- `cX` (320): the number `i` (ghost 28) is equal to the one before it.
- `cO` (331): one number alone, the number `w + 1`; `w` (ghost 28) numbers are kept. It reads the numbers `w - 1` to `w + 1`
  and writes at `w`.
- `cH` (341): `w` numbers are kept (ghost 28) of the first `a` (ghost 29).
- `cL` (465): the head of the loop, which reads the number `a`. `cR` (470, 477) reads the number `a + 1`.
- `cC` (468, 471, 478): RCX is the number read (ghost 30). The code compares it with the last number kept, and keeps it if it
  is another one.
- `cE` (460): the end of a turn. `cZ` (344): the end; `w` numbers are kept.

Region 7 is the part of the numbers' block that a cut reads and writes. The other ghosts are those of `SubsCuts`.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps of `dedup`, each with its target. -/
def jtD : List (Nat × Nat) :=
  [(306, 344), (314, 320), (317, 310), (319, 344), (323, 344), (330, 341), (334, 337), (343, 465), (464, 344), (469, 474),
    (472, 460), (473, 480), (479, 460), (483, 460)]

def cutsD : List Nat := [310, 320, 331, 341, 344, 460, 465, 468, 470, 471, 477, 478]

/-- The registers that `dedup` keeps. -/
def dedupR : List (Reg64 × Sym) := (.rbx, .var 38) :: subsR

/-- A cut of `dedup` at directive `i` with no part of the block. -/
def dedupN (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := rs1
  regs := dedupR ++ regs
  words := pushW ++ planW ++ words
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := 1030

/-- A cut of `dedup` at directive `i` with `z` bytes of the block: ghost `j` is the index of a number, at the offset `o` of
the part. -/
def dedupB (i z j : Nat) (o : Int) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  { dedupN i regs words with
    rs := rs1 ++ [(33, z)]
    born := [7]
    aliases := [(.ptr 0 616, 6, 0), (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var j) (.lit 8)), 7, o)] }

/-- The numbers kept, on the frame. -/
def keptW : List Write := [⟨0, 16, 8, .var 28⟩]

def cF : Cut2 := dedupB 310 16 28 8 [(.rdx, .var 28)] []
def cX : Cut2 := dedupN 320 [(.rdx, .var 28), (.rax, .var 29)] []
def cO : Cut2 :=
  let c := dedupB 331 24 29 16 [(.rax, .var 29), (.r9, .var 28), (.rcx, .var 31), (.rdx, .var 32)] keptW
  { c with aliases := c.aliases ++ [(.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 28) (.lit 8)), 7, 8)] }
def cH : Cut2 := dedupN 341 [(.rax, .var 29), (.rcx, .var 31), (.rdx, .var 32)] keptW
def cZ : Cut2 := dedupN 344 [] keptW
def cE : Cut2 := dedupN 460 [(.rax, .var 29), (.rdx, .var 28)] []
def cL : Cut2 := dedupB 465 8 29 0 [(.rax, .var 29)] keptW
def cR (i : Nat) : Cut2 := dedupB i 8 29 (-8) [(.rax, .var 29), (.rdx, .var 28)] []
def cC (i : Nat) : Cut2 := dedupB i 16 28 8 [(.rax, .var 29), (.rdx, .var 28), (.rcx, .var 30)] []

end

end ProverAsm.Commit.X64.Rows
