module

public import ProverX64V3Clmul.Whir.Open.Groups.Cuts
public meta import ProverX64V3Clmul.Whir.Open.Groups.Cuts

/-!
# The opened leaves are sorted and made unique: the cuts (x86-64)

From directive 6963 the recursive prover sorts a copy of the queries and drops equal neighbours, by the code that `CutTree::groups` has too (`ProverX64V3Clmul/Whir/Open/Groups`); only the registers differ, and the number of
the queries stays in the frame. So the facts of the cuts are those of `Groups/Facts.lean`, and the proofs follow it.

The code is taken as a function of its own, entered with RSP 88 bytes above the one that it has. Its frame (region `0`, ghost `17`) is the callee's return slot and the first 96 bytes of the real frame, of which it
knows the word 80, the number of the queries (ghost `2`), and the words that must stay: 8 to 32 and 48 to 72 (ghosts `8` to `15`), and 88 (ghost `16`). Region `1` is `malloc`'s GOT slot, as there; no code here reads it. Ghost `19` is the block. In the loops `21` and `22` are the counters or addresses that change, `24` the sort's end, and `25`, `26`, `30` the bases of the regions that the cut reads and writes.

The cuts: `c6963` the copy is made, `c7508` after the library's sort; `c7142` the sort's loop, which puts two numbers in their places: `c7148`, `c7153`, `c7160` the first one, `c7168`, `c7173`, `c7135` the second;
`c7069` the scan for two equal neighbours; `c7087`, `c7109`, `c7117`, `c7120`, `c7123` its second part; `c7102` the end.
-/

namespace ProverAsm.Whir.Rec.OpenFirst.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.Groups (elt)

set_option Elab.async false

@[expose] public section

/-- What holds at every cut. -/
def L : Lay where
  F := 96
  ro := [(18, 8)]
  words := [⟨0, 88, 8, .var 2⟩, ⟨0, 16, 8, .var 8⟩, ⟨0, 24, 8, .var 9⟩, ⟨0, 32, 8, .var 10⟩, ⟨0, 40, 8, .var 11⟩, ⟨0, 56, 8, .var 12⟩, ⟨0, 64, 8, .var 13⟩, ⟨0, 72, 8, .var 14⟩, ⟨0, 80, 8, .var 15⟩,
    ⟨0, 96, 8, .var 16⟩]

/-- The registers that stay. -/
def R : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 19), (.r14, .var 3)]

def c6963 : Cut2 := L.cut 6963 [] [] [(19, 16)] R [] (aliases := [(.var 19, 2, 0)]) (ret := 7508)

def c7508 : Cut2 := L.cut 7508 [] [] [] R []

/-- The sort's loop: the address of the next number in RAX, with its successor's in RDX and the end's in RCX. -/
def S : List (Reg64 × Sym) := R ++ [(.rax, .var 21), (.rdx, .var 22), (.rcx, .var 24)]

def c7142 : Cut2 := L.cut 7142 [] [(25, 24)] [] S [] (aliases := [(.var 21, 2, 8)])

/-- A number is being inserted: its place in R9, the number before it in RDI, the number in RSI. -/
def cIns (i : Nat) : Cut2 := L.cut i [] [] [(25, 8)] (S ++ [(.r9, .var 26), (.rdi, .var 27), (.rsi, .var 28)]) [] (aliases := [(.var 26, 2, 0)])

/-- The number before its new place is read. -/
def cPrev (i : Nat) : Cut2 := L.cut i [] [(25, 8)] [] (S ++ [(.r9, .var 26), (.r8, .var 29), (.rsi, .var 28)]) [] (aliases := [(.var 26, 2, 16)])

def c7148 : Cut2 := cIns 7148
def c7153 : Cut2 := cPrev 7153
def c7168 : Cut2 := cIns 7168
def c7173 : Cut2 := cPrev 7173

def c7160 : Cut2 := L.cut 7160 [] [(30, 16)] [(25, 8)] (S ++ [(.r8, .var 29), (.rsi, .var 28)]) [] (aliases := [(.var 21, 2, 0), (.var 29, 3, 0)])

def c7135 : Cut2 := L.cut 7135 [] [] [(25, 8)] (S ++ [(.r8, .var 29), (.rsi, .var 28)]) [] (aliases := [(.var 29, 2, 0)])

def c7069 : Cut2 := L.cut 7069 [] [(25, 16)] [] (R ++ [(.rdi, .var 21)]) [] (aliases := [(elt 19 21, 2, 8)])

def c7087 : Cut2 := L.cut 7087 [] [] [(25, 24)] (R ++ [(.rdi, .var 21), (.rax, .var 22), (.rcx, .var 31)]) [] (aliases := [(elt 19 21, 2, 8), (elt 19 22, 2, 16)])

/-- `dedup`'s second part: the next place in RDI, the next number in RAX. -/
def D : List (Reg64 × Sym) := R ++ [(.rdi, .var 21), (.rax, .var 22)]

def c7109 : Cut2 := L.cut 7109 [] [(25, 8), (26, 16)] [] D [] (aliases := [(elt 19 21, 2, 8), (elt 19 22, 3, 0)])

def c7117 : Cut2 := L.cut 7117 [] [] [(25, 8)] (D ++ [(.rcx, .var 28)]) [] (aliases := [(elt 19 21, 2, 0)])

def c7120 : Cut2 := L.cut 7120 [] [(25, 8), (26, 8)] [] D [] (aliases := [(elt 19 21, 2, 8), (elt 19 22, 3, -8)])

def c7123 : Cut2 := L.cut 7123 [] [] [(25, 8)] (D ++ [(.rcx, .var 28)]) [] (aliases := [(elt 19 21, 2, 0)])

def c7102 : Cut2 := L.cut 7102 [] [] [] (R ++ [(.rdi, .var 21)]) []

/-- The cuts at which the walks stop. -/
def cuts : List Nat := [7069, 7087, 7102, 7109, 7117, 7120, 7123, 7135, 7142, 7148, 7153, 7160, 7168, 7173]

end

end ProverAsm.Whir.Rec.OpenFirst.Order
