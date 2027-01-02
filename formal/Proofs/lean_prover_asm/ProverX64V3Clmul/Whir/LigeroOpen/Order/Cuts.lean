module

public import ProverX64V3Clmul.Whir.Open.Groups.Cuts
public meta import ProverX64V3Clmul.Whir.Open.Groups.Cuts

/-!
# `LigeroWitness::open`: the queries are sorted and made unique, the cuts

From directive 1077 `open` sorts a copy of its queries and drops equal neighbours, by the code that `CutTree::groups` has too (`ProverX64V3Clmul/Whir/Open/Groups`); only the registers differ, and the number of the queries stays in
the frame. So the facts of the cuts are those of `Groups/Facts.lean`, and the proofs follow it.

The code is taken as a function of its own that has no frame and makes no call. Region `1` is the word of `open`'s frame that has the number of the queries (ghost `2`), its address is ghost `3`. Ghost `19` is the block. In the loops
`21` and `22` are the counters or addresses that change, `24` the sort's end, and `25`, `26`, `30` the bases of the regions that the cut reads and writes.

The cuts: `c1077` fewer than 21 numbers, `c1112` after the library's sort; `c1188` the sort's loop, which puts two numbers in their places: `c1194`, `c1198`, `c1206` the first one, `c1214`, `c1218`, `c1181` the second;
`c1114` the scan for two equal neighbours; `c1134`, `c1156`, `c1164`, `c1166`, `c1170` its second part; `c1148` the end.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.Groups (elt)

set_option Elab.async false

@[expose] public section

/-- What holds at every cut. -/
def L : Lay where
  F := 0
  ro := [(3, 8)]
  words := [⟨1, 0, 8, .var 2⟩]

/-- A cut at directive `i`. -/
def cut (i : Nat) (rb ow : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (aliases : List (Sym × Nat × Int)) : Cut2 := L.cut i [] rb ow regs [] (aliases := (.var 3, 1, 0) :: aliases)

/-- The registers that stay. -/
def R : List (Reg64 × Sym) :=
  [(.rsp, .bin .add .W64 (.var 3) (.lit 18446744073709551584)), (.r14, .var 19), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r15, .var 15)]

def c1077 : Cut2 := cut 1077 [] [(19, 16)] (R ++ [(.rsi, .var 2)]) [(.var 19, 2, 0)]

def c1112 : Cut2 := cut 1112 [] [] R []

/-- The sort's loop: the address of the next number in RAX, with its successor's in RDX and the end's in RCX. -/
def S : List (Reg64 × Sym) := R ++ [(.rax, .var 21), (.rdx, .var 22), (.rcx, .var 24)]

def c1188 : Cut2 := cut 1188 [(25, 24)] [] S [(.var 21, 2, 8)]

/-- A number is being inserted: its place in R9, the number before it in RDI, the number in RSI. -/
def cIns (i : Nat) : Cut2 := cut i [] [(25, 8)] (S ++ [(.r9, .var 26), (.rdi, .var 27), (.rsi, .var 28)]) [(.var 26, 2, 0)]

/-- The number before its new place is read. -/
def cPrev (i : Nat) : Cut2 := cut i [(25, 8)] [] (S ++ [(.r9, .var 26), (.r8, .var 29), (.rsi, .var 28)]) [(.var 26, 2, 16)]

def c1194 : Cut2 := cIns 1194
def c1198 : Cut2 := cPrev 1198
def c1214 : Cut2 := cIns 1214
def c1218 : Cut2 := cPrev 1218

def c1206 : Cut2 := cut 1206 [(30, 16)] [(25, 8)] (S ++ [(.r8, .var 29), (.rsi, .var 28)]) [(.var 21, 2, 0), (.var 29, 3, 0)]

def c1181 : Cut2 := cut 1181 [] [(25, 8)] (S ++ [(.r8, .var 29), (.rsi, .var 28)]) [(.var 29, 2, 0)]

def c1114 : Cut2 := cut 1114 [(25, 16)] [] (R ++ [(.rdx, .var 21)]) [(elt 19 21, 2, 8)]

def c1134 : Cut2 := cut 1134 [] [(25, 24)] (R ++ [(.r8, .var 21), (.rax, .var 22), (.rcx, .var 31), (.rdx, .var 32)]) [(elt 19 21, 2, 8), (elt 19 22, 2, 16)]

/-- `dedup`'s second part: the next place in R8, the next number in RAX. -/
def D : List (Reg64 × Sym) := R ++ [(.r8, .var 21), (.rax, .var 22)]

def c1156 : Cut2 := cut 1156 [(25, 8), (26, 16)] [] D [(elt 19 21, 2, 8), (elt 19 22, 3, 0)]

def c1164 : Cut2 := cut 1164 [] [(25, 8)] (D ++ [(.rcx, .var 28)]) [(elt 19 21, 2, 0)]

def c1166 : Cut2 := cut 1166 [(25, 8), (26, 8)] [] D [(elt 19 21, 2, 8), (elt 19 22, 3, -8)]

def c1170 : Cut2 := cut 1170 [] [(25, 8)] (D ++ [(.rcx, .var 28)]) [(elt 19 21, 2, 0)]

def c1148 : Cut2 := cut 1148 [] [] (R ++ [(.r8, .var 21)]) []

/-- The cuts at which the walks stop. -/
def cuts : List Nat := [1114, 1134, 1148, 1156, 1164, 1166, 1170, 1181, 1188, 1194, 1198, 1206, 1214, 1218]

end

end ProverX64V3Clmul.Whir.LigeroOpen.Order
