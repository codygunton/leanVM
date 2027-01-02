module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public import Bridge.ProverX64V3Clmul.Code.Commit.CutTreeGroups
public import Elf.X64.Sym.Cfg.Got
public meta import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public meta import Bridge.ProverX64V3Clmul.Code.Commit.CutTreeGroups
public meta import Elf.X64.Sym.Cfg.Got

/-!
# `CutTree::groups`: the cuts

The frame (region `0`, ghost `17`) has 64 bytes: the callee's return slot, 8 bytes that the code pushes for alignment, and the six saved registers; the return address is at `64`. Region `1`
(ghost `18`) is `malloc`'s GOT slot.

Entry ghosts that stay in registers: `2` the number of positions, `3` their address, `5` the result. Ghost `19` is the block, `23` the cut. In the loops `21` and `22` are the counters or addresses
that change, `24` the loop's end, and `25`, `26` the bases of the regions that the cut reads and writes.

The cuts: `c0` the entry, `c17` after `malloc`; `c43`, `c70`, `c101` the copy by sixteen, four and one; `c79` the copy is done; `c210` the sort's loop, which puts two numbers in their places:
`c224`, `c229`, `c237` the first one, `c246`, `c251`, `c203` the second; `c261` after the library's sort; `c139` `dedup`'s scan; `c158`, `c177`, `c186`, `c189`, `c192` its second part;
`c110` the end.
-/

namespace ProverX64V3Clmul.Whir.Open.Groups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-- What holds at the entry too. -/
def L0 : Lay where
  F := 64
  ro := [(18, 8)]
  labs := [(gotLabel "malloc", 1)]
  words := [⟨0, 64, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩]

/-- From the pushes on: the saved registers. -/
def L : Lay where
  F := 64
  ro := [(18, 8)]
  labs := [(gotLabel "malloc", 1)]
  words := [⟨0, 64, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 15⟩, ⟨0, 40, 8, .var 14⟩, ⟨0, 32, 8, .var 13⟩, ⟨0, 24, 8, .var 12⟩,
    ⟨0, 16, 8, .var 1⟩]

/-- `x + 8 i`, as an indexed operand gives it. -/
def elt (x i : Nat) : Sym := .bin .add .W64 (.var x) (.bin .mul .W64 (.var i) (.lit 8))

def c0 : Cut2 := L0.cut 0 [] [] [] [(.rsp, .ptr 0 64), (.rcx, .var 2), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .var 5), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13),
  (.r14, .var 14), (.r15, .var 15)] [] (ret := 17)

/-- The registers that stay from `malloc` to the end of the copy. -/
def copyR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .var 2), (.r12, .var 3), (.r14, .var 5)]

def c17 : Cut2 := L.cut 17 [] [] [] (copyR ++ [(.rax, .var 19), (.r13, .var 4), (.rbp, .var 20)]) [] (ret := 266)

def c43 : Cut2 := L.cut 43 [(25, 128)] [] [(26, 128)] (copyR ++ [(.r15, .var 19), (.r13, .var 23), (.rdx, .var 21), (.rbp, .var 20), (.rax, .var 24), (.rcx, .var 22)]) []
  (vregs := [(.mm0, [.var 23]), (.mm1, [.var 23, .var 23, .var 23, .var 23])])
  (aliases := [(.bin .add .W64 (.var 3) (.var 21), 2, 0), (.bin .add .W64 (.var 19) (.var 21), 3, 0)])

def c70 : Cut2 := L.cut 70 [(25, 32)] [] [(26, 32)] (copyR ++ [(.r15, .var 19), (.r13, .var 23), (.rdx, .var 21), (.rax, .var 24)]) []
  (vregs := [(.mm0, [.var 23, .var 23, .var 23, .var 23])]) (aliases := [(elt 3 21, 2, 0), (elt 19 21, 3, 0)])

def c101 : Cut2 := L.cut 101 [(25, 8)] [] [(26, 8)] (copyR ++ [(.r15, .var 19), (.r13, .var 23), (.rax, .var 21)]) [] (aliases := [(elt 3 21, 2, 0), (elt 19 21, 3, 0)])

/-- The registers that stay from the end of the copy on. -/
def R : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .var 2), (.r14, .var 5), (.r15, .var 19)]

def c79 : Cut2 := L.cut 79 [] [] [(19, 16)] R [] (aliases := [(.var 19, 2, 0)]) (ret := 261)

def c261 : Cut2 := L.cut 261 [] [] [] R []

/-- The sort's loop: the address of the next number in RAX, with its successor's in RDX and the end's in RCX. -/
def S : List (Reg64 × Sym) := R ++ [(.rax, .var 21), (.rdx, .var 22), (.rcx, .var 24)]

def c210 : Cut2 := L.cut 210 [] [(25, 24)] [] S [] (aliases := [(.var 21, 2, 8)])

/-- A number is being inserted: its place in R9, the number before it in RDI, the number in RSI. -/
def cIns (i : Nat) : Cut2 := L.cut i [] [] [(25, 8)] (S ++ [(.r9, .var 26), (.rdi, .var 27), (.rsi, .var 28)]) [] (aliases := [(.var 26, 2, 0)])

/-- The number before its new place is read. -/
def cPrev (i : Nat) : Cut2 := L.cut i [] [(25, 8)] [] (S ++ [(.r9, .var 26), (.r8, .var 29), (.rsi, .var 28)]) [] (aliases := [(.var 26, 2, 16)])

def c224 : Cut2 := cIns 224
def c229 : Cut2 := cPrev 229
def c246 : Cut2 := cIns 246
def c251 : Cut2 := cPrev 251

def c237 : Cut2 := L.cut 237 [] [(30, 16)] [(25, 8)] (S ++ [(.r8, .var 29), (.rsi, .var 28)]) [] (aliases := [(.var 21, 2, 0), (.var 29, 3, 0)])

def c203 : Cut2 := L.cut 203 [] [] [(25, 8)] (S ++ [(.r8, .var 29), (.rsi, .var 28)]) [] (aliases := [(.var 29, 2, 0)])

def c139 : Cut2 := L.cut 139 [] [(25, 16)] [] (R ++ [(.rax, .var 21)]) [] (aliases := [(elt 19 21, 2, 8)])

def c158 : Cut2 := L.cut 158 [] [] [(25, 24)] (R ++ [(.rax, .var 21), (.rcx, .var 22), (.rdx, .var 31), (.rsi, .var 32)]) []
  (aliases := [(elt 19 21, 2, 8), (elt 19 22, 2, 16)])

/-- `dedup`'s second part: the next place in RAX, the next number in RCX. -/
def D : List (Reg64 × Sym) := R ++ [(.rax, .var 21), (.rcx, .var 22)]

def c177 : Cut2 := L.cut 177 [] [(25, 8), (26, 16)] [] D [] (aliases := [(elt 19 21, 2, 8), (elt 19 22, 3, 0)])

def c186 : Cut2 := L.cut 186 [] [] [(25, 8)] (D ++ [(.rdx, .var 28)]) [] (aliases := [(elt 19 21, 2, 0)])

def c189 : Cut2 := L.cut 189 [] [(25, 8), (26, 8)] [] D [] (aliases := [(elt 19 21, 2, 8), (elt 19 22, 3, -8)])

def c192 : Cut2 := L.cut 192 [] [] [(25, 8)] (D ++ [(.rdx, .var 28)]) [] (aliases := [(elt 19 21, 2, 0)])

def c110 : Cut2 := L.cut 110 [] [] [(5, 24)] (R ++ [(.rax, .var 21)]) [] (aliases := [(.var 5, 2, 0)])

/-- The cuts at which the walks stop. -/
def cuts : List Nat := [43, 70, 79, 101, 110, 139, 158, 177, 186, 189, 192, 203, 210, 224, 229, 237, 246, 251]

end

end ProverX64V3Clmul.Whir.Open.Groups
