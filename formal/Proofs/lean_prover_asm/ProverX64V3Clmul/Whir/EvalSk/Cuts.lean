module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirInduceEvalSkAtVks
public import Elf.X64.Sym.Cfg.Got
public meta import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirInduceEvalSkAtVks
public meta import Elf.X64.Sym.Cfg.Got

/-!
# `eval_sk_at_vks`: the cuts

The frame (region `0`) has 64 bytes: the callee's return slot, a word, and the six saved registers from `16` on; the return address is at `64`. Regions `1` to `3` are the GOT slots of `malloc`, `free`
and `memset`, `4` to `12` the function's constants.

Ghosts: `4` is `n` and `5` the result's address, both of the entry; `19` the buffer of the values, `20` the layer's; `22` the last value's address; `23` the number of basis vectors written, or `n - 1`
after them; `24` a limit of a loop, or the layer's length; `25` the index of a loop; `26` to `29` the lanes of the vector of indices; `30` the base of a written region, `32` of a second one; `31` the
value of the pass.

The cuts: `c0` the entry, `c13` and `c29` after the two `malloc`s, `c24` after `memset`; `c49` to `c131` write the basis vectors, by 16 (`c76`), by 4 (`c112`) and one by one (`c123`); `c148` a pass,
`c178` its loop, `c144` its end; `c36` and `c200` the two returns; `c232`, `c236` the refused allocations.
-/

namespace ProverX64V3Clmul.Whir.EvalSk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-- The read-only regions: three GOT slots, and the constants. -/
def roR : List (Nat × Nat) := [(18, 8), (34, 8), (35, 8), (40, 32), (41, 32), (42, 8), (43, 8), (44, 8), (45, 8), (46, 8), (47, 8), (48, 16)]

def labR : List (Label × Nat) := [(gotLabel "malloc", 1), (gotLabel "free", 2), (gotLabel "memset", 3), (".LCPI685_0", 4), (".LCPI685_7", 5), (".LCPI685_1", 6), (".LCPI685_2", 7),
  (".LCPI685_3", 8), (".LCPI685_4", 9), (".LCPI685_5", 10), (".LCPI685_6", 11), (".LCPI685_8", 12)]

def worR : List Write := [⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "free"⟩, ⟨3, 0, 8, .label "memset"⟩, ⟨4, 0, 8, .lit 1⟩, ⟨4, 8, 8, .lit 2⟩, ⟨4, 16, 8, .lit 3⟩, ⟨4, 24, 8, .lit 4⟩,
  ⟨5, 0, 8, .lit 0⟩, ⟨5, 8, 8, .lit 1⟩, ⟨5, 16, 8, .lit 2⟩, ⟨5, 24, 8, .lit 3⟩, ⟨6, 0, 8, .lit 4⟩, ⟨7, 0, 8, .lit 8⟩, ⟨8, 0, 8, .lit 12⟩, ⟨9, 0, 8, .lit 63⟩, ⟨10, 0, 8, .lit 1⟩,
  ⟨11, 0, 8, .lit 16⟩, ⟨12, 0, 8, .lit 4709207666867968768⟩, ⟨12, 8, 8, .lit 11061596826530399192⟩]

/-- The entry's frame. -/
def L0 : Lay := { F := 64, ro := roR, labs := labR, words := ⟨0, 64, 8, .var 16⟩ :: worR }

/-- From the pushes on: the saved registers. -/
def L : Lay where
  F := 64
  ro := roR
  labs := labR
  words := [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 15⟩, ⟨0, 40, 8, .var 14⟩, ⟨0, 32, 8, .var 13⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 16, 8, .var 1⟩] ++ worR

/-- The two constants that the code loads aligned. -/
def bdR : List (Sym × Nat) := [alignFactAt 4 0 (2 ^ 5), alignFactAt 12 0 (2 ^ 4)]

/-- A cut with them. -/
def wb (c : Cut2) : Cut2 := { c with bounds := bdR }

/-- `n` words, in bytes; `n + 1`. -/
def b8 : Sym := .bin .mul .W64 (.var 4) (.lit 8)
def n1 : Sym := .bin .add .W64 (.var 4) (.lit 1)
def ix (b i : Nat) : Sym := .bin .add .W64 (.var b) (.bin .mul .W64 (.var i) (.lit 8))

def c0 : Cut2 := wb <| L0.cut 0 [] [] [] [(.rsp, .ptr 0 64), (.rax, .var 0), (.rsi, .var 4), (.rdi, .var 5), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14),
  (.r15, .var 15)] [] (ret := 13)

def c13 : Cut2 := wb <| L.cut 13 [] [] [] [(.rsp, .ptr 0 8), (.rax, .var 19), (.r12, .var 5), (.r13, .var 4), (.r15, .bin .add .W64 b8 (.lit 8))] []

/-- The first block was refused. -/
def c232 : Cut2 := wb <| L.cut 232 [] [] [] [(.rsp, .ptr 0 8)] [] (ret := 236)

/-- No pass: the one value. -/
def c36 : Cut2 := wb <| L.cut 36 [] [] [(19, 8), (5, 24)] [(.rsp, .ptr 0 8), (.rbx, .var 19), (.r12, .var 5), (.r14, .var 24)] [] (aliases := [(.var 19, 13, 0), (.var 5, 14, 0)])

/-- The registers that stay. -/
def R : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .var 19), (.r12, .var 5), (.r13, .var 4), (.r14, n1)]

/-- The values' buffer is there. -/
def c19 : Cut2 := wb <| L.cut 19 [] [] [(19, 8), (22, 8)] (R ++ [(.r15, .bin .add .W64 b8 (.lit 8))]) [] (aliases := [(.var 19, 13, 0), (ix 19 4, 14, 0)]) (ret := 24)

def c24 : Cut2 := wb <| L.cut 24 [] [] [(19, 8), (22, 8)] R [] (aliases := [(.var 19, 13, 0), (ix 19 4, 14, 0)]) (ret := 29)

def c29 : Cut2 := wb <| L.cut 29 [] [] [(19, 8)] (R ++ [(.rax, .var 20)]) [⟨13, 0, 8, .lit 1⟩] (aliases := [(.var 19, 13, 0)])

/-- The second block was refused. -/
def c236 : Cut2 := wb <| L.cut 236 [] [] [] [(.rsp, .ptr 0 8)] [] (ret := 240)

/-- With the layer, too. -/
def R2 : List (Reg64 × Sym) := R ++ [(.r15, .var 20)]

def c49 : Cut2 := wb <| L.cut 49 [] [] [] R2 []

def c76 : Cut2 := wb <| L.cut 76 [] [] [(30, 128)] (R2 ++ [(.rcx, .lit 1), (.rax, .var 23), (.rdx, .bin .add .W64 (.var 23) (.lit 1)), (.rsi, .var 24), (.rdi, .var 25)]) []
  (vregs := [(.mm0, [.var 26, .var 27, .var 28, .var 29]), (.mm1, [.lit 4, .lit 4, .lit 4, .lit 4]), (.mm2, [.lit 8, .lit 8, .lit 8, .lit 8]), (.mm3, [.lit 12, .lit 12, .lit 12, .lit 12]),
    (.mm4, [.lit 63, .lit 63, .lit 63, .lit 63]), (.mm5, [.lit 1, .lit 1, .lit 1, .lit 1]), (.mm6, [.lit 16, .lit 16, .lit 16, .lit 16])])
  (aliases := [(ix 20 25, 13, 0)])

def c100 : Cut2 := wb <| L.cut 100 [] [] [] (R2 ++ [(.rcx, .lit 1), (.rax, .var 23), (.rdx, .var 25), (.rsi, .var 24)]) []

def c112 : Cut2 := wb <| L.cut 112 [] [] [(30, 32)] (R2 ++ [(.rcx, .lit 1), (.rax, .var 23), (.rdx, .bin .add .W64 (.var 23) (.lit 1)), (.rsi, .var 24), (.rdi, .var 25)]) []
  (vregs := [(.mm0, [.var 26, .var 27, .var 28, .var 29]), (.mm1, [.lit 63, .lit 63, .lit 63, .lit 63]), (.mm2, [.lit 1, .lit 1, .lit 1, .lit 1]), (.mm3, [.lit 4, .lit 4, .lit 4, .lit 4])])
  (aliases := [(ix 20 25, 13, 0)])

def c123 : Cut2 := wb <| L.cut 123 [] [] [(30, 8)] (R2 ++ [(.rcx, .lit 1), (.rax, .var 23), (.rdx, .var 24)]) [] (aliases := [(ix 20 23, 13, 0)])

def c131 : Cut2 := wb <| L.cut 131 [] [] [(30, 8)] (R2 ++ [(.rax, .var 23)]) [] (aliases := [(ix 20 23, 13, 0)])

/-- The constants of the passes. -/
def V : List (RegMm × List Sym) := [(.mm0, [.lit 27, .lit 0]), (.mm1, [.lit 4709207666867968768, .lit 11061596826530399192])]

/-- The registers of the passes. -/
def R3 : List (Reg64 × Sym) := R2 ++ [(.rax, .var 23), (.rdi, .var 33)]

/-- Regions `13` the first word of the layer, `14` the pass's two values. -/
def c148 : Cut2 := wb <| L.cut 148 [] [] [(20, 8), (30, 16)] (R3 ++ [(.rcx, .var 25), (.rsi, .var 24)]) [] (vregs := V) (aliases := [(.var 20, 13, 0), (ix 19 25, 14, 0),
  (.bin .add .W64 (.var 19) (.bin .mul .W64 (.bin .add .W64 (.var 25) (.lit 1)) (.lit 8)), 14, 8)])

def c178 : Cut2 := wb <| L.cut 178 [] [] [(30, 16)] (R3 ++ [(.rcx, .var 25), (.rsi, .var 24), (.r8, .var 32), (.r9, .var 21)]) [] (vregs := V ++ [(.mm2, [.var 31, .lit 0])])
  (aliases := [(ix 20 21, 13, 0)])

def c144 : Cut2 := wb <| L.cut 144 [] [] [] (R3 ++ [(.rcx, .var 25), (.rsi, .var 24)]) [] (vregs := V)

def c200 : Cut2 := wb <| L.cut 200 [] [] [(5, 24)] [(.rsp, .ptr 0 8), (.rbx, .var 19), (.r12, .var 5), (.r14, n1), (.r15, .var 20)] [] (aliases := [(.var 5, 13, 0)])

/-- The refused bounds checks are where the walks stop, too. -/
def cuts : List Nat := [19, 36, 49, 76, 100, 112, 123, 131, 144, 148, 178, 200, 214, 217, 220, 232, 236]

end

end ProverX64V3Clmul.Whir.EvalSk
