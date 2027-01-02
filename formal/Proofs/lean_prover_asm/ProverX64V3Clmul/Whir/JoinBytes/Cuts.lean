module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public import Bridge.ProverX64V3Clmul.Code.Std.SpecFromIterNestedFromIter
public meta import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public meta import Bridge.ProverX64V3Clmul.Code.Std.SpecFromIterNestedFromIter

/-!
# `Vec<u8>::from_iter(tokens.into_iter().rev().flatten())`: the cuts

The frame (region `0`) has 256 bytes: the callees' return slot, 200 bytes of locals from `8` on, and the saved registers from `208` on; the return address is at `256`. Regions `1` and `2` are the GOT slots of `malloc` and
of `free`.

Ghosts: `4` the iterator, `5` the result, `18` and `19` the GOT slots; `20` the tokens' buffer, `21` its capacity, `30` the place of the token that is read, `26` its buffer, `28` its capacity, `27` the next byte, `29` the
bytes' end; `23` the new vector's buffer, `24` its capacity, `25` its length; `31`, `32` words of no meaning.

The cuts: `c0` the entry; `c120` after `malloc`, `c122` the block is there; `c160` the loop's head; `c217` the next byte; `c259` the vector grew; `c152` there is room for the byte; `c175` a token is freed; `c178` the next
token; `c194` there is none; `c421` the tokens' buffer is freed.
-/

namespace ProverX64V3Clmul.Whir.JoinBytes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-- What holds at the entry too. -/
def L0 : Lay where
  F := 256
  ro := [(18, 8), (19, 8)]
  labs := [(gotLabel "malloc", 1), (gotLabel "free", 2)]
  words := [⟨0, 256, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "free"⟩]

/-- From the pushes on: the saved registers, and the result's address. -/
def L : Lay where
  F := 256
  ro := [(18, 8), (19, 8)]
  labs := [(gotLabel "malloc", 1), (gotLabel "free", 2)]
  words := [⟨0, 256, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "free"⟩, ⟨0, 248, 8, .var 7⟩, ⟨0, 240, 8, .var 15⟩, ⟨0, 232, 8, .var 14⟩, ⟨0, 224, 8, .var 13⟩, ⟨0, 216, 8, .var 12⟩, ⟨0, 208, 8, .var 1⟩,
    ⟨0, 192, 8, .var 5⟩]

/-- The word at `o(%rsp)`. -/
def fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

def c0 : Cut2 := L0.cut 0 [] [(33, 24), (26, 1)] [(4, 96)] [(.rsp, .ptr 0 256), (.rsi, .var 4), (.rdi, .var 5), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
  [⟨3, 0, 8, .var 28⟩, ⟨3, 8, 8, .var 26⟩, ⟨3, 16, 8, .var 35⟩, ⟨5, 0, 8, .var 20⟩, ⟨5, 8, 8, .var 20⟩, ⟨5, 16, 8, .var 21⟩, ⟨5, 24, 8, .var 34⟩, ⟨5, 32, 8, .lit 0⟩, ⟨5, 64, 8, .lit 0⟩]
  (aliases := [(.var 34, 3, 24), (.var 26, 4, 0), (.var 4, 5, 0)]) (ret := 120)

/-- The iterator, moved to the last token, and one byte of it read. -/
def itW (r : Nat) : List Write := [⟨r, 0, 8, .var 20⟩, ⟨r, 8, 8, .var 20⟩, ⟨r, 16, 8, .var 21⟩, ⟨r, 24, 8, .var 30⟩, ⟨r, 32, 8, .var 26⟩, ⟨r, 40, 8, .var 27⟩, ⟨r, 48, 8, .var 28⟩, ⟨r, 56, 8, .var 29⟩, ⟨r, 64, 8, .lit 0⟩]

def c120 : Cut2 := L.cut 120 [] [] [(4, 96)] [(.rsp, .ptr 0 8), (.rax, .var 23), (.r14, .var 4), (.r12, .var 24), (.rbp, .var 36)] (itW 3) (aliases := [(.var 4, 3, 0)]) (ret := 116)

def c122 : Cut2 := L.cut 122 [] [] [(23, 1), (4, 96)] [(.rsp, .ptr 0 8), (.rax, .var 23), (.r14, .var 4), (.r12, .var 24), (.rbp, .var 36)] (itW 4) (aliases := [(.var 23, 3, 0), (.var 4, 4, 0)])

/-- The words of the loop: the tokens' vector, no token from the other end, and the new vector, with `p` and `c` its buffer and capacity. -/
def W0 : List Write := [fw 80 (.var 20), fw 88 (.var 20), fw 96 (.var 21), fw 144 (.lit 0), fw 16 (.lit 0), fw 64 (.var 25), fw 8 (.var 25), fw 0 (.var 31), fw 32 (.var 32)]
def W : List Write := W0 ++ [fw 40 (.var 23), fw 48 (.var 24), fw 56 (.var 23)]

/-- The registers that stay over a step. -/
def R : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r12, .var 30), (.rbx, .var 29), (.r13, .var 28), (.rbp, .var 20)]

def c160 : Cut2 := L.cut 160 [] [] [] (R ++ [(.rdi, .var 26), (.rcx, .var 27)]) W (ret := 175)

def c217 : Cut2 := L.cut 217 [] [(27, 1)] [] (R ++ [(.rdi, .var 26), (.r15, .var 27)]) W (aliases := [(.var 27, 3, 0)]) (ret := 259)

def c259 : Cut2 := L.cut 259 [] [] [] (R ++ [(.r14, .var 36), (.r15, .var 27)]) (W0 ++ [fw 24 (.var 26), fw 48 (.var 24), fw 56 (.var 23)])

def c152 : Cut2 := L.cut 152 [] [] [(37, 1)] (R ++ [(.r14, .var 36), (.rdi, .var 26), (.rcx, .var 27), (.rsi, .var 31)]) W (aliases := [(.bin .add .W64 (.var 23) (.var 25), 3, 0)])

def c175 : Cut2 := L.cut 175 [] [] [] [(.rsp, .ptr 0 8), (.r12, .var 30), (.r14, .var 38), (.rbp, .var 20)] W

def c178 : Cut2 := L.cut 178 [] [(38, 24)] [] [(.rsp, .ptr 0 8), (.r14, .var 38), (.rbp, .var 20)] W (aliases := [(.var 38, 3, 0)]) (ret := 175)

def c194 : Cut2 := L.cut 194 [] [] [(5, 24)] [(.rsp, .ptr 0 8), (.r14, .var 30)] W (aliases := [(.var 5, 3, 0)]) (ret := 421)

def c421 : Cut2 := L.cut 421 [] [] [(5, 24)] [(.rsp, .ptr 0 8), (.rbx, .lit 0)] W (aliases := [(.var 5, 3, 0)])

/-- The cuts at which the walks stop, and the places that no run comes to: `26`, `51`, `75`, `112`, `285` and `398`. -/
def cuts : List Nat := [26, 51, 75, 112, 122, 152, 160, 175, 178, 194, 217, 285, 398]

end

end ProverX64V3Clmul.Whir.JoinBytes
