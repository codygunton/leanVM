module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen
public meta import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public meta import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen

/-!
# `LigeroWitness::open` after its call of `rows`: the layout, and the cuts of the opened rows

The frame (region `0`) has 656 bytes: the callees' return slot, 600 bytes of locals from `8` on, and the saved registers from `608` on; the return address is at `656`. Regions `1`, `2`, `3` are the GOT slots of `malloc`, `free` and
`memcpy`. The walk starts at directive 27, after `rows`: the positions of the opened groups and their rows are blocks that it is given.

Ghosts that stay: `2` the count of the queries, `3` their buffer, `4` the witness, `5` the result; `18`, `19`, `20` the GOT slots; `22` the positions' buffer, `23` its capacity, `24` their count; `25` the rows' buffer, `26` its
capacity, `27` the count of its words; `28` the cut; `30` the scalars of the result, `32` their buffer; `33` the bytes of a row, `34` the end of the first row, `35` the end of the queries. From `51` on: a step's own.

The cuts of the opened rows: `c27` the start; `c48` after `malloc`; `c97m` in a row, `c97q` a query is next, `c97e` no query is left; `c116` the search of the query's leaf, `c125` its end; `c159` the next scalar; `c184` the rows are there.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-- The word at `o(%rsp)`. -/
def fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

def L : Lay where
  F := 656
  ro := [(18, 8), (19, 8), (20, 8)]
  labs := [(gotLabel "malloc", 1), (gotLabel "free", 2), (gotLabel "memcpy", 3)]
  words := [⟨0, 656, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "free"⟩, ⟨3, 0, 8, .label "memcpy"⟩, ⟨0, 648, 8, .var 7⟩, ⟨0, 640, 8, .var 15⟩, ⟨0, 632, 8, .var 14⟩, ⟨0, 624, 8, .var 13⟩, ⟨0, 616, 8, .var 12⟩,
    ⟨0, 608, 8, .var 1⟩, ⟨0, 328, 8, .var 5⟩]
  al := [104, 168]

/-- The words of the two given vectors and of the cut, which stay to the end. -/
def W0 : List Write := [fw 152 (.var 28), fw 72 (.var 24), fw 256 (.var 26), fw 264 (.var 25), fw 272 (.var 27), fw 280 (.var 23), fw 288 (.var 22)]

def c27 : Cut2 := L.cut 27 [(4, 176)] [] [] [(.rsp, .ptr 0 8), (.r15, .var 4), (.r14, .var 2), (.r13, .var 3), (.rbp, .var 22)] (⟨4, 168, 8, .lit 16⟩ :: W0) (aliases := [(.var 4, 4, 0)]) (ret := 48)

def W1 : List Write := [fw 32 (.var 2), fw 136 (.var 4)] ++ W0

def c48 : Cut2 := L.cut 48 [] [] [] [(.rsp, .ptr 0 8), (.rax, .var 32), (.r14, .var 50), (.r13, .var 3), (.rbp, .var 22), (.r12, .lit 16), (.rbx, .var 30)] W1 (ret := 39)

/-- The words of the loop over the rows; `i` scalars are written. -/
def W2 (i : Sym) : List Write := [fw 8 (.lit 16), fw 216 (.var 30), fw 224 (.var 32), fw 232 i, fw 80 (.var 35), fw 24 (.var 25), fw 40 (.var 33), fw 64 (.var 34), fw 56 (.var 3)] ++ W1

/-- The registers of the loop. -/
def R2 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 22), (.r9, .var 24), (.r14, .var 27), (.r15, .var 51), (.rax, .var 32)]

def c97m : Cut2 := L.cut 97 [] [] [] (R2 ++ [(.r13, .var 52), (.r12, .var 53), (.rdi, .var 54), (.rdx, .lit 48)]) (W2 (.var 51))
def c97q : Cut2 := L.cut 97 [(52, 8)] [(22, 8)] [] (R2 ++ [(.r13, .var 52), (.r12, .var 53), (.rdi, .var 54), (.rdx, .lit 48)]) (W2 (.var 51)) (aliases := [(.var 52, 4, 0), (.var 22, 5, 0)])

def c116 : Cut2 := L.cut 116 [] [(55, 8)] [] (R2 ++ [(.r13, .var 52), (.rdx, .lit 48), (.r11, .var 56), (.r10, .var 57), (.rdi, .var 58)]) (W2 (.var 51))
  (aliases := [(.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.var 57) (.lit 1)) (.var 58)) (.lit 8)), 4, 0)])
def c125 : Cut2 := L.cut 125 [] [(55, 8)] [] (R2 ++ [(.r13, .var 52), (.rdx, .lit 48), (.r11, .var 56), (.rdi, .var 58)]) (W2 (.var 51))
  (aliases := [(.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 58) (.lit 8)), 4, 0)])
def c159 : Cut2 := L.cut 159 [] [(53, 24)] [(55, 24)] (R2 ++ [(.r13, .var 52), (.r12, .var 53), (.rdi, .var 54)]) (W2 (.var 51))
  (aliases := [(.var 53, 4, 0), (.bin .add .W64 (.var 32) (.bin .mul .W64 (.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 51) (.lit 2))) (.lit 8)), 5, 0)])

/-- What the code after the opened rows needs. -/
def W3 : List Write := [fw 8 (.lit 16), fw 216 (.var 30), fw 224 (.var 32), fw 232 (.var 51), fw 56 (.var 3)] ++ W1
def c184 : Cut2 := L.cut 184 [] [] [] [(.rsp, .ptr 0 8), (.rbp, .var 22)] W3 (ret := 193)

/-- The cuts at which the walks of the opened rows stop, and the places that no run comes to: `36`, `53`, `164`, `331`, `343`, `1019`, `1043`, `1277`, `1279` and `1313`. -/
def cutsA : List Nat := [36, 53, 97, 116, 125, 159, 164, 184, 331, 343, 1019, 1043, 1277, 1279, 1313]

end

end ProverX64V3Clmul.Whir.LigeroOpen
