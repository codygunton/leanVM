module

public import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public meta import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `LigeroWitness::open`: the cuts and the walks of the rows' tokens

The list of the tokens is asked for (`c405`; `c1304` its refusal). For each sorted query (`c455`) the code searches its leaf (`c464`, `c477`), asks for a block of 384 bytes (`c494`; `c1254` its refusal), copies the leaf's row
into it (`c515`), and writes capacity, buffer and length to the list (`c447`).

Ghosts: `51` the number of the query, `56` the query, `57`, `58` the search as in the rows' search, `59` the new block, `60` the row, `61` the place in the list; `52` the count of the queries, as the code computes it; `55` the place of the number that is read.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)

set_option Elab.async false

@[expose] public section

/-- The words before the loop. -/
def WA : List Write := [fw 16 (.var 37), fw 160 (.var 39), fw 80 (.var 27), fw 144 (.var 43), fw 8 (.lit 16), fw 48 (.var 25), fw 72 (.var 24), fw 136 (.var 4), fw 152 (.var 28)] ++ (WG ++ WE)

/-- The words of the loop: the list, and the numbers of a row. -/
def WK : List Write := [fw 64 (.var 41), fw 376 (.var 41), fw 384 (.var 40), fw 200 (.lit 18446744073709551232), fw 312 (.lit 48), fw 240 (.lit 384), fw 120 (.lit 48), fw 128 (.lit 384), fw 56 (.lit 0), fw 24 (.lit 384),
  fw 304 (.bin .add .W64 (.var 25) (.lit 96))] ++ WA

def c405 : Cut2 := L.cut 405 [] [] [] [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbp, .var 22), (.rbx, .var 25), (.r13, .lit 16), (.r14, .var 38)] (fw 64 (.var 52) :: WA)
def c1304 : Cut2 := L.cut 1304 [] [] [] [(.rsp, .ptr 0 8)] [] (ret := 394)
def c1254 : Cut2 := L.cut 1254 [] [] [] [(.rsp, .ptr 0 8)] [] (ret := 1259)

/-- The registers of the loop. -/
def RK : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 22), (.rbx, .var 51), (.r14, .var 38), (.r15, .var 40)]
def RK2 : List (Reg64 × Sym) := RK ++ [(.rdi, .lit 384), (.r9, .var 41), (.r10, .var 24)]

def c455 : Cut2 := L.cut 455 [] [(55, 8)] [] RK2 WK (aliases := [(.bin .add .W64 (.var 38) (.bin .mul .W64 (.var 51) (.lit 8)), 4, 0)])
def c464 : Cut2 := L.cut 464 [] [(55, 8)] [] (RK2 ++ [(.rax, .var 56), (.rcx, .var 57), (.r12, .var 58)]) WK
  (aliases := [(.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.var 57) (.lit 1)) (.var 58)) (.lit 8)), 4, 0)])
def c477 : Cut2 := L.cut 477 [] [(55, 8)] [] (RK2 ++ [(.rax, .var 56), (.r12, .var 58)]) WK (aliases := [(.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 58) (.lit 8)), 4, 0)]) (ret := 494)
def c494 : Cut2 := L.cut 494 [] [] [] (RK ++ [(.rax, .var 59), (.r12, .var 58), (.r13, .bin .mul .W64 (.var 58) (.lit 48))]) WK
/-- The first place that the vector loop reads from, as the code computes it. -/
def rwE : Sym := .bin .add .W64 (.bin .add .W64 (.var 25) (.lit 96)) (.bin .mul .W64 (.lit 384) (.var 58))
def c515 : Cut2 := L.cut 515 [] [(60, 384)] [(59, 384)] (RK ++ [(.rax, .var 59), (.r9, .lit 0), (.r10, .var 24), (.r12, .var 58), (.r13, .bin .mul .W64 (.var 58) (.lit 48))]) WK (aliases := [(rwE, 4, 96), (.var 59, 5, 0)])
def c447 : Cut2 := L.cut 447 [] [] [(61, 24)] (RK2 ++ [(.rax, .var 59), (.rdx, .lit 384)]) WK (aliases := [(.bin .add .W64 (.var 40) (.bin .mul .W64 (.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 51) (.lit 2))) (.lit 8)), 4, 0)])

/-- `c643` without what is known of the witness. -/
def c643b : Cut2 := L.cut 643 [] [] [] [(.rsp, .ptr 0 8), (.rbx, .var 25), (.r14, .var 38), (.r9, .var 42)]
  ([fw 376 (.var 41), fw 384 (.var 40), fw 16 (.var 37), fw 160 (.var 39), fw 144 (.var 43), fw 40 (.var 34), fw 248 (.var 33), fw 208 (.var 35), fw 88 (.var 36), fw 184 (.var 44), fw 48 (.var 25), fw 136 (.var 4), fw 152 (.var 28)] ++ WE)

/-- The cuts at which these walks stop, and the places that no run comes to: `390`, `443`, `500`, `530`, `633`, `641`, `1026`, `1031`, `1250` and `1261`. -/
def cutsK : List Nat := [390, 405, 443, 447, 455, 464, 477, 494, 500, 515, 530, 633, 641, 643, 1026, 1031, 1250, 1254, 1261, 1304]

/-- The targets of the jumps of this code. -/
def jtK : List (Nat × Nat) := [(389, 395), (394, 1298), (402, 632), (410, 1303), (414, 640), (441, 454), (453, 629), (457, 474), (459, 1260), (472, 463), (473, 476), (478, 1249), (485, 1030), (487, 1025), (489, 443), (491, 500), (497, 514), (498, 1253), (510, 1253), (513, 1253), (520, 529), (528, 578), (534, 550), (544, 538), (548, 556), (549, 574), (555, 574), (573, 561), (577, 446), (581, 584), (583, 613), (602, 591), (605, 608), (607, 574), (612, 532), (621, 616), (626, 532), (628, 574), (631, 642), (639, 415), (1259, 1298), (1306, 391)]

sym_walk w385 := run code jtK cutsK c385.i c385.S

sym_walk w405 := run code jtK cutsK c405.i c405.S

sym_walk w1304 := run code jtK cutsK c1304.i c1304.S

sym_walk w1254 := run code jtK cutsK c1254.i c1254.S

sym_walk w455 := run code jtK cutsK c455.i c455.S

sym_walk w464 := run code jtK cutsK c464.i c464.S

sym_walk w477 := run code jtK cutsK c477.i c477.S

sym_walk w494 := run code jtK cutsK c494.i c494.S

sym_walk w515 := run code jtK cutsK c515.i c515.S

sym_walk w447 := run code jtK cutsK c447.i c447.S

end

end ProverX64V3Clmul.Whir.LigeroOpen
