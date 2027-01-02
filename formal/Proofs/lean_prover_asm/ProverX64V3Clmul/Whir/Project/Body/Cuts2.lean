module

public import ProverX64V3Clmul.Whir.Project.Body.Cuts
public meta import ProverX64V3Clmul.Whir.Project.Body.Cuts

/-!
# The closure of `Terms::project`: the cuts of the sweeps

`c3370` a sweep of 32 blocks; `c3389` a pattern; `c3408` one of its blocks, `c3411` its repeat tag, `c3416` its active tag, `c3456` the dot, eight words a turn, `c3501` its reduction, `c3536` the dot goes
into `q`, `c3404` the next block. `c3546` the rings' pass; `c3560` one of its blocks, `c3564` its repeat tag, `c3567` the call of `flush`, `c3581` the ring, `c3554` the next block. `c3362` the next sweep.

Ghosts: `76` the range's words; `113` the sweeps that are left, `114`, `115` the sweep's end and start before the last one is cut; `116` the pattern, `110` the next one, `117` the sweep's end, `118` the
block; `119`, `120`, `106` the places of the pattern, of its pending dot and of the dot's element, `121` the pattern's first entry of `q`; `122`, `108`, `107` the place of its vector of active tags, the
tags, and the block's tag; `123`, `124` the same for its table; `125`–`130` the dot's pointers and counters, `131`–`142` its sums; `109` the entry of `q`; `111` the block's entry of `e_hi`; `127` its repeat tag.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk

set_option Elab.async false

@[expose] public section

/-- What stays in the frame after the setup. -/
def stb : List Write :=
  [loc 8 (.var 70), loc 16 (.var 31), loc 64 (.lit 1), loc 136 (.var 72), loc 152 (.var 71), loc 160 (.var 62), loc 168 (.var 23), loc 176 (.lit 64), loc 184 (.var 64), loc 208 (.var 69),
    loc 240 (.var 67), loc 272 (.var 65), loc 304 (.var 76), loc 320 (.var 73), loc 376 (.var 63), loc 416 (.var 68), loc 448 (.var 74), loc 504 (.var 22), loc 512 (.var 21), loc 520 (.var 65),
    loc 528 (.var 70), loc 544 (.lit 64), loc 552 (.var 71), loc 568 (.var 31), loc 576 (.var 72), loc 592 (.lit 1), loc 600 (.var 73), loc 616 (.lit 1), loc 624 (.var 74)]

/-- The registers that stay. -/
def rS : List (Reg64 × Sym) := [(.rbx, .var 67), (.rbp, .var 70), (.r14, .var 62)]

def c3316 : Cut2 := cut 3316 [] [] [] (rS ++ [(.r15, .lit 10)]) stb

def sw : List Write := [loc 88 (.var 64), loc 128 (.var 34), loc 112 (.var 31), loc 56 (.lit 1024), loc 40 (.lit 128), loc 72 (.lit 1), loc 120 (.bin .add .W64 (.var 35) (.lit 18446744073709551496)),
  loc 488 (.lit 8192), loc 96 (.ptr 0 664), loc 104 (.ptr 0 2200), loc 48 (.var 115), loc 80 (.lit 10)] ++ stb

/-- The constants in the vector registers. -/
def vC : List (RegMm × List Sym) := [(.mm11, (cstV 0 2)), (.mm12, (cstV 6 4)), (.mm13, (cstV 7 4)), (.mm14, (cstV 8 4))]
where cstV (c n : Nat) : List Sym := (List.range n).map fun i ↦ .lit (leWord (((cstL.getD c ("", [], 0)).2.1.drop (8 * i)).take 8))

def rT : List (Reg64 × Sym) := rS ++ [(.r11, .var 65)]

def c3370 : Cut2 := cut 3370 [] [] [] (rT ++ [(.rdx, .var 113), (.rcx, .var 114)]) sw vC

def svW : List Write := [loc 192 (.var 113), loc 360 (.var 114), loc 384 (.var 117)] ++ sw

def c3389 : Cut2 := cut 3389 [] [] [] (rT ++ [(.rax, .var 116), (.r12, .var 117)]) svW vC

/-- The registers of a pattern's pass but those that the dot uses. -/
def rH : List (Reg64 × Sym) := [(.rbp, .var 70), (.rax, .var 110), (.rdx, .var 119), (.rdi, .var 120), (.r8, .var 106), (.rcx, .var 121), (.r9, .var 118), (.r12, .var 117)]
def rP : List (Reg64 × Sym) := [(.rbx, .var 67), (.r14, .var 62), (.r11, .var 65)] ++ rH

def tagA : Sym × Nat × Int := (.var 120, 33, 0)

def c3408 : Cut2 := cut 3408 [] [] [(120, 32)] rP svW vC [tagA]
def c3411 : Cut2 := cut 3411 [(127, 1)] [] [(120, 32)] rP svW vC [(.bin .add .W64 (.var 68) (.var 118), 33, 0), (.var 120, 34, 0)]
def c3416 : Cut2 := cut 3416 [(122, 16), (123, 16), (107, 1)] [] [(120, 32)] rP
  (svW ++ [⟨33, 0, 8, .var 108⟩, ⟨33, 8, 8, .var 27⟩, ⟨34, 0, 8, .var 124⟩, ⟨34, 8, 8, .lit 128⟩]) vC
  [(at_ 119 104, 33, 0), (at_ 119 112, 33, 8), (at_ 119 80, 34, 0), (at_ 119 88, 34, 8), (.bin .add .W64 (.var 108) (.bin .add .W64 (.var 118) (.var 62)), 35, 0), (.var 120, 36, 0)]

/-- The dot's sums. -/
def acV : List (RegMm × List Sym) := [(.mm2, ac 0), (.mm1, ac 1), (.mm0, ac 2)]
where ac (i : Nat) : List Sym := (List.range 4).map fun j ↦ .var (131 + 4 * i + j)

def c3456 : Cut2 := cut 3456 [(129, 192), (130, 64)] [] [] (rH ++ [(.rbx, .var 127), (.r15, .var 125), (.r11, .var 126), (.r10, .var 128)]) svW (acV ++ vC)
  [(.var 125, 33, 160), (.bin .add .W64 (.var 126) (.bin .shl .W64 (.var 127) (.lit 6)), 34, 0)]
def c3501 : Cut2 := cut 3501 [] [] [(120, 32)] rH svW (acV ++ vC) [tagA]
/-- `b + 8 (3 i)`, an element's address as the code finds it. -/
def el (b : Nat) (i : Sym) : Sym := .bin .add .W64 (.var b) (.bin .mul .W64 (.bin .add .W64 i (.bin .mul .W64 i (.lit 2))) (.lit 8))

def c3536 : Cut2 := cut 3536 [] [] [(120, 32), (109, 24)] rP svW vC [tagA, (.var 106, 33, 8), (el 70 (.bin .add .W64 (.var 118) (.var 121)), 34, 0)]
def c3404 : Cut2 := cut 3404 [] [] [(120, 32)] rP svW vC [tagA]

def c3546 : Cut2 := cut 3546 [] [] [] rT svW vC
def r9 : Reg64 × Sym := (.r9, .lit 10)
def c3560 : Cut2 := cut 3560 [] [] [] (rT ++ [(.r15, .var 118), r9]) svW vC
def c3564 : Cut2 := cut 3564 [(127, 1)] [] [] (rT ++ [(.r15, .var 118), (.rdi, .var 73), r9]) svW vC [(.bin .add .W64 (.var 68) (.var 118), 33, 0)]
def c3567 : Cut2 := cut 3567 [] [] [] (rT ++ [(.r15, .var 118), (.rdi, .var 73)]) svW [] [] (ret := 3575)
def c3575 : Cut2 := cut 3575 [] [] [] (rS ++ [(.r15, .var 118)]) svW
def rR : List (Reg64 × Sym) := [(.r14, .var 62), (.r11, .var 65), r9]
def c3581 : Cut2 := cut 3581 [(111, 24)] [] [(73, 8), (74, 24)] (rR ++ [(.r15, .var 118)]) svW vC [(el 58 (.bin .add .W64 (.var 62) (.var 118)), 33, 0), (.var 73, 34, 0), (.var 74, 35, 0)]
def c3554 : Cut2 := cut 3554 [] [] [] (rR ++ [(.r10, .var 110)]) svW vC
def c3362 : Cut2 := cut 3362 [] [] [] rT svW vC
def c4007 : Cut2 := cut 4007 [] [] [] [(.rbp, .var 70), (.r14, .var 62)] stb (ret := 4033)

def cutsS : List Nat := [23, 28, 56, 74, 83, 124, 148, 165, 177, 198, 236, 251, 256, 264, 295, 361, 3316, 3370, 3389, 3408, 3411, 3416, 3456, 3501, 3536, 3404, 3546, 3560, 3564, 3567, 3575, 3581, 3554, 3362, 3644, 4007]

/-- Kraken's numbering of the closure's directives: the walks' jump table. -/
abbrev jt : List (Nat × Nat) := jumpTable ProjectClosure0.code

end

end ProverX64V3Clmul.Whir.Project.Body
