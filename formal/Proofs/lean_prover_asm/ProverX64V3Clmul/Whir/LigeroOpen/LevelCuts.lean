module

public import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public meta import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `LigeroWitness::open`: the loop over the tree's levels, its cuts and its walks

From `c643` to `c960`, the tree's levels from the leaves up. One level (`c683`):

- for each known node (`c725`) its sibling is searched among the known nodes (`c737`, `c747`). One that is not known is a node of the tree or, below the cut, of the local tree, in the group that a second search finds (`c761`, `c782`). Its
  digest (`c793`) goes to a new block (`c796`, `c798t`, `c798l`), and the block to the list (`c709`), which grows where it is full (`c805`, `c808`); `c721`: the node is done;
- the known nodes become their parents, in place: of two siblings the second one is dropped (`c811` to `c873`), and each number is halved, sixteen a turn (`c918`), four a turn (`c944`) or one by one (`c954`); `c676`: the level is done.

Ghosts of the loop: `48` the tree's height, `49` the address `-8 -` the nodes' buffer, `51` twice the leaves, `50` that at the cut, `52` twice the local leaves, `53` the level, `54` the count of the known nodes. Of a level: `55` the mask of
a group, `56` and `57` where the level starts in the tree and in the local tree, `58` the nodes' end, `59` the logarithm of a group's nodes, `68` the bytes of the nodes. From `60` on: a step's own.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)

set_option Elab.async false

@[expose] public section

/-- The address of word `i` at `b`. -/
def pw (b i : Sym) : Sym := .bin .add .W64 b (.bin .mul .W64 i (.lit 8))
def half (a : Sym) : Sym := .bin .shr .W64 a (.lit 1)

/-- The words of the loop over the levels, but for the level. -/
def WLev : List Write := [fw 192 (.var 48), fw 176 (.var 49), fw 128 (.var 50), fw 144 (.var 51), fw 184 (.var 52), fw 200 (.var 46), fw 56 (.var 47), fw 96 (.var 41), fw 104 (.var 40), fw 112 (.var 42), fw 16 (.var 37), fw 40 (.var 34),
  fw 248 (.var 33), fw 208 (.var 35), fw 88 (.var 36), fw 48 (.var 25), fw 152 (.var 28)] ++ WE
/-- The words of a level. -/
def WTok : List Write := [fw 24 (.var 55), fw 80 (.var 56), fw 64 (.var 57), fw 160 (.var 54), fw 72 (.var 58), fw 136 (.var 68), fw 8 (.var 53)] ++ WLev

def c683 : Cut2 := L.cut 683 [] [] [] [(.rsp, .ptr 0 8), (.r14, .var 38), (.rdi, .var 54), (.r9, .var 28)] (fw 8 (.var 53) :: WLev)

/-- The registers of a node's turn. -/
def RTok : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r14, .var 38), (.rbx, .var 59), (.r15, .var 60)]
def RKey : List (Reg64 × Sym) := RTok ++ [(.rdi, .var 54), (.r9, .var 28), (.r8, .var 58)]
def c721 : Cut2 := L.cut 721 [] [] [] RKey WTok
def c725 : Cut2 := L.cut 725 [] [(60, 8)] [] RKey WTok (aliases := [(.var 60, 4, 0)])
def c737 : Cut2 := L.cut 737 [] [(70, 8)] [] (RKey ++ [(.r13, .var 61), (.rcx, .var 62), (.rax, .var 63)]) WTok (aliases := [(pw (.var 38) (.bin .add .W64 (half (.var 63)) (.var 62)), 4, 0)])
def c747 : Cut2 := L.cut 747 [] [(70, 8)] [] (RKey ++ [(.r13, .var 61), (.rcx, .var 62)]) WTok (aliases := [(pw (.var 38) (.var 62), 4, 0)])
def c761 : Cut2 := L.cut 761 [] [(70, 8)] [] (RTok ++ [(.r13, .var 61), (.r8, .var 34), (.rcx, .var 62), (.rdx, .var 63), (.rax, .var 64)]) WTok
  (aliases := [(pw (.var 34) (.bin .add .W64 (half (.var 63)) (.var 62)), 4, 0)])
def c782 : Cut2 := L.cut 782 [] [(70, 8)] [] (RTok ++ [(.r13, .var 61), (.r8, .var 34), (.rcx, .var 62), (.rax, .var 64)]) WTok (aliases := [(pw (.var 34) (.var 62), 4, 0)])
def c793 : Cut2 := L.cut 793 [] [] [] (RTok ++ [(.r13, .var 65), (.rbp, .var 66)]) WTok (ret := 796)
def c796 : Cut2 := L.cut 796 [] [] [] (RTok ++ [(.r13, .var 65), (.rbp, .var 66), (.rax, .var 67)]) WTok (ret := 1101)
def adS : Sym := .bin .add .W64 (.var 66) (.bin .shl .W64 (.var 65) (.lit 5))
/-- The digest is in the tree. -/
def c798t : Cut2 := L.cut 798 [(70, 32)] [] [(67, 32)] (RTok ++ [(.r13, .var 65), (.rbp, .var 66), (.rax, .var 67)]) WTok (aliases := [(adS, 4, 0), (.var 67, 5, 0)])
/-- The digest is in the local tree. -/
def c798l : Cut2 := L.cut 798 [] [(70, 32)] [(67, 32)] (RTok ++ [(.r13, .var 65), (.rbp, .var 66), (.rax, .var 67)]) WTok (aliases := [(adS, 4, 0), (.var 67, 5, 0)])
/-- The list is full. -/
def c805 : Cut2 := L.cut 805 [] [] [] (RTok ++ [(.r12, .var 67), (.r13, .var 42)]) WTok (ret := 808)
def c808 : Cut2 := L.cut 808 [] [] [] (RTok ++ [(.r12, .var 67), (.r13, .var 42)]) WTok
def nxT : Sym := .bin .add .W64 (.var 40) (.bin .mul .W64 (.bin .add .W64 (.var 42) (.bin .mul .W64 (.var 42) (.lit 2))) (.lit 8))
def c709 : Cut2 := L.cut 709 [] [] [(70, 24)] (RTok ++ [(.r12, .var 67), (.r13, .var 42)]) WTok (aliases := [(nxT, 4, 0)])

/-- The registers while the siblings are dropped. -/
def RD : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r9, .var 28), (.r14, .var 38), (.rdi, .var 54), (.rbx, .var 25), (.r15, .var 37)]
def WD : List Write := [fw 136 (.var 68), fw 8 (.var 53)] ++ WLev
def c811 : Cut2 := L.cut 811 [] [] [] [(.rsp, .ptr 0 8), (.r9, .var 28), (.r14, .var 38), (.rdi, .var 54)] WD
def c817 : Cut2 := L.cut 817 [] [(38, 16)] [] RD WD (aliases := [(.var 38, 4, 0)])
/-- The search for the first two siblings. -/
def c832 : Cut2 := L.cut 832 [] [] [] (RD ++ [(.rcx, .var 63), (.rdx, .var 61)]) WD
def c834 : Cut2 := L.cut 834 [] [(70, 16)] [] (RD ++ [(.rcx, .var 63), (.rdx, .var 61)]) WD (aliases := [(pw (.var 38) (.var 61), 4, -8)])
/-- RDX nodes are read and RAX are kept. -/
def RE : List (Reg64 × Sym) := RD ++ [(.rdx, .var 61), (.rax, .var 62)]
def c845 : Cut2 := L.cut 845 [] [] [] RE WD
def c850 : Cut2 := L.cut 850 [] [(71, 8)] [(70, 16)] (RE ++ [(.rcx, .var 63)]) WD (aliases := [(pw (.var 38) (.var 61), 4, 0), (pw (.var 38) (.var 62), 5, 8)])
def c860 : Cut2 := L.cut 860 [] [] [] (RE ++ [(.rcx, .var 63)]) WD
def c869 : Cut2 := L.cut 869 [] [] [] RE WD
def c873 : Cut2 := L.cut 873 [] [(71, 8)] [(70, 16)] RE WD (aliases := [(pw (.var 38) (.var 61), 4, 0), (pw (.var 38) (.var 62), 5, 8)])
def c881 : Cut2 := L.cut 881 [] [(71, 8)] [(70, 16)] RE WD (aliases := [(pw (.var 38) (.var 61), 4, -8), (pw (.var 38) (.var 62), 5, 8)])

/-- The registers while the numbers are halved: RAX is their count, RCX their end. -/
def RH : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r9, .var 28), (.r14, .var 38), (.rbx, .var 25), (.r15, .var 37), (.rax, .var 61)]
def WH : List Write := fw 8 (.var 53) :: WLev
def c898 : Cut2 := L.cut 898 [] [] [] (RH ++ [(.rcx, .var 62)]) WH
def c918 : Cut2 := L.cut 918 [] [] [(70, 128)] (RH ++ [(.rcx, .var 62), (.rdx, .var 63), (.rdi, .var 64), (.rsi, .var 65), (.r8, .var 66)]) WH (aliases := [(pw (.var 38) (.var 66), 4, 0)])
def c944 : Cut2 := L.cut 944 [] [] [(70, 32)] (RH ++ [(.rcx, .var 62), (.rdx, .var 63), (.r8, .var 64), (.rsi, .var 65), (.rdi, .var 66)]) WH (aliases := [(pw (.var 38) (.var 66), 4, 0)])
def c954 : Cut2 := L.cut 954 [] [] [(65, 8)] (RH ++ [(.rcx, .var 62), (.rsi, .var 65)]) WH (aliases := [(.var 65, 4, 0)])
/-- The level is done. -/
def c676 : Cut2 := L.cut 676 [] [] [] RH WH

/-- The cuts at which the walks of the levels stop, and the places that no run comes to: among them `1224`, `1227`, `1238` and `1243`, the panics of the searches. -/
def cutsB : List Nat := [676, 683, 709, 721, 725, 737, 747, 761, 782, 793, 796, 798, 805, 808, 811, 817, 832, 834, 845, 850, 860, 869, 873, 881, 898, 918, 944, 954, 960, 1019, 1043, 1224, 1227, 1238, 1243, 1277, 1279, 1313]

/-! ## The walks -/

/-- The operand of the `tzcnt` at 643. -/
def tzS : RegOrMem Width.W64 := .mem ⟨some (.reg .rsp), none, .int64 144⟩
/-- The state after this `tzcnt`, with its zero flag, which the executor leaves unknown. -/
def aftTz (v : Sym) (S : SState) : SState := (S.setFlags ⟨none, some (.cmp .eq .W64 (.un .ctz .W64 v) (.lit 0)), none, none⟩).setReg .rax (some (.un .ctz .W64 v))

sym_walk w644 := run code (jumpTable code) cutsB 644 (aftTz (.var 43) c643.S)
sym_walk w683 := run code (jumpTable code) cutsB c683.i c683.S
sym_walk w721 := run code (jumpTable code) cutsB c721.i c721.S
sym_walk w725 := run code (jumpTable code) cutsB c725.i c725.S
sym_walk w737 := run code (jumpTable code) cutsB c737.i c737.S
sym_walk w747 := run code (jumpTable code) cutsB c747.i c747.S
sym_walk w761 := run code (jumpTable code) cutsB c761.i c761.S
sym_walk w782 := run code (jumpTable code) cutsB c782.i c782.S
sym_walk w793 := run code (jumpTable code) cutsB c793.i c793.S
sym_walk w796 := run code (jumpTable code) cutsB c796.i c796.S
sym_walk w798t := run code (jumpTable code) cutsB c798t.i c798t.S
sym_walk w798l := run code (jumpTable code) cutsB c798l.i c798l.S
sym_walk w805 := run code (jumpTable code) cutsB c805.i c805.S
sym_walk w808 := run code (jumpTable code) cutsB c808.i c808.S
sym_walk w709 := run code (jumpTable code) cutsB c709.i c709.S
sym_walk w811 := run code (jumpTable code) cutsB c811.i c811.S
sym_walk w817 := run code (jumpTable code) cutsB c817.i c817.S
sym_walk w832 := run code (jumpTable code) cutsB c832.i c832.S
sym_walk w834 := run code (jumpTable code) cutsB c834.i c834.S
sym_walk w845 := run code (jumpTable code) cutsB c845.i c845.S
sym_walk w850 := run code (jumpTable code) cutsB c850.i c850.S
sym_walk w860 := run code (jumpTable code) cutsB c860.i c860.S
sym_walk w869 := run code (jumpTable code) cutsB c869.i c869.S
sym_walk w873 := run code (jumpTable code) cutsB c873.i c873.S
sym_walk w881 := run code (jumpTable code) cutsB c881.i c881.S
sym_walk w898 := run code (jumpTable code) cutsB c898.i c898.S
sym_walk w918 := run code (jumpTable code) cutsB c918.i c918.S
sym_walk w944 := run code (jumpTable code) cutsB c944.i c944.S
sym_walk w954 := run code (jumpTable code) cutsB c954.i c954.S
sym_walk w676 := run code (jumpTable code) cutsB c676.i c676.S

end

end ProverX64V3Clmul.Whir.LigeroOpen
