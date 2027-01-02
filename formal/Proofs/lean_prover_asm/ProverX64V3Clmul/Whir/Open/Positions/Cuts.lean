module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public import Bridge.ProverX64V3Clmul.Code.Commit.CutTreeGroupPositions
public import Elf.X64.Sym.Cfg.Got
public meta import ProverX64V3Clmul.Whir.Open.HeapWalk.Kit
public meta import Bridge.ProverX64V3Clmul.Code.Commit.CutTreeGroupPositions
public meta import Elf.X64.Sym.Cfg.Got

/-!
# `CutTree::group_positions`: the cuts

The frame (region `0`) has 128 bytes: the callee's return slot, the code's 72 bytes from `8` on, the six saved registers from `80` on; the return address is at `128`. In it the new `Vec` is at `8`
(capacity, buffer, length), the result's address at `40`, and the groups' `Vec` at `48`. Regions `1` and `2` are the GOT slots of `malloc` and `free`.

Ghosts: `19` the cut, `20`, `21`, `22` the groups' capacity, buffer and number; `23`, `24` the new `Vec`'s capacity and buffer, `25` its length; `26` the last leaf taken and one more, `27` the
end of the group, `28` the address of the next group, `29` the end of the groups; `30`, `31` the bases of a read and a written region; `32` the leaf to write; `33` the first capacity.

The cuts: `c0` the entry, `c12` after `groups`, `c17` the first group, `c61` its leaves, `c89` after `malloc`, `c79` the failure's entry, `c93` the first leaf; `c110` a leaf is done, `c114` the next leaf is known, `c106` it is written, `c128`
after a growth; `c133` the next group; `c152` the end.
-/

namespace ProverX64V3Clmul.Whir.Open.Positions

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

def L0 : Lay where
  F := 128
  ro := [(18, 8), (34, 8)]
  labs := [(gotLabel "malloc", 1), (gotLabel "free", 2)]
  words := [⟨0, 128, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "free"⟩]

/-- From the pushes on: the saved registers. -/
def L : Lay where
  F := 128
  ro := [(18, 8), (34, 8)]
  labs := [(gotLabel "malloc", 1), (gotLabel "free", 2)]
  words := [⟨0, 128, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "free"⟩, ⟨0, 120, 8, .var 7⟩, ⟨0, 112, 8, .var 15⟩, ⟨0, 104, 8, .var 14⟩, ⟨0, 96, 8, .var 13⟩,
    ⟨0, 88, 8, .var 12⟩, ⟨0, 80, 8, .var 1⟩]

/-- The groups' `Vec`. -/
def gW : List Write := [⟨0, 48, 8, .var 20⟩, ⟨0, 56, 8, .var 21⟩]

/-- The result's address, too. -/
def rW : List Write := ⟨0, 40, 8, .var 5⟩ :: gW

/-- The new `Vec`, too. -/
def vW : List Write := [⟨0, 8, 8, .var 23⟩, ⟨0, 16, 8, .var 24⟩, ⟨0, 24, 8, .var 25⟩] ++ rW

def c0 : Cut2 := L0.cut 0 [] [] [] [(.rsp, .ptr 0 128), (.rcx, .var 2), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .var 5), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13),
  (.r14, .var 14), (.r15, .var 15)] [] (ret := 12)

def c12 : Cut2 := L.cut 12 [] [] [] [(.rsp, .ptr 0 8), (.r14, .var 4), (.r12, .var 5)] (⟨0, 64, 8, .var 22⟩ :: gW)

/-- The first group. -/
def c17 : Cut2 := L.cut 17 [] [(21, 8)] [] [(.rsp, .ptr 0 8), (.r14, .var 19), (.r12, .var 5), (.rbx, .var 22), (.rdx, .var 21)] gW (aliases := [(.var 21, 3, 0)])

/-- The first group's leaves are known. -/
def c61 : Cut2 := L.cut 61 [] [] [] [(.rsp, .ptr 0 8), (.r14, .var 19), (.rbx, .var 22), (.rdx, .var 21), (.r15, .var 26), (.rbp, .var 27), (.r13, .var 28)] rW (ret := 89)

/-- The block was refused. -/
def c79 : Cut2 := L.cut 79 [] [] [] [(.rsp, .ptr 0 8), (.rdi, .lit 8)] [] (ret := 81)

def c89 : Cut2 := L.cut 89 [] [] [] [(.rsp, .ptr 0 8), (.r14, .var 19), (.r12, .var 33), (.rbx, .var 22), (.rax, .var 24), (.r15, .var 26), (.rbp, .var 27), (.r13, .var 28)]
  (⟨0, 32, 8, .var 21⟩ :: ⟨0, 72, 8, .var 35⟩ :: rW)

def c93 : Cut2 := L.cut 93 [] [] [(24, 8)] [(.rsp, .ptr 0 8), (.r14, .var 19), (.r12, .var 33), (.rbx, .var 22), (.rdx, .var 21), (.rax, .var 24), (.r15, .var 26), (.rbp, .var 27), (.r13, .var 28),
  (.rcx, .bin .add .W64 (.var 26) (.lit 1))] rW (aliases := [(.var 24, 3, 0)])

/-- The registers of the loop. -/
def R : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r14, .var 19), (.rbx, .var 29), (.rbp, .var 27), (.r13, .var 28), (.r15, .var 25)]

def c110 : Cut2 := L.cut 110 [] [] [] (R ++ [(.rax, .var 24), (.rcx, .var 26)]) vW

def c114 : Cut2 := L.cut 114 [] [] [] (R ++ [(.rax, .var 24), (.r12, .var 32)]) vW (ret := 128)

def c128 : Cut2 := L.cut 128 [] [] [] (R ++ [(.r12, .var 32)]) vW

def c106 : Cut2 := L.cut 106 [] [] [(31, 8)] (R ++ [(.rax, .var 24), (.r12, .var 32), (.rcx, .var 26)]) vW (aliases := [(.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 25) (.lit 8)), 3, 0)])

def c133 : Cut2 := L.cut 133 [] [(30, 8)] [] (R ++ [(.rax, .var 24)]) vW (aliases := [(.var 28, 3, 0)])

def c152 : Cut2 := L.cut 152 [] [] [(5, 24)] [(.rsp, .ptr 0 8)] ([⟨0, 8, 8, .var 23⟩, ⟨0, 16, 8, .var 24⟩, ⟨0, 24, 8, .var 25⟩, ⟨0, 40, 8, .ptr 3 0⟩] ++ gW) (aliases := [(.var 5, 3, 0)])

def cuts : List Nat := [17, 61, 79, 93, 106, 110, 114, 133, 152]

end

end ProverX64V3Clmul.Whir.Open.Positions
