module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.FoldWord
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public meta import ProverAsm.Bus.X64.Products.Kit.Path
public meta import ProverAsm.Bus.X64.Products.FoldWord
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# A step of one level: the walks besides the six inlined `add_scalar` (x86-64)

From the head of the steps (1457) to the head of the next (1457) or to the walk's end (1358). Node `2 t + s` is the left or the right child of the root of the tree `t`.

| template | directive | from there |
|---|---|---|
| `atDraw` | 1457 | the combiner is drawn |
| `atPar` | 1476 | the parity of the number of levels left |
| `atPick t` | 1485, 1511, 1540 | the tree's level of two nodes: RAX is the left one, RCX the right one, which is the constant one where the level stores one node |
| `atLoad t` | 1497, 1523, 1552 | the two nodes' limbs |
| `atDraw2` | 1794 | the challenge is drawn |
| `atFold` | 1810 | the three values, and the call of `malloc` for the point |
| `atGot`, `atPut` | 1979, 1981 | its answer; the challenge goes to the buffer and the old point is freed |
| `atNext` | 1447 | the head of the next step, or the walk's end |
-/

namespace ProverAsm.Bus.X64.Products.One

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Bus.X64.ProductsInto.Kernel (xo)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The label of the constant one. -/
def oneL : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"

/-- **The combiner's draw**; `atDraw2` **the challenge's.** -/
def atDraw : Cut2 := drawCut 1457 1476 [] [fw 64 (.ptr 1 0)]
@[inherit_doc atDraw] def atDraw2 : Cut2 := drawCut 1794 1810 [(.rcx, .ptr 1 0)] []

/-- The word that has the address of the `Vec` of levels of the tree `t`; the length is at the next. -/
def outAt (t : Nat) : Nat := 2632 + 24 * t

/-- **The parity of the number of levels left**, ghost 23: an odd one goes on, and its level is one of the 25 levels of the first tree. -/
def atPar : Cut2 where
  i := 1476
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 23)]
  words := [fw 2640 (.var 25)]

/-- **The level of the tree `t` is picked.** Region 1 is its `Vec`, region 2 its first node, region 3 the constant one. Ghosts: 21 R12, 22 the address of the `Vec` of levels, 24 the level's number of nodes. -/
def atPick (t : Nat) : Cut2 where
  i := [1485, 1511, 1540].getD t 0
  rs := [(17, frameSize), (18, 24), (19, 24), (20, 24)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 21)]
  words := [⟨1, 8, 8, .ptr 2 0⟩, ⟨1, 16, 8, .var 24⟩, fw (outAt t) (.var 22)]
  labels := [(oneL, 3)]
  aliases := [(.bin .add .W64 (.var 22) (.var 21), 1, 16)]
  ro := [1, 2, 3]

/-- The words that have the nodes' limbs, for the tree `t`: the offset, the node, the limb. -/
def nodeWs : Nat → List (Nat × Nat × Nat)
  | 0 => [(224, 0, 2), (96, 0, 0), (160, 0, 1), (48, 1, 2)]
  | 1 => [(40, 2, 2), (576, 2, 0), (584, 2, 1), (1440, 2, 0), (56, 2, 1), (336, 3, 0), (464, 3, 2)]
  | _ => [(304, 4, 2), (384, 4, 0), (392, 4, 1), (352, 5, 0), (360, 5, 1), (512, 5, 2)]

/-- **The nodes of the tree `t` are loaded**: regions 1 and 2, limbs the ghosts from 30 on; region 3 is the `ProverState`'s first word. Ghosts 24 and 25: the level of the nodes, and the number of levels of the next tree. -/
def atLoad (t : Nat) : Cut2 where
  i := [1497, 1523, 1552].getD t 0
  rs := [(17, frameSize), (18, 24), (19, 24), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.rcx, .ptr 2 0)]
  words := ((List.range 3).map fun m ↦ ⟨1, 8 * m, 8, .var (30 + m)⟩) ++ ((List.range 3).map fun m ↦ ⟨2, 8 * m, 8, .var (33 + m)⟩) ++ [⟨3, 0, 8, .lit 0⟩, fw 64 (.ptr 3 0), fw 128 (.var 24)] ++
    if t < 2 then [fw (2664 + 24 * t) (.var 25)] else []
  bounds := frameBounds [(576, 16), (384, 16), (352, 16)]
  ro := [1, 2, 3]

/-- Limb `m` of the node `e`, and of the sum of the nodes of the tree `t`. -/
def nodeS (e m : Nat) : Sym := .var (30 + 3 * e + m)
@[inherit_doc nodeS] def diffS (t m : Nat) : Sym := xo (nodeS (2 * t) m) (nodeS (2 * t + 1) m)

/-- **The values are computed**: ghosts 20 to 22 are the challenge's limbs, 30 to 47 the nodes'. Region 1 is the table of the reduction, region 2 the GOT slot of `malloc`. -/
def atFold : Cut2 where
  i := 1810
  rs := [(17, frameSize), (18, 16), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, nodeS 1 0), (.r14, nodeS 1 1), (.r15, nodeS 3 1)]
  words := [⟨1, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨1, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩, ⟨2, 0, 8, .label "malloc"⟩, fw 672 (.var 20), fw 680 (.var 21), fw 688 (.var 22)] ++
    (nodeWs 0 ++ nodeWs 1 ++ nodeWs 2).map fun w ↦ fw w.1 (nodeS w.2.1 w.2.2)
  labels := [(".LCPI384_6", 1), (gotLabel "malloc", 2)]
  bounds := alignFact 1 16 :: frameBounds [(672, 16), (384, 16), (352, 16), (576, 16), (2992, 16)]
  ro := [1, 2]
  ret := 1979

/-- **The answer of `malloc`**: the buffer, or `0`. -/
def atGot : Cut2 where
  i := 1979
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 19)]
  words := []
  ret := 8786

/-- **The buffer** is region 1, the slot of `free` region 2; ghosts 20 to 22 are the challenge, 23 and 24 the old point's capacity and buffer. -/
def atPut : Cut2 where
  i := 1981
  rs := [(17, frameSize), (18, 24), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]
  words := [⟨2, 0, 8, .label "free"⟩, fw 672 (.var 20), fw 680 (.var 21), fw 688 (.var 22), fw 80 (.var 23), fw 32 (.var 24)]
  labels := [(gotLabel "free", 2)]
  bounds := frameBounds [(672, 16)]
  ro := [2]
  ret := 1990

/-- **The next step's registers**: 20 is the point's buffer, 21 R12, 22 the number of levels left. Directive 1990 jumps to 1447. -/
def atNext (i : Nat) : Cut2 where
  i := i
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 20), (.r12, .var 21)]
  words := [fw 128 (.var 22)]

/-- The jumps' targets on the way, and the starts of the panics. -/
def cuts : List Nat := [1447, 1476, 1485, 1497, 1511, 1523, 1540, 1552, 1564, 1981, 1358, 1457, 2039, 8742, 8764, 8932]

sym_walk wDraw := run code jumpTargets cuts atDraw.i atDraw.S
sym_walk wDraw2 := run code jumpTargets cuts atDraw2.i atDraw2.S
sym_walk wPar := run code jumpTargets cuts atPar.i atPar.S
sym_walk wPick0 := run code jumpTargets cuts (atPick 0).i (atPick 0).S
sym_walk wPick1 := run code jumpTargets cuts (atPick 1).i (atPick 1).S
sym_walk wPick2 := run code jumpTargets cuts (atPick 2).i (atPick 2).S
sym_walk wLoad0 := run code jumpTargets cuts (atLoad 0).i (atLoad 0).S
sym_walk wLoad1 := run code jumpTargets cuts (atLoad 1).i (atLoad 1).S
sym_walk wLoad2 := run code jumpTargets cuts (atLoad 2).i (atLoad 2).S
sym_walk wFold := run code jumpTargets cuts atFold.i atFold.S
sym_walk wGot := run code jumpTargets cuts atGot.i atGot.S
sym_walk wPut := run code jumpTargets cuts atPut.i atPut.S
sym_walk wJump := run code jumpTargets [1447] (atNext 1990).i (atNext 1990).S
sym_walk wNext := run code jumpTargets cuts (atNext 1447).i (atNext 1447).S

end

end ProverAsm.Bus.X64.Products.One
