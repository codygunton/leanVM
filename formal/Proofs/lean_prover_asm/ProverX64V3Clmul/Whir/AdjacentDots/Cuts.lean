module

public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.RunLayers.Learn

/-!
# `whir::adjacent_dots`: its cuts (x86-64)

The frame has `920` bytes below the return address: six pushed registers, `744` bytes, and the `128` bytes below RSP that the code also uses.
The regions: `0` the frame, `1` the output, `2` the constant one; in a block's code, `3` and `4` the sixteen elements of `f` and of `b`; in the code of a single
pair, `3` and `4` its two elements of each.

The cuts: `entry`; `c39` a block's start; `b67` its two regions found; `b106` to `b628` its code; `c664` past the blocks; `c688` a pair's start, its two
regions there; `c757` all done.

Ghosts: `2`, `4` the addresses of `b` and `f`, `3`, `8` their lengths; `44`, `45` the blocks of each, `46` the smaller number; `47`, `48` the first pair's addresses,
`49` the pairs' bytes; `208` the block, `209` the offset of a block or of a pair; `210`, `211` the bases of `3` and `4`. The names of `Terms` are the ghosts from `100` on: the
elements' words, `184` to `195` the sums of the single pairs, `196` to `207` the sums. The ghosts from `220` on are a cut's own.
-/

namespace ProverX64V3Clmul.Whir.AdjacentDots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Commit.X64.RunLayers

@[expose] public section

/-- The frame below the return address. -/
abbrev fsz : Nat := 920

/-- The constant one. -/
def oneL : Label := ".LCPI721_0"

def labs : List (Label × Nat) := [(oneL, 8)]

def rsE : List (Nat × Nat) := [(17, 928), (5, 96), (18, 8)]

def savedW : List Write :=
  [⟨0, 920, 8, .var 16⟩, ⟨0, 912, 8, .var 7⟩, ⟨0, 904, 8, .var 15⟩, ⟨0, 896, 8, .var 14⟩, ⟨0, 888, 8, .var 13⟩, ⟨0, 880, 8, .var 12⟩, ⟨0, 872, 8, .var 1⟩,
    ⟨2, 0, 8, .lit 1⟩]

/-- The frame's vector that the code stores by an aligned move. -/
def bd : List (Sym × Nat) := [alignFactAt 0 112 16]

def dirtyF : List (Nat × Nat × Nat) := [(0, 0, 920)]
def dirtyO : List (Nat × Nat × Nat) := [(0, 0, 920), (1, 0, 96)]

/-- **The entry**. -/
def entry : Cut2 := { Cut2.entry fsz [(5, 96)] labs [⟨2, 0, 8, .lit 1⟩] 0 [2] bd with born := [1] }

/-- A cut with the regions `more` past the constant's. -/
def mk (i : Nat) (more : List (Nat × Nat)) (al : List (Sym × Nat × Int)) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  { i, rs := rsE ++ more, ro := [2, 3, 4], labels := [(oneL, 2)], dirty := dirtyF, bounds := bd, born := [1], aliases := al
    regs := (.rsp, .ptr 0 128) :: regs, words := words ++ savedW }

/-- The words that the blocks' loop keeps. -/
def loopW : List Write :=
  [⟨0, 0, 8, .var 44⟩, ⟨0, 8, 8, .var 8⟩, ⟨0, 16, 8, .var 45⟩, ⟨0, 24, 8, .var 3⟩, ⟨0, 32, 8, .ptr 1 0⟩, ⟨0, 40, 8, .var 46⟩, ⟨0, 160, 8, .lit 1⟩,
    ⟨0, 168, 8, .lit 1⟩, ⟨0, 176, 8, .lit 1⟩, ⟨0, 184, 8, .lit 1⟩]

/-- **A block's start**: RBX its number. -/
def c39 : Cut2 :=
  mk 39 [] [] [(.rcx, .var 2), (.rsi, .var 4), (.rbx, .var 208), (.rbp, .var 196), (.r12, .var 197), (.r15, .var 199), (.r9, .var 200), (.rdi, .var 201),
    (.rax, .var 202), (.r13, .var 203), (.rdx, .var 204), (.r11, .var 205), (.r8, .var 206), (.r10, .var 207)] (⟨0, 48, 8, .var 198⟩ :: loopW)

def ad (a b : Sym) : Sym := .bin .add .W64 a b

/-- The words of the sixteen elements of `f` and of `b`, by region, offset and ghost. -/
def blockW : List (Nat × Nat × Nat) :=
  (List.range 48).map (fun j ↦ (3, 8 * j, 100 + j)) ++ (List.range 48).map fun j ↦ (4, 8 * j, 148 + j)

def wOf (ws : List (Nat × Nat × Nat)) : List Write := ws.map fun w ↦ ⟨w.1, w.2.1, 8, .var w.2.2⟩

def mkB (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  mk i [(210, 384), (211, 384)] [(ad (.var 4) (.var 209), 3, 0), (ad (.var 2) (.var 209), 4, 0)] regs (words ++ loopW)

/-- **A block's elements found**: R14 their offset. -/
def b67' : Cut2 :=
  mkB 67 [(.rcx, .var 2), (.rsi, .var 4), (.rbx, .var 208), (.r14, .var 209), (.r10, .var 207)]
    [⟨0, 48, 8, .var 196⟩, ⟨0, 56, 8, .var 197⟩, ⟨0, 64, 8, .var 198⟩, ⟨0, 72, 8, .var 199⟩, ⟨0, 80, 8, .var 200⟩, ⟨0, 88, 8, .var 201⟩, ⟨0, 96, 8, .var 202⟩,
      ⟨0, 104, 8, .var 203⟩, ⟨0, 112, 8, .var 206⟩, ⟨0, 120, 8, .var 208⟩, ⟨0, 832, 8, .var 204⟩, ⟨0, 840, 8, .var 205⟩, ⟨0, 848, 8, .lit 0⟩, ⟨0, 856, 8, .lit 0⟩]

def b67 : Cut2 := blockW.foldl learn b67'

/-- In a block's code, its elements named. -/
def mkBL (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 := mkB i regs (words ++ wOf blockW)

def b106 : Cut2 :=
  mkBL 106 [
    (.rbx, .var 208), (.rcx, .var 2), (.rsi, .var 4), (.r10, .var 207), (.r14, .var 209)] [
    ⟨0, 48, 8, .var 220⟩, ⟨0, 56, 8, .var 221⟩, ⟨0, 64, 8, .var 222⟩, ⟨0, 72, 8, .var 223⟩, ⟨0, 80, 8, .var 224⟩, ⟨0, 88, 8, .var 225⟩,
    ⟨0, 96, 8, .var 226⟩, ⟨0, 104, 8, .var 227⟩, ⟨0, 112, 8, .var 228⟩, ⟨0, 120, 8, .var 208⟩, ⟨0, 544, 8, .var 229⟩, ⟨0, 552, 8, .var 230⟩,
    ⟨0, 560, 8, .var 231⟩, ⟨0, 568, 8, .var 232⟩, ⟨0, 704, 8, .var 233⟩, ⟨0, 712, 8, .var 234⟩, ⟨0, 720, 8, .var 235⟩, ⟨0, 728, 8, .var 236⟩,
    ⟨0, 800, 8, .var 237⟩, ⟨0, 808, 8, .var 238⟩, ⟨0, 816, 8, .var 239⟩, ⟨0, 824, 8, .var 240⟩, ⟨0, 832, 8, .var 241⟩, ⟨0, 840, 8, .var 242⟩,
    ⟨0, 848, 8, .var 243⟩, ⟨0, 856, 8, .var 244⟩]

def b145 : Cut2 :=
  mkBL 145 [
    (.rbx, .var 208), (.rcx, .var 2), (.rsi, .var 4), (.r10, .var 207), (.r14, .var 209)] [
    ⟨0, 48, 8, .var 220⟩, ⟨0, 56, 8, .var 221⟩, ⟨0, 64, 8, .var 222⟩, ⟨0, 72, 8, .var 223⟩, ⟨0, 80, 8, .var 224⟩, ⟨0, 88, 8, .var 225⟩,
    ⟨0, 96, 8, .var 226⟩, ⟨0, 104, 8, .var 227⟩, ⟨0, 112, 8, .var 228⟩, ⟨0, 120, 8, .var 208⟩, ⟨0, 512, 8, .var 229⟩, ⟨0, 520, 8, .var 230⟩,
    ⟨0, 528, 8, .var 231⟩, ⟨0, 536, 8, .var 232⟩, ⟨0, 544, 8, .var 233⟩, ⟨0, 552, 8, .var 234⟩, ⟨0, 560, 8, .var 235⟩, ⟨0, 568, 8, .var 236⟩,
    ⟨0, 704, 8, .var 237⟩, ⟨0, 712, 8, .var 238⟩, ⟨0, 720, 8, .var 239⟩, ⟨0, 728, 8, .var 240⟩, ⟨0, 736, 8, .var 241⟩, ⟨0, 744, 8, .var 242⟩,
    ⟨0, 752, 8, .var 243⟩, ⟨0, 760, 8, .var 244⟩, ⟨0, 768, 8, .var 245⟩, ⟨0, 776, 8, .var 246⟩, ⟨0, 784, 8, .var 247⟩, ⟨0, 792, 8, .var 248⟩,
    ⟨0, 800, 8, .var 249⟩, ⟨0, 808, 8, .var 250⟩, ⟨0, 816, 8, .var 251⟩, ⟨0, 824, 8, .var 252⟩, ⟨0, 832, 8, .var 253⟩, ⟨0, 840, 8, .var 254⟩,
    ⟨0, 848, 8, .var 255⟩, ⟨0, 856, 8, .var 256⟩]

def b184 : Cut2 :=
  mkBL 184 [
    (.rbx, .var 208), (.rcx, .var 2), (.rsi, .var 4), (.r10, .var 207), (.r14, .var 209)] [
    ⟨0, 48, 8, .var 220⟩, ⟨0, 56, 8, .var 221⟩, ⟨0, 64, 8, .var 222⟩, ⟨0, 72, 8, .var 223⟩, ⟨0, 80, 8, .var 224⟩, ⟨0, 88, 8, .var 225⟩,
    ⟨0, 96, 8, .var 226⟩, ⟨0, 104, 8, .var 227⟩, ⟨0, 112, 8, .var 228⟩, ⟨0, 120, 8, .var 208⟩, ⟨0, 480, 8, .var 229⟩, ⟨0, 488, 8, .var 230⟩,
    ⟨0, 496, 8, .var 231⟩, ⟨0, 504, 8, .var 232⟩, ⟨0, 512, 8, .var 233⟩, ⟨0, 520, 8, .var 234⟩, ⟨0, 528, 8, .var 235⟩, ⟨0, 536, 8, .var 236⟩,
    ⟨0, 544, 8, .var 237⟩, ⟨0, 552, 8, .var 238⟩, ⟨0, 560, 8, .var 239⟩, ⟨0, 568, 8, .var 240⟩, ⟨0, 640, 8, .var 241⟩, ⟨0, 648, 8, .var 242⟩,
    ⟨0, 656, 8, .var 243⟩, ⟨0, 664, 8, .var 244⟩, ⟨0, 672, 8, .var 245⟩, ⟨0, 680, 8, .var 246⟩, ⟨0, 688, 8, .var 247⟩, ⟨0, 696, 8, .var 248⟩,
    ⟨0, 704, 8, .var 249⟩, ⟨0, 712, 8, .var 250⟩, ⟨0, 720, 8, .var 251⟩, ⟨0, 728, 8, .var 252⟩, ⟨0, 736, 8, .var 253⟩, ⟨0, 744, 8, .var 254⟩,
    ⟨0, 752, 8, .var 255⟩, ⟨0, 760, 8, .var 256⟩, ⟨0, 768, 8, .var 257⟩, ⟨0, 776, 8, .var 258⟩, ⟨0, 784, 8, .var 259⟩, ⟨0, 792, 8, .var 260⟩,
    ⟨0, 800, 8, .var 261⟩, ⟨0, 808, 8, .var 262⟩, ⟨0, 816, 8, .var 263⟩, ⟨0, 824, 8, .var 264⟩, ⟨0, 832, 8, .var 265⟩, ⟨0, 840, 8, .var 266⟩,
    ⟨0, 848, 8, .var 267⟩, ⟨0, 856, 8, .var 268⟩]

def b223 : Cut2 :=
  { mkBL 223 [
    (.rbx, .var 208), (.rcx, .var 2), (.rsi, .var 4), (.r10, .var 207), (.r14, .var 209)] [
    ⟨0, 48, 8, .var 224⟩, ⟨0, 56, 8, .var 225⟩, ⟨0, 64, 8, .var 226⟩, ⟨0, 72, 8, .var 227⟩, ⟨0, 80, 8, .var 228⟩, ⟨0, 88, 8, .var 229⟩,
    ⟨0, 96, 8, .var 230⟩, ⟨0, 104, 8, .var 231⟩, ⟨0, 112, 8, .var 232⟩, ⟨0, 120, 8, .var 208⟩, ⟨0, 224, 8, .var 233⟩, ⟨0, 232, 8, .var 234⟩,
    ⟨0, 240, 8, .var 235⟩, ⟨0, 248, 8, .var 236⟩, ⟨0, 480, 8, .var 237⟩, ⟨0, 488, 8, .var 238⟩, ⟨0, 496, 8, .var 239⟩, ⟨0, 504, 8, .var 240⟩,
    ⟨0, 512, 8, .var 241⟩, ⟨0, 520, 8, .var 242⟩, ⟨0, 528, 8, .var 243⟩, ⟨0, 536, 8, .var 244⟩, ⟨0, 544, 8, .var 245⟩, ⟨0, 552, 8, .var 246⟩,
    ⟨0, 560, 8, .var 247⟩, ⟨0, 568, 8, .var 248⟩, ⟨0, 576, 8, .var 249⟩, ⟨0, 584, 8, .var 250⟩, ⟨0, 592, 8, .var 251⟩, ⟨0, 600, 8, .var 252⟩,
    ⟨0, 608, 8, .var 253⟩, ⟨0, 616, 8, .var 254⟩, ⟨0, 624, 8, .var 255⟩, ⟨0, 632, 8, .var 256⟩, ⟨0, 640, 8, .var 257⟩, ⟨0, 648, 8, .var 258⟩,
    ⟨0, 656, 8, .var 259⟩, ⟨0, 664, 8, .var 260⟩, ⟨0, 672, 8, .var 261⟩, ⟨0, 680, 8, .var 262⟩, ⟨0, 688, 8, .var 263⟩, ⟨0, 696, 8, .var 264⟩,
    ⟨0, 704, 8, .var 265⟩, ⟨0, 712, 8, .var 266⟩, ⟨0, 720, 8, .var 267⟩, ⟨0, 728, 8, .var 268⟩, ⟨0, 736, 8, .var 269⟩, ⟨0, 744, 8, .var 270⟩,
    ⟨0, 752, 8, .var 271⟩, ⟨0, 760, 8, .var 272⟩, ⟨0, 768, 8, .var 273⟩, ⟨0, 776, 8, .var 274⟩, ⟨0, 784, 8, .var 275⟩, ⟨0, 792, 8, .var 276⟩,
    ⟨0, 800, 8, .var 277⟩, ⟨0, 808, 8, .var 278⟩, ⟨0, 816, 8, .var 279⟩, ⟨0, 824, 8, .var 280⟩, ⟨0, 832, 8, .var 281⟩, ⟨0, 840, 8, .var 282⟩,
    ⟨0, 848, 8, .var 283⟩, ⟨0, 856, 8, .var 284⟩] with
    vregs := [
    (.mm10, [.var 220, .var 221, .var 222, .var 223])] }

def b285 : Cut2 :=
  { mkBL 285 [
    (.rbx, .var 208), (.rcx, .var 2), (.rsi, .var 4), (.r10, .var 207), (.r14, .var 209)] [
    ⟨0, 48, 8, .var 228⟩, ⟨0, 56, 8, .var 229⟩, ⟨0, 64, 8, .var 230⟩, ⟨0, 72, 8, .var 231⟩, ⟨0, 80, 8, .var 232⟩, ⟨0, 88, 8, .var 233⟩,
    ⟨0, 96, 8, .var 234⟩, ⟨0, 104, 8, .var 235⟩, ⟨0, 112, 8, .var 236⟩, ⟨0, 120, 8, .var 208⟩, ⟨0, 128, 8, .var 237⟩, ⟨0, 136, 8, .var 238⟩,
    ⟨0, 144, 8, .var 239⟩, ⟨0, 152, 8, .var 240⟩, ⟨0, 224, 8, .var 241⟩, ⟨0, 232, 8, .var 242⟩, ⟨0, 240, 8, .var 243⟩, ⟨0, 248, 8, .var 244⟩,
    ⟨0, 448, 8, .var 245⟩, ⟨0, 456, 8, .var 246⟩, ⟨0, 464, 8, .var 247⟩, ⟨0, 472, 8, .var 248⟩, ⟨0, 480, 8, .var 249⟩, ⟨0, 488, 8, .var 250⟩,
    ⟨0, 496, 8, .var 251⟩, ⟨0, 504, 8, .var 252⟩, ⟨0, 512, 8, .var 253⟩, ⟨0, 520, 8, .var 254⟩, ⟨0, 528, 8, .var 255⟩, ⟨0, 536, 8, .var 256⟩,
    ⟨0, 544, 8, .var 257⟩, ⟨0, 552, 8, .var 258⟩, ⟨0, 560, 8, .var 259⟩, ⟨0, 568, 8, .var 260⟩, ⟨0, 576, 8, .var 261⟩, ⟨0, 584, 8, .var 262⟩,
    ⟨0, 592, 8, .var 263⟩, ⟨0, 600, 8, .var 264⟩, ⟨0, 608, 8, .var 265⟩, ⟨0, 616, 8, .var 266⟩, ⟨0, 624, 8, .var 267⟩, ⟨0, 632, 8, .var 268⟩,
    ⟨0, 640, 8, .var 269⟩, ⟨0, 648, 8, .var 270⟩, ⟨0, 656, 8, .var 271⟩, ⟨0, 664, 8, .var 272⟩, ⟨0, 672, 8, .var 273⟩, ⟨0, 680, 8, .var 274⟩,
    ⟨0, 688, 8, .var 275⟩, ⟨0, 696, 8, .var 276⟩, ⟨0, 704, 8, .var 277⟩, ⟨0, 712, 8, .var 278⟩, ⟨0, 720, 8, .var 279⟩, ⟨0, 728, 8, .var 280⟩,
    ⟨0, 736, 8, .var 281⟩, ⟨0, 744, 8, .var 282⟩, ⟨0, 752, 8, .var 283⟩, ⟨0, 760, 8, .var 284⟩, ⟨0, 768, 8, .var 285⟩, ⟨0, 776, 8, .var 286⟩,
    ⟨0, 784, 8, .var 287⟩, ⟨0, 792, 8, .var 288⟩, ⟨0, 800, 8, .var 289⟩, ⟨0, 808, 8, .var 290⟩, ⟨0, 816, 8, .var 291⟩, ⟨0, 824, 8, .var 292⟩,
    ⟨0, 832, 8, .var 293⟩, ⟨0, 840, 8, .var 294⟩, ⟨0, 848, 8, .var 295⟩, ⟨0, 856, 8, .var 296⟩] with
    vregs := [
    (.mm7, [.var 220, .var 221, .var 222, .var 223]), (.mm10, [.var 224, .var 225, .var 226, .var 227])] }

def b346 : Cut2 :=
  { mkBL 346 [
    (.rbx, .var 208), (.rcx, .var 2), (.rsi, .var 4), (.r10, .var 207), (.r14, .var 209)] [
    ⟨0, 48, 8, .var 236⟩, ⟨0, 56, 8, .var 237⟩, ⟨0, 64, 8, .var 238⟩, ⟨0, 72, 8, .var 239⟩, ⟨0, 80, 8, .var 240⟩, ⟨0, 88, 8, .var 241⟩,
    ⟨0, 96, 8, .var 242⟩, ⟨0, 104, 8, .var 243⟩, ⟨0, 112, 8, .var 244⟩, ⟨0, 120, 8, .var 208⟩, ⟨0, 128, 8, .var 245⟩, ⟨0, 136, 8, .var 246⟩,
    ⟨0, 144, 8, .var 247⟩, ⟨0, 152, 8, .var 248⟩, ⟨0, 224, 8, .var 249⟩, ⟨0, 232, 8, .var 250⟩, ⟨0, 240, 8, .var 251⟩, ⟨0, 248, 8, .var 252⟩,
    ⟨0, 416, 8, .var 253⟩, ⟨0, 424, 8, .var 254⟩, ⟨0, 432, 8, .var 255⟩, ⟨0, 440, 8, .var 256⟩, ⟨0, 448, 8, .var 257⟩, ⟨0, 456, 8, .var 258⟩,
    ⟨0, 464, 8, .var 259⟩, ⟨0, 472, 8, .var 260⟩, ⟨0, 480, 8, .var 261⟩, ⟨0, 488, 8, .var 262⟩, ⟨0, 496, 8, .var 263⟩, ⟨0, 504, 8, .var 264⟩,
    ⟨0, 512, 8, .var 265⟩, ⟨0, 520, 8, .var 266⟩, ⟨0, 528, 8, .var 267⟩, ⟨0, 536, 8, .var 268⟩, ⟨0, 544, 8, .var 269⟩, ⟨0, 552, 8, .var 270⟩,
    ⟨0, 560, 8, .var 271⟩, ⟨0, 568, 8, .var 272⟩, ⟨0, 576, 8, .var 273⟩, ⟨0, 584, 8, .var 274⟩, ⟨0, 592, 8, .var 275⟩, ⟨0, 600, 8, .var 276⟩,
    ⟨0, 608, 8, .var 277⟩, ⟨0, 616, 8, .var 278⟩, ⟨0, 624, 8, .var 279⟩, ⟨0, 632, 8, .var 280⟩, ⟨0, 640, 8, .var 281⟩, ⟨0, 648, 8, .var 282⟩,
    ⟨0, 656, 8, .var 283⟩, ⟨0, 664, 8, .var 284⟩, ⟨0, 672, 8, .var 285⟩, ⟨0, 680, 8, .var 286⟩, ⟨0, 688, 8, .var 287⟩, ⟨0, 696, 8, .var 288⟩,
    ⟨0, 704, 8, .var 289⟩, ⟨0, 712, 8, .var 290⟩, ⟨0, 720, 8, .var 291⟩, ⟨0, 728, 8, .var 292⟩, ⟨0, 736, 8, .var 293⟩, ⟨0, 744, 8, .var 294⟩,
    ⟨0, 752, 8, .var 295⟩, ⟨0, 760, 8, .var 296⟩, ⟨0, 768, 8, .var 297⟩, ⟨0, 776, 8, .var 298⟩, ⟨0, 784, 8, .var 299⟩, ⟨0, 792, 8, .var 300⟩,
    ⟨0, 800, 8, .var 301⟩, ⟨0, 808, 8, .var 302⟩, ⟨0, 816, 8, .var 303⟩, ⟨0, 824, 8, .var 304⟩, ⟨0, 832, 8, .var 305⟩, ⟨0, 840, 8, .var 306⟩,
    ⟨0, 848, 8, .var 307⟩, ⟨0, 856, 8, .var 308⟩] with
    vregs := [
    (.mm6, [.var 220, .var 221, .var 222, .var 223]), (.mm7, [.var 224, .var 225, .var 226, .var 227]),
    (.mm8, [.var 228, .var 229, .var 230, .var 231]), (.mm10, [.var 232, .var 233, .var 234, .var 235])] }

def b409 : Cut2 :=
  { mkBL 409 [
    (.rbx, .var 208), (.rcx, .var 2), (.rsi, .var 4), (.r10, .var 207), (.r14, .var 209)] [
    ⟨0, 48, 8, .var 240⟩, ⟨0, 56, 8, .var 241⟩, ⟨0, 64, 8, .var 242⟩, ⟨0, 72, 8, .var 243⟩, ⟨0, 80, 8, .var 244⟩, ⟨0, 88, 8, .var 245⟩,
    ⟨0, 96, 8, .var 246⟩, ⟨0, 104, 8, .var 247⟩, ⟨0, 112, 8, .var 248⟩, ⟨0, 120, 8, .var 208⟩, ⟨0, 128, 8, .var 249⟩, ⟨0, 136, 8, .var 250⟩,
    ⟨0, 144, 8, .var 251⟩, ⟨0, 152, 8, .var 252⟩, ⟨0, 192, 8, .var 253⟩, ⟨0, 200, 8, .var 254⟩, ⟨0, 208, 8, .var 255⟩, ⟨0, 216, 8, .var 256⟩,
    ⟨0, 224, 8, .var 257⟩, ⟨0, 232, 8, .var 258⟩, ⟨0, 240, 8, .var 259⟩, ⟨0, 248, 8, .var 260⟩, ⟨0, 352, 8, .var 261⟩, ⟨0, 360, 8, .var 262⟩,
    ⟨0, 368, 8, .var 263⟩, ⟨0, 376, 8, .var 264⟩, ⟨0, 384, 8, .var 265⟩, ⟨0, 392, 8, .var 266⟩, ⟨0, 400, 8, .var 267⟩, ⟨0, 408, 8, .var 268⟩,
    ⟨0, 416, 8, .var 269⟩, ⟨0, 424, 8, .var 270⟩, ⟨0, 432, 8, .var 271⟩, ⟨0, 440, 8, .var 272⟩, ⟨0, 448, 8, .var 273⟩, ⟨0, 456, 8, .var 274⟩,
    ⟨0, 464, 8, .var 275⟩, ⟨0, 472, 8, .var 276⟩, ⟨0, 480, 8, .var 277⟩, ⟨0, 488, 8, .var 278⟩, ⟨0, 496, 8, .var 279⟩, ⟨0, 504, 8, .var 280⟩,
    ⟨0, 512, 8, .var 281⟩, ⟨0, 520, 8, .var 282⟩, ⟨0, 528, 8, .var 283⟩, ⟨0, 536, 8, .var 284⟩, ⟨0, 544, 8, .var 285⟩, ⟨0, 552, 8, .var 286⟩,
    ⟨0, 560, 8, .var 287⟩, ⟨0, 568, 8, .var 288⟩, ⟨0, 576, 8, .var 289⟩, ⟨0, 584, 8, .var 290⟩, ⟨0, 592, 8, .var 291⟩, ⟨0, 600, 8, .var 292⟩,
    ⟨0, 608, 8, .var 293⟩, ⟨0, 616, 8, .var 294⟩, ⟨0, 624, 8, .var 295⟩, ⟨0, 632, 8, .var 296⟩, ⟨0, 640, 8, .var 297⟩, ⟨0, 648, 8, .var 298⟩,
    ⟨0, 656, 8, .var 299⟩, ⟨0, 664, 8, .var 300⟩, ⟨0, 672, 8, .var 301⟩, ⟨0, 680, 8, .var 302⟩, ⟨0, 688, 8, .var 303⟩, ⟨0, 696, 8, .var 304⟩,
    ⟨0, 704, 8, .var 305⟩, ⟨0, 712, 8, .var 306⟩, ⟨0, 720, 8, .var 307⟩, ⟨0, 728, 8, .var 308⟩, ⟨0, 736, 8, .var 309⟩, ⟨0, 744, 8, .var 310⟩,
    ⟨0, 752, 8, .var 311⟩, ⟨0, 760, 8, .var 312⟩, ⟨0, 768, 8, .var 313⟩, ⟨0, 776, 8, .var 314⟩, ⟨0, 784, 8, .var 315⟩, ⟨0, 792, 8, .var 316⟩,
    ⟨0, 800, 8, .var 317⟩, ⟨0, 808, 8, .var 318⟩, ⟨0, 816, 8, .var 319⟩, ⟨0, 824, 8, .var 320⟩, ⟨0, 832, 8, .var 321⟩, ⟨0, 840, 8, .var 322⟩,
    ⟨0, 848, 8, .var 323⟩, ⟨0, 856, 8, .var 324⟩] with
    vregs := [
    (.mm2, [.var 220, .var 221, .var 222, .var 223]), (.mm6, [.var 224, .var 225, .var 226, .var 227]),
    (.mm7, [.var 228, .var 229, .var 230, .var 231]), (.mm8, [.var 232, .var 233, .var 234, .var 235]),
    (.mm10, [.var 236, .var 237, .var 238, .var 239])] }

def b472 : Cut2 :=
  { mkBL 472 [
    (.rbx, .var 208), (.rcx, .var 2), (.rsi, .var 4), (.r10, .var 207)] [
    ⟨0, 48, 8, .var 244⟩, ⟨0, 56, 8, .var 245⟩, ⟨0, 64, 8, .var 246⟩, ⟨0, 72, 8, .var 247⟩, ⟨0, 80, 8, .var 248⟩, ⟨0, 88, 8, .var 249⟩,
    ⟨0, 96, 8, .var 250⟩, ⟨0, 104, 8, .var 251⟩, ⟨0, 112, 8, .var 252⟩, ⟨0, 120, 8, .var 208⟩, ⟨0, 128, 8, .var 253⟩, ⟨0, 136, 8, .var 254⟩,
    ⟨0, 144, 8, .var 255⟩, ⟨0, 152, 8, .var 256⟩, ⟨0, 192, 8, .var 257⟩, ⟨0, 200, 8, .var 258⟩, ⟨0, 208, 8, .var 259⟩, ⟨0, 216, 8, .var 260⟩,
    ⟨0, 224, 8, .var 261⟩, ⟨0, 232, 8, .var 262⟩, ⟨0, 240, 8, .var 263⟩, ⟨0, 248, 8, .var 264⟩, ⟨0, 256, 8, .var 265⟩, ⟨0, 264, 8, .var 266⟩,
    ⟨0, 272, 8, .var 267⟩, ⟨0, 280, 8, .var 268⟩, ⟨0, 288, 8, .var 269⟩, ⟨0, 296, 8, .var 270⟩, ⟨0, 304, 8, .var 271⟩, ⟨0, 312, 8, .var 272⟩,
    ⟨0, 320, 8, .var 273⟩, ⟨0, 328, 8, .var 274⟩, ⟨0, 336, 8, .var 275⟩, ⟨0, 344, 8, .var 276⟩, ⟨0, 352, 8, .var 277⟩, ⟨0, 360, 8, .var 278⟩,
    ⟨0, 368, 8, .var 279⟩, ⟨0, 376, 8, .var 280⟩, ⟨0, 384, 8, .var 281⟩, ⟨0, 392, 8, .var 282⟩, ⟨0, 400, 8, .var 283⟩, ⟨0, 408, 8, .var 284⟩,
    ⟨0, 416, 8, .var 285⟩, ⟨0, 424, 8, .var 286⟩, ⟨0, 432, 8, .var 287⟩, ⟨0, 440, 8, .var 288⟩, ⟨0, 448, 8, .var 289⟩, ⟨0, 456, 8, .var 290⟩,
    ⟨0, 464, 8, .var 291⟩, ⟨0, 472, 8, .var 292⟩, ⟨0, 480, 8, .var 293⟩, ⟨0, 488, 8, .var 294⟩, ⟨0, 496, 8, .var 295⟩, ⟨0, 504, 8, .var 296⟩,
    ⟨0, 512, 8, .var 297⟩, ⟨0, 520, 8, .var 298⟩, ⟨0, 528, 8, .var 299⟩, ⟨0, 536, 8, .var 300⟩, ⟨0, 544, 8, .var 301⟩, ⟨0, 552, 8, .var 302⟩,
    ⟨0, 560, 8, .var 303⟩, ⟨0, 568, 8, .var 304⟩, ⟨0, 576, 8, .var 305⟩, ⟨0, 584, 8, .var 306⟩, ⟨0, 592, 8, .var 307⟩, ⟨0, 600, 8, .var 308⟩,
    ⟨0, 608, 8, .var 309⟩, ⟨0, 616, 8, .var 310⟩, ⟨0, 624, 8, .var 311⟩, ⟨0, 632, 8, .var 312⟩, ⟨0, 640, 8, .var 313⟩, ⟨0, 648, 8, .var 314⟩,
    ⟨0, 656, 8, .var 315⟩, ⟨0, 664, 8, .var 316⟩, ⟨0, 672, 8, .var 317⟩, ⟨0, 680, 8, .var 318⟩, ⟨0, 688, 8, .var 319⟩, ⟨0, 696, 8, .var 320⟩,
    ⟨0, 704, 8, .var 321⟩, ⟨0, 712, 8, .var 322⟩, ⟨0, 720, 8, .var 323⟩, ⟨0, 728, 8, .var 324⟩, ⟨0, 736, 8, .var 325⟩, ⟨0, 744, 8, .var 326⟩,
    ⟨0, 752, 8, .var 327⟩, ⟨0, 760, 8, .var 328⟩, ⟨0, 768, 8, .var 329⟩, ⟨0, 776, 8, .var 330⟩, ⟨0, 784, 8, .var 331⟩, ⟨0, 792, 8, .var 332⟩,
    ⟨0, 800, 8, .var 333⟩, ⟨0, 808, 8, .var 334⟩, ⟨0, 816, 8, .var 335⟩, ⟨0, 824, 8, .var 336⟩, ⟨0, 832, 8, .var 337⟩, ⟨0, 840, 8, .var 338⟩,
    ⟨0, 848, 8, .var 339⟩, ⟨0, 856, 8, .var 340⟩] with
    vregs := [
    (.mm2, [.var 220, .var 221, .var 222, .var 223]), (.mm4, [.var 224, .var 225, .var 226, .var 227]),
    (.mm6, [.var 228, .var 229, .var 230, .var 231]), (.mm7, [.var 232, .var 233, .var 234, .var 235]),
    (.mm8, [.var 236, .var 237, .var 238, .var 239]), (.mm10, [.var 240, .var 241, .var 242, .var 243])] }

/-- **A block's end**: the sums with its terms, the next block. -/
def b628 : Cut2 :=
  mkB 628 [
    (.rax, .var 220), (.rbx, .var 208), (.rcx, .var 2), (.rdx, .var 221), (.rsi, .var 4), (.rdi, .var 222), (.rbp, .var 223), (.r8, .var 224),
    (.r9, .var 225), (.r10, .var 226), (.r11, .var 227), (.r12, .var 228), (.r13, .var 229), (.r14, .var 46),
    (.r15, .bin .add .W64 (.var 208) (.lit 1))] [
    ⟨0, 48, 8, .var 230⟩, ⟨0, 80, 8, .var 231⟩]

/-- **Past the blocks.** -/
def accV : List (RegMm × List Sym) :=
  [(.mm0, [.var 196, .var 197, .var 198, .var 199]), (.mm1, [.var 200, .var 201, .var 202, .var 203]), (.mm2, [.var 204, .var 205, .var 206, .var 207])]

def c664 : Cut2 :=
  { mk 664 [] [] [(.rcx, .var 2), (.rsi, .var 4), (.rdi, .ptr 1 0), (.rax, .var 44), (.r9, .var 45), (.rdx, .var 3), (.r8, .var 8)] [] with vregs := accV }

/-- The words of a pair's elements. -/
def pairW : List (Nat × Nat × Nat) := (List.range 6).map (fun j ↦ (3, 8 * j, 100 + j)) ++ (List.range 6).map fun j ↦ (4, 8 * j, 106 + j)

/-- **A pair's start**: RSI its offset. -/
def c688' : Cut2 :=
  { mk 688 [(210, 48), (211, 48)] [(ad (.var 47) (.var 209), 3, 40), (ad (.var 48) (.var 209), 4, 40)]
      [(.rdi, .ptr 1 0), (.rax, .var 47), (.rcx, .var 48), (.rsi, .var 209), (.rdx, .var 49)] [] with
    vregs := accV ++ [(.mm3, [.var 184, .var 185, .var 186, .var 187]), (.mm4, [.var 188, .var 189, .var 190, .var 191]),
      (.mm5, [.var 192, .var 193, .var 194, .var 195])] }

def c688 : Cut2 := pairW.foldl learn c688'

/-- **All done.** -/
def c757 : Cut2 := { mk 757 [] [] [(.rdi, .ptr 1 0)] [] with vregs := accV }

def cuts : List Nat := [39, 67, 106, 145, 184, 223, 285, 346, 409, 472, 628, 664, 688, 757]

end

end ProverX64V3Clmul.Whir.AdjacentDots
