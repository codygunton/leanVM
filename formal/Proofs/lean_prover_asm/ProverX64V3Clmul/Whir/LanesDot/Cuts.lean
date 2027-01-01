module

public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.RunLayers.Learn

/-!
# `whir_lanes::dot`: its cuts (x86-64)

The frame has `104` bytes below the return address: two pushed registers and the `88` bytes below RSP that the code uses. The regions: `0` the frame, `1` the
output; in the blocks' code `2` and `3` the eight elements of `a` and of `p`, in the code of a single element its two.

The cuts: `entry`; `c23` a block's start; `m50` to `m122` its code; `c151` its end; `c167` the elements past the blocks; `tc q` element `q` of these; `c404` all done.

Ghosts: `2`, `4` the addresses of `p` and `a`, `3`, `8` their lengths; `44`, `45` the numbers of elements past the blocks, `46` the blocks' bytes, `47`, `48` the
addresses in the blocks' loop, `49` to `51` those of the elements past the blocks and their number; `60` a block's offset, `61`, `62` the bases of `2` and `3`. The names
of the terms are the ghosts from `100` on: the elements' words, then `148` to `153` the sum. The ghosts from `160` on are a cut's own.
-/

namespace ProverX64V3Clmul.Whir.LanesDot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Commit.X64.RunLayers

@[expose] public section

/-- The frame below the return address. -/
abbrev fsz : Nat := 104

def savedW : List Write := [⟨0, 104, 8, .var 16⟩, ⟨0, 96, 8, .var 14⟩, ⟨0, 88, 8, .var 1⟩]

/-- The frame's vector that the code stores by an aligned move. -/
def bd : List (Sym × Nat) := [alignFactAt 0 0 16]

def dirtyF : List (Nat × Nat × Nat) := [(0, 0, 104)]
def dirtyO : List (Nat × Nat × Nat) := [(0, 0, 104), (1, 0, 48)]

/-- **The entry**. -/
def entry : Cut2 := { Cut2.entry fsz [(5, 48)] [] [] 0 [] bd with born := [1] }

/-- A cut with the elements' regions `more`. -/
def mk (i : Nat) (more : List (Nat × Nat)) (al : List (Sym × Nat × Int)) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) (words : List Write) : Cut2 :=
  { i, rs := [(17, 112), (5, 48)] ++ more, ro := [2, 3], labels := [], dirty := dirtyF, bounds := bd, born := [1], aliases := al
    regs := (.rsp, .ptr 0 88) :: (.rdi, .ptr 1 0) :: (([.rbp, .r12, .r13, .r15] : List Reg64).map fun r ↦ (r, .var r.idx)) ++ regs, vregs, words := words ++ savedW }

def ad (a b : Sym) : Sym := .bin .add .W64 a b

def lit0 : Sym := .lit 0

/-- The sum's words from the ghost `b` on. -/
def accV (b : Nat) : List (RegMm × List Sym) :=
  [(.mm9, [.var b, .var (b + 1), .var (b + 2), .var (b + 3)]), (.mm8, [.var (b + 4), .var (b + 5), lit0, lit0])]

/-- Four ghosts from `b` on in the register `r`. -/
def v4 (r : RegMm) (b : Nat) : RegMm × List Sym := (r, [.var b, .var (b + 1), .var (b + 2), .var (b + 3)])

/-- The registers that the blocks' loop keeps. -/
def loopR : List (Reg64 × Sym) :=
  [(.rcx, .var 2), (.rsi, .var 4), (.rdx, .var 3), (.r8, .var 8), (.rax, .var 44), (.r9, .var 45), (.rbx, .var 46), (.r10, .var 47), (.r11, .var 48), (.r14, .var 60)]

/-- The words of `n` elements of `a` and of `p`, by region, offset and ghost. -/
def eltW (n : Nat) : List (Nat × Nat × Nat) := (List.range (3 * n)).map (fun j ↦ (2, 8 * j, 100 + j)) ++ (List.range (3 * n)).map fun j ↦ (3, 8 * j, 100 + 3 * n + j)

def wOf (ws : List (Nat × Nat × Nat)) : List Write := ws.map fun w ↦ ⟨w.1, w.2.1, 8, .var w.2.2⟩

def mkB (i : Nat) (vregs : List (RegMm × List Sym)) (words : List Write) : Cut2 :=
  mk i [(61, 192), (62, 192)] [(ad (.var 48) (.var 60), 2, 160), (ad (.var 47) (.var 60), 3, 160)] loopR vregs words

/-- **A block's start**: R14 its offset. -/
def c23' : Cut2 := mkB 23 (accV 148) []
def c23 : Cut2 := (eltW 8).foldl learn c23'

/-- The spilled sum, and the spilled product of the first elements. -/
def spill : List Write :=
  (List.range 4).map (fun i ↦ ⟨0, 16 + 8 * i, 8, .var (148 + i)⟩) ++ [⟨0, 0, 8, .var 152⟩, ⟨0, 8, 8, .var 153⟩] ++ (List.range 4).map fun i ↦ ⟨0, 48 + 8 * i, 8, .var (160 + i)⟩

def mkM (i : Nat) (vregs : List (RegMm × List Sym)) : Cut2 := mkB i vregs (spill ++ wOf (eltW 8))

def vA : List (RegMm × List Sym) := [v4 .mm3 164, v4 .mm4 168]
def vB : List (RegMm × List Sym) := vA ++ [v4 .mm5 172, v4 .mm6 176, v4 .mm7 180]
def vC : List (RegMm × List Sym) := vB ++ [v4 .mm8 184, v4 .mm9 188, v4 .mm10 192]
def vD : List (RegMm × List Sym) := vC ++ [v4 .mm1 196, v4 .mm11 200, v4 .mm12 204]

def m50 : Cut2 := mkM 50 vA
def m74 : Cut2 := mkM 74 vB
def m98 : Cut2 := mkM 98 vC
def m122 : Cut2 := mkM 122 vD

/-- **A block's end**: the sum with its products. -/
def c151 : Cut2 := mkB 151 (accV 212) []

/-- **Elements past the blocks**: RAX their number. -/
def c167 : Cut2 := mk 167 [] [] [(.rcx, .var 2), (.rsi, .var 4), (.rdx, .var 3), (.r8, .var 8), (.rax, .var 51)] (accV 148) []

/-- Where element `q` past the blocks starts. -/
def ti : Nat → Nat
  | 0 => 174
  | q + 1 => 207 + 33 * q

/-- **Element `q` past the blocks.** -/
def tc' (q : Nat) : Cut2 :=
  mk (ti q) [(61, 24), (62, 24)] [(.var 49, 2, -(24 * q : Nat)), (.var 50, 3, -(24 * q : Nat))] [(.rdx, .var 49), (.rcx, .var 50), (.rax, .var 51)] (accV 148) []

def tc (q : Nat) : Cut2 := (eltW 1).foldl learn (tc' q)

/-- **All done.** -/
def c404 : Cut2 := mk 404 [] [] [] (accV 148) []

def cuts : List Nat := [23, 50, 74, 98, 122, 151, 167, 174, 207, 240, 273, 306, 339, 372, 404]

end

end ProverX64V3Clmul.Whir.LanesDot
