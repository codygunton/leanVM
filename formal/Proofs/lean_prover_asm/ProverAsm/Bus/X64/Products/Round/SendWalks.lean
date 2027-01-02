module

public import ProverAsm.Bus.X64.Products.Kit.Walk
public import ProverAsm.Bus.X64.Products.FoldWord
public import ProverAsm.Contract.Bus.Callees
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public meta import ProverAsm.Bus.X64.Products.Kit.Walk
public meta import ProverAsm.Bus.X64.Products.FoldWord
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# The round's message is sent: the walks

From the head of the round (5159) the code puts the three trees' messages together at 672, batches them at the combiner, one coefficient a turn (5277 to 5369, cut in the middle at 5323), sends the four coefficients (5390 to
5399) with the sum of all in the place of the first, draws the challenge (5413) and appends it to the challenges (5414 to 5432). It goes on to 5433, or after the last round to 5485.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverAsm.Field.Lanes (tabV)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)

set_option Elab.async false

namespace Send

@[expose] public section

/-- **A cut of this stretch** at directive `i`, with the registers `rs` and the words `ws`. RBP is ghost 18, R13 ghost 19 and RBX ghost 20. -/
def cut (i ret : Nat) (rs : List (Reg64 × Sym)) (ws : List Write) (vs : List (RegMm × List Sym) := []) : Cut2 where
  i := i
  rs := [(17, 3080)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 19), (.rbx, .var 20)] ++ rs
  words := ws
  vregs := vs
  ret := ret

/-- The words of the next messages in the frame, in the order of the trees, coefficients and limbs (`messageOff`). -/
def offs : List Nat :=
  [1152, 1120, 2208, 328, 2464, 2496, 216, 288, 424, 376, 2528, 448,
   528, 536, 544, 368, 552, 560, 568, 408, 416, 432, 272, 440,
   1088, 456, 280, 296, 608, 32, 576, 80, 352, 512, 304, 384]

/-- **The round's start**: the combiner's limbs are ghosts 21 to 23, the messages' words ghosts 30 to 65. Region 1 is the constant `.LCPI384_6`. -/
def start : Cut2 where
  i := 5159
  rs := [(17, 3080), (24, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 19), (.rbx, .var 20)]
  words := [fw 2816 (.var 21), fw 2824 (.var 22), fw 2832 (.var 23), ⟨1, 0, 8, tabV.getD 0 (.lit 0)⟩, ⟨1, 8, 8, tabV.getD 1 (.lit 0)⟩] ++ offs.mapIdx fun i o ↦ fw o (.var (30 + i))
  labels := [(".LCPI384_6", 1)]
  bounds := [alignFact 1 16, alignFactAt 0 (2816 + 8) 16]
  ro := [1]

/-- The combiner's limbs and their sums, as the code keeps them in XMM0 to XMM2 for the products, and the table of the reduction in XMM11. -/
def lamV : List (RegMm × List Sym) :=
  [(.mm0, [.var 21, .var 22]), (.mm1, [.bin .xor .W64 (.var 23) (.var 21), .bin .xor .W64 (.var 23) (.var 22)]), (.mm2, [.var 23, .bin .xor .W64 (.var 21) (.var 22)]), (.mm11, tabV)]

/-- **The head of the turn `j`** of the loop that batches the messages (5277): XMM3 and RAX are ghosts 24 to 26, which are zero. The coefficient `j` of the third tree is ghosts 30 to 32 and that of the second ghosts 33 to
35. -/
def turn (j : Nat) : Cut2 :=
  cut 5277 0 [(.rcx, .lit (24 * j)), (.rax, .var 26)]
    [fw (864 + 24 * j) (.var 30), fw (872 + 24 * j) (.var 31), fw (880 + 24 * j) (.var 32), fw (768 + 24 * j) (.var 33), fw (776 + 24 * j) (.var 34), fw (784 + 24 * j) (.var 35)] ((.mm3, [.var 24, .var 25]) :: lamV)

/-- **The middle of the turn `j`** (5323): the second tree's coefficient with the combiner times the third's is in XMM4 and RDI, ghosts 30 to 32; that of the first tree is ghosts 33 to 35. -/
def half (j : Nat) : Cut2 :=
  cut 5323 0 [(.rcx, .lit (24 * j)), (.rax, .var 26), (.rdi, .var 32)] [fw (672 + 24 * j) (.var 33), fw (680 + 24 * j) (.var 34), fw (688 + 24 * j) (.var 35)]
    ((.mm4, [.var 30, .var 31]) :: (.mm3, [.var 24, .var 25]) :: lamV)

/-- **The batched coefficients are at 1472 (5370)**, ghosts 30 to 41; the `ProverState` is ghost 21. -/
def batched : Cut2 :=
  { cut 5370 5391 [] (fw 64 (.var 21) :: (List.range 12).map fun i ↦ fw (1472 + 8 * i) (.var (30 + i))) with
    bounds := [alignFactAt 0 (2336 + 8) 32, alignFactAt 0 (2368 + 8) 32, alignFactAt 0 (2400 + 8) 32, alignFactAt 0 (2336 + 8) 16] }

/-- Between two calls of `add_scalar`: R14 is the `ProverState`. -/
def next (i ret : Nat) : Cut2 := cut i ret [(.r14, .var 21)] []

/-- After the last `add_scalar` (5400): region 1 is the first word of the `ProverState`, which is zero. -/
def drawn : Cut2 where
  i := 5400
  rs := [(17, 3080), (21, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 19), (.rbx, .var 20), (.r14, .ptr 1 0)]
  words := [⟨1, 0, 8, .lit 0⟩]
  ret := 5414

/-- **The challenge is at 2256 (5414)**, ghosts 21 to 23. The number of the challenges is ghost 24, their capacity ghost 25, their address ghost 26; region 1 is the place for the new one, and the number of the rounds is
ghost 28. -/
def store : Cut2 where
  i := 5414
  rs := [(17, 3080), (27, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 19), (.rbx, .var 20)]
  words := [fw 2256 (.var 21), fw 2264 (.var 22), fw 2272 (.var 23), fw 2200 (.var 24), fw 2184 (.var 25), fw 2192 (.var 26), fw 2288 (.var 28)]
  aliases := [(.bin .add .W64 (.var 26) (.bin .mul .W64 (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 24) (.lit 2))) (.lit 8)), 1, 0)]
  bounds := [alignFactAt 0 (2256 + 8) 16]
  ret := 5420

def jt : List (Nat × Nat) := [(5369, 5277), (5403, 5410), (5409, 5414), (5417, 5420), (5432, 5472), (5474, 5485)]

def cuts : List Nat := [5277, 5323, 5370, 5414, 5433, 5485]

sym_walk wStart := run code jt cuts start.i start.S
sym_walk wTurn0 := run code jt cuts (turn 0).i (turn 0).S
sym_walk wTurn1 := run code jt cuts (turn 1).i (turn 1).S
sym_walk wTurn2 := run code jt cuts (turn 2).i (turn 2).S
sym_walk wTurn3 := run code jt cuts (turn 3).i (turn 3).S
sym_walk wHalf0 := run code jt cuts (half 0).i (half 0).S
sym_walk wHalf1 := run code jt cuts (half 1).i (half 1).S
sym_walk wHalf2 := run code jt cuts (half 2).i (half 2).S
sym_walk wHalf3 := run code jt cuts (half 3).i (half 3).S
sym_walk wBatched := run code jt cuts batched.i batched.S
sym_walk wNext1 := run code jt cuts (next 5391 5394).i (next 5391 5394).S
sym_walk wNext2 := run code jt cuts (next 5394 5397).i (next 5394 5397).S
sym_walk wNext3 := run code jt cuts (next 5397 5400).i (next 5397 5400).S
sym_walk wDrawn := run code jt cuts drawn.i drawn.S
sym_walk wStore := run code jt cuts store.i store.S

end

end Send

end ProverAsm.Bus.X64.Products.Round
