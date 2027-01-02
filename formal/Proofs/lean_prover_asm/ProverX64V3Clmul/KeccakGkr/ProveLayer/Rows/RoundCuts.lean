module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.FoldCuts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairCuts

/-!
# The position rounds of `prove_layer`: the cuts of a round outside its two loops (x86-64)

Directive 8373 is a round's head. The round pads the tables to an even length (8380), adds up the coefficients (`PairCuts`), sends three of them (9020, 9034, 9037), draws the challenge (9040), keeps it (9059),
folds the tables into a new block (9082, `FoldCuts`) and frees the old one (9302, 9316).

Ghosts, besides those of `PairCuts`: `19` a GOT slot; `54` the tables and `61` their length, `39` their capacity; `41`, `42` the challenges' buffer and their number; `57` the pairs, `58` the round, `59`, `60` the new
block's size and address; `71`, `72` the addresses of a new entry and of a new challenge; `127` to `129` the challenge.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64.RunLayers (learn)
open Pair (keepW kappaW c8408 c9020)
open Fold (c9096 c9302)

@[expose] public section

/-- A cut of a round: the frame, the kept words and `κ`. -/
def mkR (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 :=
  { i, rs := [(17, 74480)], regs := (.rsp, .ptr 0 16) :: (.rbp, .var 7) :: regs, words := ws ++ (kappaW ++ keepW) }

/-- Without the word of the tables' capacity. -/
def noCap (c : Cut2) : Cut2 := { c with words := c.words.filter fun w ↦ w.off != 1264 }

/-- Without the word of the challenges' number. -/
def rW : Write := ⟨0, 1408, 8, .var 58⟩

def hW : Write := ⟨0, 256, 8, .var 57⟩

/-- **A round's head.** -/
def c8373 : Cut2 :=
  { mkR 8373 [(.rbx, .var 58), (.r12, .var 61), (.r13, .var 54)] [⟨0, 1272, 8, .var 54⟩] with ret := 8380 }

/-- The tables' buffer has grown. -/
def c8380 : Cut2 := noCap (mkR 8380 [(.r12, .var 61)] [rW])

def c8380L : Cut2 := [(0, 1264, 39), (0, 1272, 54)].foldl learn c8380

/-- With the place of the new entry. -/
def c8380W : Cut2 :=
  { c8380L with
    rs := [(17, 74480), (71, 96)]
    aliases := [(.bin .add .W64 (.var 54) (.bin .shl .W64 (.bin .add .W64 (.var 61) (.bin .mul .W64 (.var 61) (.lit 2))) (.lit 5)), 1, 0)] }

/-- The tables have an even number of entries. -/
def c8389 : Cut2 := mkR 8389 [(.r12, .var 61), (.r13, .var 54)] [rW]

def sumW (j : Nat) : List Write := [⟨0, 11472 + 24 * j, 8, .var (160 + 3 * j)⟩, ⟨0, 11480 + 24 * j, 8, .var (161 + 3 * j)⟩, ⟨0, 11488 + 24 * j, 8, .var (162 + 3 * j)⟩]

/-- The first, the second, the third coefficient is sent. -/
def c9034 : Cut2 :=
  { mkR 9034 [(.r13, .var 54), (.r15, .var 24)] (sumW 2 ++ sumW 3 ++ [hW, rW]) with ret := 9037 }
def c9037 : Cut2 :=
  { mkR 9037 [(.r13, .var 54), (.r15, .var 24)] (sumW 3 ++ [hW, rW]) with ret := 9040 }
def c9040 : Cut2 :=
  { mkR 9040 [(.r13, .var 54), (.r15, .var 24)] [hW, rW] with ret := 9059 }

/-- With the transcript's first word and `free`'s GOT slot. -/
def c9040R : Cut2 := { c9040 with rs := [(17, 74480), (24, 8), (19, 8)], ro := [2], aliases := [(.var 24, 1, 0), (.label "free@GOTPCREL", 2, 0)] }

def c9040W : Cut2 := { c9040R with words := [⟨1, 0, 8, .lit 0⟩, ⟨2, 0, 8, .label "free"⟩] ++ c9040R.words }

/-- The challenge is drawn. -/
def c9059 : Cut2 :=
  { mkR 9059 [(.r13, .var 54), (.r14, .label "free"), (.r15, .var 24)] [hW, rW] with ret := 9082 }

def chalW : List (Nat × Nat × Nat) := [(0, 1776, 127), (0, 1784, 128), (0, 1792, 129)]

def c9059L : Cut2 := chalW.foldl learn c9059

/-- With the place of the challenge and `malloc`'s GOT slot. -/
def c9059R : Cut2 :=
  { c9059L with
    rs := [(17, 74480), (72, 24), (19, 8)], ro := [2], bounds := [alignFactAt 0 1776 16]
    aliases := [(.bin .add .W64 (.var 41) (.bin .mul .W64 (.bin .add .W64 (.var 42) (.bin .mul .W64 (.var 42) (.lit 2))) (.lit 8)), 1, 0), (.label "malloc@GOTPCREL", 2, 0)] }

def c9059W : Cut2 := { c9059R with words := [⟨2, 0, 8, .label "malloc"⟩] ++ c9059R.words }

/-- The new block is asked for. -/
def c9082 : Cut2 :=
  { mkR 9082 [(.rax, .var 60), (.rbx, .var 59), (.r13, .var 54)] ([⟨0, 1776, 8, .var 127⟩, ⟨0, 1784, 8, .var 128⟩, ⟨0, 1792, 8, .var 129⟩] ++ [hW, rW]) with ret := 10697, bounds := [alignFactAt 0 1776 16] }

/-- The tables are folded; with `free`'s GOT slot. -/
def c9302R : Cut2 := { c9302 with ret := 9316, rs := [(17, 74480), (19, 8)], ro := [1], bounds := [], aliases := [(.label "free@GOTPCREL", 1, 0)] }

def c9302W : Cut2 := { c9302R with words := [⟨1, 0, 8, .label "free"⟩] ++ c9302R.words }

/-- The old block is free. -/
def c9316 : Cut2 := noCap (mkR 9316 [(.rbx, .var 58), (.r12, .var 57), (.r15, .var 24)] [⟨0, 176, 8, .var 60⟩])

/-- After the last round. -/
def c9317 : Cut2 := mkR 9317 [(.r12, .var 61), (.r13, .var 54), (.r15, .var 24)] [⟨0, 1272, 8, .var 54⟩]

def cuts : List Nat := [8373, 8389, 8408, 9012, 9020, 9063, 9096, 9302, 9306, 9317]

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round
