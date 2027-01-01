module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairCuts

/-!
# The position rounds of `prove_layer`: the cuts of the fold of a pair of table entries (x86-64)

The loop at 9096 writes, for two neighbouring entries of the tables, the entry `lo + c·(lo + hi)` of the next round's. Region `1` is the two entries, `2` the new one, `3` the reduction's table.

Ghosts, besides those of `PairCuts`: `55` the offset in the new table, `59` the new table's bytes, `60` its address, `70` and `71` the addresses of the regions; the element `9` is `c`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.RowsSums
open Pair (tabL kappaW keepW)

@[expose] public section

/-- The loop's head. -/
def c9096 : Cut2 :=
  { i := 9096, rs := [(17, 74480)], bounds := [].map fun o ↦ alignFactAt 0 o 16
    regs := [(.rsp, .ptr 0 16), (.rbp, .var 5), (.r13, .var 54), (.r14, .var 60), (.rax, .var 55), (.rbx, .var 59)]
    vregs := [(.mm0, [.var 127, .var 128]), (.mm1, [.var 129, .bin .xor .W64 (.var 128) (.var 127)]),
      (.mm2, [.bin .xor .W64 (.var 129) (.var 127), .bin .xor .W64 (.var 129) (.var 128)])]
    words := ⟨0, 256, 8, .var 57⟩ :: ⟨0, 1408, 8, .var 58⟩ :: ⟨0, 176, 8, .var 60⟩ :: kappaW ++ keepW }

/-- The words of the pair: region, offset, ghost. -/
def pairW : List (Nat × Nat × Nat) := (List.range 24).map fun i ↦ (1, 8 * i, 100 + i)

def alP : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 54) (.bin .mul .W64 (.var 55) (.lit 2)), 1, 0), (.bin .add .W64 (.var 60) (.var 55), 2, 0), (.label tabL, 3, 0)]

/-- The head again, with the regions, no word of them. -/
def c9096' : Cut2 := { c9096 with rs := [(17, 74480), (70, 192), (71, 96), (18, 16)], ro := [1, 3], aliases := alP, bounds := alignFact 3 16 :: c9096.bounds }

/-- The words of the regions. -/
def objW : List Write := [⟨3, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨3, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩] ++ pairW.map fun w ↦ ⟨w.1, w.2.1, 8, .var w.2.2⟩

/-- The head with the entries' words. -/
def c9096L : Cut2 := pairW.foldl ProverAsm.Commit.X64.RunLayers.learn c9096'

/-- The reduction's table. -/
def tabW : List Write := [⟨3, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨3, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩]

def c9096P : Cut2 := { c9096L with words := tabW ++ c9096L.words }

/-- A cut inside. -/
def mkP (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  { c9096' with i, regs := (.rsp, .ptr 0 16) :: (.rbp, .var 5) :: (.r13, .var 54) :: (.r14, .var 60) :: (.rax, .var 55) :: regs, words := words ++ (objW ++ c9096.words) }

def c9108 : Cut2 :=
  { mkP 9108 [
    (.rbx, .var 59), (.rdx, .var 102)] [
] with
    vregs := [
    (.mm0, [.var 127, .var 128]), (.mm1, [.var 129, .bin .xor .W64 (.var 128) (.var 127)]),
    (.mm2, [.bin .xor .W64 (.var 129) (.var 127), .bin .xor .W64 (.var 129) (.var 128)]), (.mm3, [.var 200, .var 201]), (.mm4, [.var 100, .var 202]),
    (.mm5, [.var 203, .var 204]), (.mm6, [.var 205, .var 206]), (.mm7, [.var 207, .var 208])] }

def nm9108 : List (Nat × List Nat) := [
    (200, [72]), (201, [73]), (204, [72, 73]), (205, [74]), (207, [72, 74]), (208, [73, 74])]

def gs9108 : List Nat := [200, 201, 204, 205, 207, 208]

def c9122 : Cut2 :=
  { mkP 9122 [
    (.rbx, .var 59), (.rdx, .var 102)] [
] with
    vregs := [
    (.mm0, [.var 127, .var 128]), (.mm1, [.var 129, .bin .xor .W64 (.var 128) (.var 127)]),
    (.mm2, [.bin .xor .W64 (.var 129) (.var 127), .bin .xor .W64 (.var 129) (.var 128)]), (.mm3, [.var 200, .var 201]), (.mm4, [.var 100, .var 202]),
    (.mm5, [.var 203, .var 204]), (.mm7, [.var 205, .var 206])] }

def nm9122 : List (Nat × List Nat) := [
]

def gs9122 : List Nat := [200, 201, 203, 204, 205, 206]

def c9155 : Cut2 :=
  { mkP 9155 [
    (.rbx, .var 59), (.rdx, .var 102), (.rsi, .var 108), (.r8, .var 200), (.r10, .var 201), (.r15, .var 202)] [
    ⟨0, 48, 8, .var 105⟩, ⟨0, 80, 8, .var 218⟩] with
    vregs := [
    (.mm0, [.var 127, .var 128]), (.mm1, [.var 129, .bin .xor .W64 (.var 128) (.var 127)]),
    (.mm2, [.bin .xor .W64 (.var 129) (.var 127), .bin .xor .W64 (.var 129) (.var 128)]), (.mm3, [.var 203, .var 204]), (.mm4, [.var 205, .var 206]),
    (.mm5, [.var 207, .var 208]), (.mm6, [.var 106, .var 209]), (.mm7, [.var 210, .var 211]), (.mm8, [.var 212, .var 213]),
    (.mm9, [.var 214, .var 215]), (.mm10, [.var 216, .var 217]), (.mm14, [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1])] }

def nm9155 : List (Nat × List Nat) := [
    (202, [77]), (205, [78]), (206, [79]), (208, [78, 79]), (212, [77]), (213, [77]), (214, [80]), (216, [78, 80]), (217, [79, 80])]

def gs9155 : List Nat := [200, 201, 202, 204, 205, 206, 208, 210, 212, 213, 214, 216, 217, 218]

def c9169 : Cut2 :=
  { mkP 9169 [
    (.rbx, .var 59), (.rdx, .var 102), (.rsi, .var 108), (.r8, .var 200), (.r10, .var 201), (.r15, .var 202)] [
    ⟨0, 48, 8, .var 105⟩, ⟨0, 80, 8, .var 216⟩] with
    vregs := [
    (.mm0, [.var 127, .var 128]), (.mm1, [.var 129, .bin .xor .W64 (.var 128) (.var 127)]),
    (.mm2, [.bin .xor .W64 (.var 129) (.var 127), .bin .xor .W64 (.var 129) (.var 128)]), (.mm3, [.var 203, .var 204]), (.mm4, [.var 205, .var 206]),
    (.mm5, [.var 207, .var 208]), (.mm6, [.var 106, .var 209]), (.mm7, [.var 210, .var 211]), (.mm8, [.var 212, .var 213]),
    (.mm10, [.var 214, .var 215]), (.mm14, [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1])] }

def nm9169 : List (Nat × List Nat) := [
]

def gs9169 : List Nat := [200, 201, 202, 204, 205, 206, 207, 208, 210, 212, 213, 214, 215, 216]

def c9195 : Cut2 :=
  { mkP 9195 [
    (.rbx, .var 123), (.rcx, .var 59), (.rdx, .var 102), (.rsi, .var 108), (.rdi, .var 111), (.r8, .var 200), (.r9, .var 201), (.r10, .var 202),
    (.r11, .var 203), (.r12, .var 204)] [
    ⟨0, 48, 8, .var 105⟩, ⟨0, 80, 8, .var 220⟩, ⟨2, 0, 8, .var 221⟩] with
    vregs := [
    (.mm0, [.var 127, .var 128]), (.mm1, [.var 129, .bin .xor .W64 (.var 128) (.var 127)]),
    (.mm2, [.bin .xor .W64 (.var 129) (.var 127), .bin .xor .W64 (.var 129) (.var 128)]), (.mm3, [.var 205, .var 206]), (.mm4, [.var 207, .var 208]),
    (.mm5, [.var 107, .var 209]), (.mm6, [.var 106, .var 210]), (.mm7, [.var 103, .var 104]), (.mm8, [.var 211, .var 212]),
    (.mm9, [.var 101, .var 213]), (.mm10, [.var 214, .var 215]), (.mm11, [.var 216, .var 217]), (.mm12, [.var 218, .var 219])] }

def nm9195 : List (Nat × List Nat) := [
    (211, [75, 77]), (212, [76, 77]), (214, [75]), (215, [76]), (217, [75, 76])]

def gs9195 : List Nat := [200, 201, 202, 203, 204, 206, 207, 208, 211, 212, 214, 215, 217, 218, 220, 221]

def c9219 : Cut2 :=
  { mkP 9219 [
    (.rbx, .var 200), (.rcx, .var 59), (.rsi, .var 108), (.rdi, .var 111), (.r8, .var 201), (.r9, .var 202), (.r11, .var 203), (.r12, .var 204),
    (.r15, .var 205)] [
    ⟨0, 48, 8, .var 105⟩, ⟨2, 0, 8, .var 222⟩] with
    vregs := [
    (.mm0, [.var 127, .var 128]), (.mm1, [.var 129, .bin .xor .W64 (.var 128) (.var 127)]),
    (.mm2, [.bin .xor .W64 (.var 129) (.var 127), .bin .xor .W64 (.var 129) (.var 128)]), (.mm3, [.var 206, .var 207]), (.mm4, [.var 208, .var 209]),
    (.mm5, [.var 107, .var 210]), (.mm6, [.var 211, .var 212]), (.mm7, [.var 103, .var 104]), (.mm8, [.var 213, .var 214]),
    (.mm9, [.var 101, .var 215]), (.mm10, [.var 216, .var 217]), (.mm11, [.var 218, .var 219]), (.mm14, [.var 220, .var 221])] }

def nm9219 : List (Nat × List Nat) := [
    (200, [83]), (216, [83]), (217, [83])]

def gs9219 : List Nat := [200, 201, 202, 203, 204, 205, 207, 209, 211, 212, 213, 214, 216, 217, 218, 219, 220, 222]

def c9243 : Cut2 :=
  { mkP 9243 [
    (.rbx, .var 59), (.rcx, .var 59), (.rsi, .var 108), (.rdi, .var 111), (.r9, .var 200), (.r11, .var 201), (.r12, .var 202)] [
    ⟨0, 48, 8, .var 105⟩, ⟨2, 0, 8, .var 216⟩, ⟨2, 8, 8, .var 217⟩, ⟨2, 16, 8, .var 218⟩, ⟨2, 24, 8, .var 219⟩, ⟨2, 32, 8, .var 220⟩,
    ⟨2, 48, 8, .var 221⟩] with
    vregs := [
    (.mm0, [.var 127, .var 128]), (.mm1, [.var 129, .bin .xor .W64 (.var 128) (.var 127)]),
    (.mm2, [.bin .xor .W64 (.var 129) (.var 127), .bin .xor .W64 (.var 129) (.var 128)]), (.mm3, [.var 109, .var 110]), (.mm4, [.var 203, .var 204]),
    (.mm5, [.var 107, .var 205]), (.mm6, [.var 206, .var 207]), (.mm7, [.var 208, .var 209]), (.mm8, [.var 210, .var 211]),
    (.mm9, [.var 212, .var 213]), (.mm10, [.var 214, .var 215]), (.mm15, [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1])] }

def nm9243 : List (Nat × List Nat) := [
    (208, [81]), (209, [82]), (211, [81, 82]), (214, [81, 83]), (215, [82, 83])]

def gs9243 : List Nat := [200, 201, 202, 204, 206, 207, 208, 209, 211, 212, 214, 215, 216, 217, 218, 219, 220, 221]

def c9263 : Cut2 :=
  { mkP 9263 [
    (.rbx, .var 59), (.rcx, .var 59), (.rdx, .var 200), (.rdi, .var 111), (.r9, .var 201)] [
    ⟨0, 48, 8, .var 105⟩, ⟨2, 0, 8, .var 213⟩, ⟨2, 8, 8, .var 214⟩, ⟨2, 16, 8, .var 215⟩, ⟨2, 24, 8, .var 216⟩, ⟨2, 32, 8, .var 217⟩,
    ⟨2, 48, 8, .var 218⟩] with
    vregs := [
    (.mm0, [.var 127, .var 128]), (.mm1, [.var 129, .bin .xor .W64 (.var 128) (.var 127)]),
    (.mm2, [.bin .xor .W64 (.var 129) (.var 127), .bin .xor .W64 (.var 129) (.var 128)]), (.mm3, [.var 109, .var 110]), (.mm4, [.var 202, .var 203]),
    (.mm5, [.var 107, .var 204]), (.mm6, [.var 205, .var 206]), (.mm7, [.var 207, .var 208]), (.mm8, [.var 209, .var 210]),
    (.mm10, [.var 211, .var 212]), (.mm15, [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1])] }

def nm9263 : List (Nat × List Nat) := [
]

def gs9263 : List Nat := [200, 201, 203, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218]

def c9299 : Cut2 :=
  { mkP 9299 [
    (.rbx, .var 59), (.rcx, .var 59)] [
    ⟨2, 0, 8, .var 200⟩, ⟨2, 8, 8, .var 201⟩, ⟨2, 16, 8, .var 202⟩, ⟨2, 24, 8, .var 203⟩, ⟨2, 32, 8, .var 204⟩, ⟨2, 40, 8, .var 205⟩,
    ⟨2, 48, 8, .var 206⟩, ⟨2, 56, 8, .var 207⟩, ⟨2, 64, 8, .var 208⟩, ⟨2, 72, 8, .var 209⟩, ⟨2, 80, 8, .var 210⟩, ⟨2, 88, 8, .var 211⟩] with
    vregs := [
    (.mm0, [.var 127, .var 128]), (.mm1, [.var 129, .bin .xor .W64 (.var 128) (.var 127)]),
    (.mm2, [.bin .xor .W64 (.var 129) (.var 127), .bin .xor .W64 (.var 129) (.var 128)])] }

def nm9299 : List (Nat × List Nat) := [
]

def gs9299 : List Nat := [200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211]

/-- After the loop. -/
def c9302 : Cut2 := { c9096 with i := 9302, regs := [(.rsp, .ptr 0 16), (.rbp, .var 5), (.r13, .var 54)], vregs := [] }

def cuts : List Nat := [9096, 9108, 9122, 9155, 9169, 9195, 9219, 9243, 9263, 9299, 9302]

/-- The writes of the loop. -/
def limF : List (Nat × Nat × Nat) := [(0, 48, 1504), (2, 0, 96)]

/-- The ghosts of the new entry's words at the code's end. -/
def gr (i : Nat) : Nat := [200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211].getD i 0

/-- A named limb's terms: the elements `24` to `27` are the sums of the entries' elements. -/
def D (i : Nat) : List Term := if 72 ≤ i ∧ i < 84 then [(0, .v (i - 72)), (0, .v (i - 60))] else [(0, .v i)]

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Fold
