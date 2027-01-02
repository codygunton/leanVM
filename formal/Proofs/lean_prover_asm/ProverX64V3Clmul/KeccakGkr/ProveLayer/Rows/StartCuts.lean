module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairCuts

/-!
# The position tables of `prove_layer`: the cuts up to the first round (x86-64)

From directive 8263: a block for the tables is asked for (8266), the 1600 entries are written (8277 is the loop's head, 8317 is past the bounds checks), the challenges' buffer is asked for (8355), and the first
round begins (8373).

Ghosts, besides the kept words' (`PairCuts`): `19` a GOT slot; `53` the claim's weights; `55` the entry's number, `56` its offset in a row; `57`, `58` the numbers of the other two scalars; `60` the tables;
`70` to `74` the addresses of the entry's scalars and of the entry.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64.RunLayers (learn)
open Pair (keepW kappaW)

@[expose] public section

/-- A cut up to the first round. -/
def mkS (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 :=
  { i, rs := [(17, 74480)], regs := (.rsp, .ptr 0 16) :: (.rbp, .var 7) :: regs, words := ws ++ (⟨0, 336, 8, .lit 1600⟩ :: ⟨0, 1088, 8, .var 53⟩ :: (kappaW ++ keepW)) }

def c8263 : Cut2 := { mkS 8263 [(.r12, .lit 1600)] [] with ret := 8266 }

def c8266 : Cut2 := { mkS 8266 [(.r12, .lit 1600), (.rax, .var 60)] [] with ret := 10720 }

/-- The loop's head. -/
def c8277 : Cut2 :=
  { mkS 8277 [(.r12, .lit 1600), (.r8, .ptr 0 11544), (.rcx, .var 55), (.r14, .var 56), (.r11, .lit 288230376151711741)] [⟨0, 176, 8, .var 60⟩] with ret := 10642 }

/-- The indices are in bounds. -/
def c8317 : Cut2 :=
  { mkS 8317 [(.r8, .ptr 0 11544), (.rcx, .var 55), (.r14, .var 56), (.rdx, .var 57), (.rbx, .var 58), (.r13, .var 60), (.r11, .lit 288230376151711741)] [⟨0, 176, 8, .var 60⟩] with bounds := [alignFactAt 0 11472 16] }

/-- The places of the entry's scalars, and of the entry. -/
def alS : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 53) (.var 56), 1, 0), (.bin .add .W64 (.var 23) (.var 56), 2, 0),
    (.bin .add .W64 (.var 23) (.bin .mul .W64 (.bin .add .W64 (.var 57) (.bin .mul .W64 (.var 57) (.lit 2))) (.lit 8)), 3, 0),
    (.bin .add .W64 (.var 23) (.bin .mul .W64 (.bin .add .W64 (.var 58) (.bin .mul .W64 (.var 58) (.lit 2))) (.lit 8)), 4, 0),
    (.bin .add .W64 (.var 60) (.bin .mul .W64 (.var 56) (.lit 4)), 5, 0)]

def c8317R : Cut2 := { c8317 with rs := [(17, 74480), (70, 24), (71, 24), (72, 24), (73, 24), (74, 96)], ro := [1, 2, 3, 4], aliases := alS }

/-- The words of the scalars: region, offset, ghost. -/
def entW : List (Nat × Nat × Nat) := (List.range 12).map fun i ↦ (1 + i / 3, 8 * (i % 3), 100 + i)

def c8317W : Cut2 := entW.foldl learn c8317R

/-- All entries are written. -/
def c8349 : Cut2 := mkS 8349 [(.r13, .var 60), (.rbx, .var 24)] [⟨0, 176, 8, .var 60⟩]

/-- The tables' `Vec` is in the frame. -/
def c8352 : Cut2 := { mkS 8352 [(.r13, .var 60), (.rbx, .var 24)] [⟨0, 1272, 8, .var 60⟩] with ret := 8355 }

/-- The challenges' buffer is asked for. -/
def c8355 : Cut2 := { mkS 8355 [(.r13, .var 60), (.rbx, .var 24), (.rax, .var 59)] [⟨0, 1272, 8, .var 60⟩] with ret := 10725 }

def cuts : List Nat := [8266, 8277, 8317, 8349, 8352, 8355, 8373]

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start
