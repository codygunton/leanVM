module

public import ProverAsm.Commit.X64.Rows.PartsCuts

/-!
# `rows` of a codeword kept before its deep layers: the cuts after the dispatch

The dispatch ends at 1528, with `IN_TASK` cleared.

- `ta` (1528): the test of the parts' capacity. `free` of the parts returns to 1533.
- `tb` (1533): the result's three words. `free` of the places returns to 2190.
- `tc` (2190): the result is written. The pops and the return.

The regions: the frame, the result, and the GOT slot of `free` (ghost 57). The frame keeps the six pushes, the return
address, the result's address (344), the output's (72) and the flag (48). Ghosts as in `PartsCuts`.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps of the tail, each with its target. -/
def jtT : List (Nat × Nat) := [(1529, 1533), (1539, 2184), (2186, 2190)]

def cutsT : List Nat := [1533, 2190]

/-- The pushed callee-saved registers and the return address, the word of `free`'s GOT slot, the result's address. -/
def pushT : List Write :=
  [⟨0, 608, 8, .var 16⟩, ⟨0, 600, 8, .var 7⟩, ⟨0, 592, 8, .var 15⟩, ⟨0, 584, 8, .var 14⟩, ⟨0, 576, 8, .var 13⟩,
    ⟨0, 568, 8, .var 12⟩, ⟨0, 560, 8, .var 1⟩] ++ gotWords 1 ["free"] ++ [⟨0, 344, 8, .ptr 1 0⟩]

/-- A cut of the tail. -/
def mkT (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (dirty : List (Nat × Nat × Nat)) : Cut2 where
  i := i
  rs := [(17, 616), (5, 24), (57, 8)]
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushT ++ words
  dirty := dirty
  born := []
  labels := [(gotLabel "free", 2)]
  ro := [2]
  aliases := []
  ret := ret

def ta : Cut2 := mkT 1528 1533 [(.rbp, .var 55), (.r13, .var 38), (.r14, .var 41), (.r15, .var 24)]
  [⟨0, 72, 8, .var 40⟩, ⟨0, 48, 4, .var 54⟩] [(0, 0, 608)]

def tb : Cut2 := mkT 1533 2190 [(.rbp, .var 55), (.r13, .var 38), (.r15, .var 24)] [⟨0, 72, 8, .var 40⟩]
  [(0, 0, 608)]

def tc : Cut2 := mkT 2190 0 [] [⟨1, 0, 8, .var 38⟩, ⟨1, 8, 8, .var 40⟩, ⟨1, 16, 8, .var 38⟩] [(0, 0, 608), (1, 0, 24)]

end

end ProverAsm.Commit.X64.Rows
