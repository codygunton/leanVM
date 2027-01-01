module

public import ProverAsm.Commit.X64.Rows.CosetCuts
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, tag 2: the cuts of the frees after `Rebuild::run` (729 to 756)

The blocks of the sub-blocks' rows are freed one by one (745 to 750), then the block of the records (755). The cuts have
the seven regions of the walk and the GOT slot of `free` (ghost 57 at region 7). In the loop region 8 is the record of the
block that is freed next (ghost 33); ghost 34 is the address of `IN_TASK`'s byte, 62 the number of the records from it on,
ghost 63 the address of its word 4, which R12 holds.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The jumps of the frees, each with its target. -/
def jtF : List (Nat × Nat) := [(736, 751), (739, 745), (744, 751), (747, 741), (750, 741), (753, 756)]

def cutsF : List Nat := [745, 750, 752, 756]

/-- The frame's words that the code after the dispatch reads and that the dispatch keeps. -/
def leftW : List Write :=
  [⟨0, 24, 8, .var 60⟩, ⟨0, 32, 8, .var 9⟩, ⟨0, 40, 8, .var 25⟩, ⟨0, 48, 8, .var 36⟩, ⟨0, 56, 8, .var 24⟩,
    ⟨0, 64, 8, .var 34⟩, ⟨0, 72, 8, .var 23⟩, ⟨0, 88, 8, .var 54⟩, ⟨0, 312, 8, .bin .mul .W64 (.var 21) (.lit 8)⟩,
    ⟨0, 320, 8, .lit 9223372036854775800⟩, ⟨0, 328, 8, .var 56⟩, ⟨0, 336, 8, .var 22⟩, ⟨0, 344, 8, .ptr 1 0⟩]

/-- The records on the frame: their capacity, their address, their number. -/
def recsW : List Write := [⟨0, 376, 8, .var 42⟩, ⟨0, 384, 8, .var 41⟩, ⟨0, 392, 8, .var 52⟩]

/-- The vector of the rows built: its capacity, its buffer, its length. -/
def builtW : List Write := [⟨0, 264, 8, .var 55⟩, ⟨0, 272, 8, .var 54⟩, ⟨0, 280, 8, .var 55⟩]

/-- A cut of the frees at directive `i`. -/
def fc (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := rs1 ++ [(57, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 59), (.r12, .ptr 2 0)] ++ regs
  words := pushW ++ leftW ++ ⟨7, 0, 8, .label "free"⟩ :: words
  dirty := [(0, 0, 608)]
  labels := labs ++ [(gotLabel "free", 7)]
  ro := [2, 3, 4, 5, 6, 7]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := ret

def fA : Cut2 := fc 729 0 [(.rcx, .var 55), (.r14, .ptr 2 0)] recsW

/-- In the loop, at directive `i`. -/
def fl (i ret : Nat) : Cut2 :=
  { fc i ret [] (recsW ++ builtW) with
    rs := rs1 ++ [(57, 8), (33, 48)]
    regs := [(.rsp, .ptr 0 8), (.rbp, .var 59), (.r14, .ptr 2 0), (.rbx, .var 41), (.r15, .var 62), (.r12, .var 63),
      (.r13, .label "free")]
    ro := [2, 3, 4, 5, 6, 7, 8]
    aliases := [(.ptr 0 616, 6, 0), (.var 63, 8, 32)] }
def fL : Cut2 := fl 745 750
def fR : Cut2 := { fl 750 0 with aliases := [] }

/-- Before the free of the records, and after it. -/
def fe (i ret : Nat) (regs : List (Reg64 × Sym)) : Cut2 :=
  { fc i ret [] builtW with regs := [(.rsp, .ptr 0 8), (.rbp, .var 59), (.r14, .ptr 2 0)] ++ regs, words :=
      pushW ++ leftW ++ ⟨7, 0, 8, .label "free"⟩ :: (recsW ++ builtW) }
def fE : Cut2 := fe 752 756 [(.rbx, .var 41)]
def fZ : Cut2 := { fe 756 0 [] with aliases := [] }

/-- After the frees, with the walk's seven regions, before the `malloc` of the places (785). -/
def zA : Cut2 where
  i := 756
  rs := rs1
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 21), (.r14, .ptr 2 0)]
  words := pushW ++ leftW ++ builtW
  dirty := [(0, 0, 608)]
  labels := labs
  ro := [2, 3, 4, 5, 6]
  aliases := [(.ptr 0 616, 6, 0)]
  ret := 786

end

end ProverAsm.Commit.X64.Rows
