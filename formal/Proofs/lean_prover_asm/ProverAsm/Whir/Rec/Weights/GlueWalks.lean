module

public import ProverAsm.Whir.Rec.Weights.FoldWalks
public import ProverAsm.Whir.Rec.Commit.Walks5
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import ProverAsm.Whir.Rec.Commit.Walks5
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The glue: the walks around its dispatch (x86-64)

From the queries' table (directive 6264) the code drops a span, lays the two claims side by side, makes three powers of `λ`, tests the two tables' lengths, computes the width of a chunk and the number of the chunks from
the number of the threads, and publishes the job or calls its trampoline itself.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.Commit (topoW topoL)
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jtU : List (Nat × Nat) := [(6298, 9210), (6309, 6320), (6316, 9009), (6319, 6311), (6323, 7233), (6328, 9470), (6332, 6337), (6336, 6341), (6371, 6376), (6375, 6380), (6389, 9217), (6394, 7236), (6397, 6503), (6401, 6503)]

def cutsU : List Nat := [6320, 6335, 6340, 6341, 6373, 6378, 6380, 6395, 6402, 6503, 6508, 6511, 9009, 9210, 9217, 9470, 7233, 7236]

/-- The queries' table is there (directive 6264). -/
def atD : Cut2 where
  i := 6264
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 18)]
  words := [fw 1504 (.lit 2), fw 1536 (.lit 0)]
  ret := 6272

/-- The span is dropped (directive 6272): the two claims go side by side, the powers of `λ` are called for. -/
def atP : Cut2 where
  i := 6272
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 18)]
  words := [fw 2104 (.var 19), fw 2112 (.var 20), fw 2120 (.var 21), fw 848 (.var 22)]
  bounds := [alignFactAt 0 3144 16, alignFactAt 0 2872 16]
  ret := 6296

/-- The three powers are made (directive 6296): the tests of the lengths. -/
def atW : Cut2 where
  i := 6296
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 144 (.var 18), fw 152 (.lit 3), fw 88 (.var 19), fw 3152 (.var 19), fw 3200 (.var 19)]

/-- The number of the threads is read (directive 6320), for the width of a chunk. -/
def atN0 : Cut2 where
  i := 6320
  rs := [(17, 7832), (30, 20)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 88 (.var 19)] ++ topoW
  labels := [(topoL, 1)]

/-- A 32nd part of a thread's share is RAX, its rest RDX (directive 6336 after the long division, 6341 after the short one). -/
def atU (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.rdx, .var 21)]
  words := [fw 88 (.var 19), fw 464 (.var 22)]

/-- The number of the chunks is RAX (directive 6374 after the long division, 6379 after the short one). -/
def atQ (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20)]
  words := []

/-- The number of the chunks is R14 (directive 6380). -/
def atR : Cut2 where
  i := 6380
  rs := [(17, 7840), (30, 20), (31, 1)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20)]
  words := [fw 8 (.ptr 2 0), ⟨2, 0, 1, .lit 0⟩] ++ topoW
  labels := [(topoL, 1)]

/-- **One claim for all** (directive 6503): R14 the chunks. -/
def atL : Cut2 where
  i := 6503
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20)]
  words := []
  ret := 6508

/-- The weights are glued (directive 6508). -/
def atX : Cut2 where
  i := 6508
  rs := [(17, 7840), (31, 1)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 8 (.ptr 1 0)]

sym_walk wD := run code jtU cutsU atD.i atD.S
sym_walk wP := run code jtU cutsU atP.i atP.S
sym_walk wW := run code jtU cutsU atW.i atW.S
sym_walk wN0 := run code jtU cutsU atN0.i atN0.S
sym_walk wU1 := run code jtU cutsU (atU 6336).i (atU 6336).S
sym_walk wU2 := run code jtU cutsU (atU 6341).i (atU 6341).S
sym_walk wQ1 := run code jtU cutsU (atQ 6374).i (atQ 6374).S
sym_walk wQ2 := run code jtU cutsU (atQ 6379).i (atQ 6379).S
sym_walk wR := run code jtU cutsU atR.i atR.S
sym_walk wL := run code jtU cutsU atL.i atL.S
sym_walk wX := run code jtU cutsU atX.i atX.S

end

end ProverAsm.Whir.Rec.Weights
