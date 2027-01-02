module

public import ProverAsm.Whir.Rec.OpenFirst.GroupWalks
public meta import ProverAsm.Whir.Rec.OpenFirst.GroupWalks
public import ProverAsm.Contract.Whir.RecCut
public meta import ProverAsm.Contract.Whir.RecCut
import ProverAsm.Heavy

/-!
# The openings of level 0: the walks that read the opened leaves (x86-64)

From directive 3725 the code checks that the codeword's length is a power of two, copies the queries (3736, 3744), and sorts them and drops equal ones (6963 to 7104, `Order/`).

Region `0` is the frame with the stack argument, as in `GroupWalks.lean`; in `t37` region `1` is `memcpy`'s GOT slot, and the ghosts are those of `gh`.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The cuts where the walks stop. -/
def lcuts : List Nat := [3754, 6963, 8917, 9379]

def ljt : List (Nat × Nat) := [(3730, 8917), (3732, 3751), (3738, 9379), (3746, 6963), (3750, 3754), (7104, 3748)]

/-- The local tree is built: RBP is the number of the queries. -/
def t25 : Cut2 := tB 3725 [] [(.rbp, .var 18)] [1656] [] [] (ret := 3737)

/-- The block for the copy is allocated, RAX its address; RBP is the number of the queries, RBX its eightfold. -/
def t37 : Cut2 where
  i := 3737
  rs := [(17, recFrame + 16), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 19), (.rbp, .var 20), (.rbx, .var 21)]
  words := [fw 40 (.var 22), ⟨1, 0, 8, .label "memcpy"⟩]
  labels := [("memcpy@GOTPCREL", 1)]
  ret := 3745

/-- The queries are copied: R12 is their number, RBP the copy. -/
def t45 : Cut2 := tB 3745 [] [(.r12, .var 18), (.rbp, .var 19)] [72] [] []
/-- The copy is sorted, and RDI of its numbers are kept. -/
def t102 : Cut2 := tB 7102 [] [(.rdi, .var 18), (.rbp, .var 19)] [72, 7824] [] []
/-- A refused allocation. -/
def t79 : Cut2 := tB 9379 [] [] [] [] [] (ret := 9383)

sym_walk x25 := run code ljt lcuts t25.i t25.S
sym_walk x37 := run code ljt lcuts t37.i t37.S
sym_walk x45 := run code ljt lcuts t45.i t45.S
sym_walk x102 := run code ljt lcuts t102.i t102.S
sym_walk x79 := run code ljt lcuts t79.i t79.S

end

end ProverAsm.Whir.Rec.OpenFirst
