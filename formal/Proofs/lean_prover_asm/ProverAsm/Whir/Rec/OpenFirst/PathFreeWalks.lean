module

public import ProverAsm.Whir.Rec.OpenFirst.GroupWalks
public meta import ProverAsm.Whir.Rec.OpenFirst.GroupWalks
public meta import ProverAsm.Whir.Rec.Kit.Stage
import ProverAsm.Heavy

/-!
# The openings of level 0: the walks of its end (x86-64)

After the join (4299) the code frees the known nodes' block, the local tree's and the groups' (`f4299`, `f4303`, `f4308`), adds the opening to the transcript (`f4313`), and frees what the `ProverData` held: two
blocks of the table (`f4317`, `f4321`), the codeword's words where its tag (RBX) is 0 or 1 (`f4328`, `f4333`), the tree's nodes (`f4338`), the stack (`f4343`), and the rows' and the positions' blocks
(`f4349`, `f4357`). `f4362` sets the words that the next part starts with.

The walks with one `free` have the form of `walk_free` and `walk_skip` (`Rounds/FreeWalk.lean`); in `f4343` the two leaves end at different directives, as the code loads R14 after the call only.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit

set_option Elab.async false

@[expose] public section

/-- The jumps of the code from 4299 on. -/
def fjt : List (Nat × Nat) := [(4300, 4303), (4305, 4308), (4310, 4313), (4318, 4321), (4325, 4328), (4330, 4333), (4332, 4338), (4335, 4338), (4340, 4343), (4345, 4349), (4354, 4357), (4359, 4362)]
def fcuts : List Nat := [4303, 4308, 4313, 4321, 4328, 4333, 4338, 4343, 4349, 4357, 4362, 4367]

/-- A `free` of the block at the word `p`, where the word `c` is not 0. -/
def tF (i ret c : Nat) (ps : List Nat) : Cut2 where
  i := i
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := fw c (.var 19) :: (ps.mapIdx fun j o ↦ fw o (.var (20 + j))) ++ [⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ro := [1]
  ret := ret

def p4299 : Cut2 := tF 4299 4303 80 []
def p4303 : Cut2 := tF 4303 4308 120 [168]
def p4308 : Cut2 := tF 4308 4313 792 [200]
def p4313 : Cut2 := tB 4313 [] [(.r15, .var 18)] [] [] [] (ret := 4317)
def p4317 : Cut2 := tF 4317 4321 912 [816]
def p4321 : Cut2 := tF 4321 4328 896 [824]
def p4328 : Cut2 := tB 4328 [] [(.rbx, .var 18)] [] [] []
def p4333 : Cut2 := tF 4333 4338 592 [808]
def p4338 : Cut2 := tF 4338 4343 904 [208]
def p4343 : Cut2 := tF 4343 4348 448 [664]
def p4348 : Cut2 := tB 4348 [] [] [152] [] []
def p4349 : Cut2 := tF 4349 4357 256 [264, 136, 144]
def p4357 : Cut2 := tF 4357 4362 336 [344]
def p4362 : Cut2 := tB 4362 [] [] [] [] []

sym_walk f4299 := run recCode fjt fcuts p4299.i p4299.S
sym_walk f4303 := run recCode fjt fcuts p4303.i p4303.S
sym_walk f4308 := run recCode fjt fcuts p4308.i p4308.S
sym_walk f4313 := run recCode fjt fcuts p4313.i p4313.S
sym_walk f4317 := run recCode fjt fcuts p4317.i p4317.S
sym_walk f4321 := run recCode fjt fcuts p4321.i p4321.S
sym_walk f4328 := run recCode fjt fcuts p4328.i p4328.S
sym_walk f4333 := run recCode fjt fcuts p4333.i p4333.S
sym_walk f4338 := run recCode fjt fcuts p4338.i p4338.S
sym_walk f4343 := run recCode fjt fcuts p4343.i p4343.S
sym_walk f4348 := run recCode fjt fcuts p4348.i p4348.S
sym_walk f4349 := run recCode fjt fcuts p4349.i p4349.S
sym_walk f4357 := run recCode fjt fcuts p4357.i p4357.S
sym_walk f4362 := run recCode fjt fcuts p4362.i p4362.S

end

end ProverAsm.Whir.Rec.OpenFirst
