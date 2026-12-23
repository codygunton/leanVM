module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Cuts

/-!
# An opcode handler's error call (x86-64): the entry cut

A handler's fault path stores its fault (or finds it in the frame) at `o(%rsp)` and calls
`ExecError::new(192(%rsp), program, pc, o(%rsp))`: RDI the error at `192(%rsp)`, RSI the program
(the word at `88(%rsp)`), EDX the pc (the `u32` at `12(%rsp)`), RCX the fault; the call returns to
`ret`, from where the path jumps to its error exit (or is there already).

The cuts are over `cells`' frame (`Arith.Cells.rs`): region 0 the frame below the loop's RSP `R`
(ghost 17), ghosts `31` the program, `32` the pc. Their dirty ranges are `cells`' (a callee's return
slot, `48`, `112`, the error at `192`) and the `fb` bytes of the fault the walk stores at
`528(%rsp)`. `ErrCall.lean` proves the path for any entry, return, fault's offset, width and tag;
an instance runs its walks (`sym_walk`) from `entry fb i ret`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ErrCall

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- Where the path writes: a callee's return slot, `48(%rsp)`, `112`, the error at `192`, the
fault's `fb` bytes at `528`. -/
def dirtyE (fb : Nat) : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 56, 64), (0, 120, 121), (0, 200, 304), (0, 536, 536 + fb)]

/-- A cut of the path at `i`. -/
def mkCut (fb i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := Arith.Cells.rs
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  dirty := dirtyE fb
  ret := ret

/-- **The path's entry** at directive `i`: the program at `88(%rsp)`, the pc at `12(%rsp)`;
`ExecError::new` returns to `ret`. -/
def entry (fb i ret : Nat) : Cut2 :=
  mkCut fb i [(.rsp, .ptr 0 8)] [⟨0, 96, 8, .var 31⟩, ⟨0, 20, 4, .var 32⟩] ret

/-- After `ExecError::new` at `ret`: the error's site capacity (ghost 40) at `192(%rsp)`. -/
def afterErr (fb ret : Nat) : Cut2 := mkCut fb ret [(.rsp, .ptr 0 8)] [⟨0, 200, 8, .var 40⟩]

/-- The error exit `x`, the error at `192(%rsp)`. -/
def exitErr (fb x : Nat) : Cut2 := mkCut fb x [(.rsp, .ptr 0 8)] [⟨0, 200, 8, .var 40⟩]

/-- The call leaf's writes: the return slot, the fault's bytes. -/
def limE (fb : Nat) : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 536 + fb)]

end

end ProverX64V3Clmul.Execute.SegWalk.ErrCall
