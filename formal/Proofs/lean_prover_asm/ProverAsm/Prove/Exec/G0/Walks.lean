module

public import ProverAsm.Prove.Exec.G0.Cuts
public meta import ProverAsm.Prove.Exec.G0.Cuts

/-!
# `cpu::prove_execution`'s piece G0: the edge checks of its walks

Each leaf of the walks of `G0.Cuts`, checked against its target cut by the kernel: `edgeOk2` for a leaf at a cut,
`callOk2` for a call (the callee writes none of the regions: `free` and `drop_glue::<Trace>` change only the blocks
they take back, the runtime's memory and the stack), `exitOk` for the return. The ghosts the edges bind:

- `20` the unconstrained reads' length (`exec + 48`), at the entry's leaves;
- `21` the pages' buffer (`exec + 8`), `22` the index (`0` at the loop's entry, one more after each page), `23` the
  pages' count (`exec + 16`), `24` the page's word, at the loop's head.
-/

namespace ProverAsm.Prove.Exec.G0

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The unconstrained reads' length, `exec.unconstrained_reads.len()`. -/
def urLen : Sym := .load 2 48 8

/-- The prologue's and the result's writes. -/
def limE : List (Nat × Nat × Nat) := [(0, 0, 2944), (1, 0, 32)]

/-- **The entry to `.LBB325_13`** (no unconstrained read). -/
theorem wEntry_69 : edgeOk2 [(20, urLen)] entry c69 5 wEntry.S0 [(0, 0, 2944)] = true := by
  decide +kernel

/-- **The entry to `.LBB325_3`** (`keccak_blocks` of capacity `0`). -/
theorem wEntry_28 : edgeOk2 [(20, urLen)] entry c28 5 wEntry.S1 limE = true := by
  decide +kernel

/-- **The entry to `.LBB325_2`**. -/
theorem wEntry_25 : edgeOk2 [(20, urLen)] entry c25 5 wEntry.S1 limE = true := by
  decide +kernel

/-- `free` on `keccak_blocks`' buffer: RDI its word at `8`. -/
theorem w25_rdi : w25.S0.reg .rdi = some (.load 3 8 8) ∧ w25.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`free`'s call to `.LBB325_3`**. -/
theorem w25_ok : callOk2 [] [] [] c25 c28 5 w25.S0 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- **No page: to `.LBB325_8`**. -/
theorem w28_48 : edgeOk2 [] c28 c48 5 w28.S0 [] = true := by
  decide +kernel

/-- `free` on the pages' buffer, none in it: RDI its word at `8`. -/
theorem w28_rdi : w28.S1.reg .rdi = some (.load 2 8 8) ∧ w28.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`free`'s call to `.LBB325_8`**. -/
theorem w28_free : callOk2 [] [] [] c28 c48 5 w28.S1 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- The loop's ghosts at its entry: the buffer, index `0`, the count, the first page's word. -/
def loopIn : List (Nat × Sym) := [(21, .load 2 8 8), (22, .lit 0), (23, .load 2 16 8), (24, .load 2 8 8)]

/-- **The loop's entry**. -/
theorem w28_36 : edgeOk2 loopIn c28 c36 5 w28.S2 [] = true := by
  decide +kernel

/-- `free` on a page: RDI the page's word. -/
theorem w36_rdi : w36.S0.reg .rdi = some (.load 5 0 8) ∧ w36.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **A page's `free`**, the index one more. -/
theorem w36_ok : callOk2 [(22, .bin .add .W64 (.var 22) (.lit 1))] [] [] c36 c40 5 w36.S0 [(0, 0, 8)] [] [] =
    true := by
  decide +kernel

/-- **The next page**: its word at RBX + 8 R12. -/
theorem w40_36 :
    edgeOk2 [(24, .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)))] c40 c36 5 w40.S0 [] = true := by
  decide +kernel

/-- **The last page: to `.LBB325_8`**. -/
theorem w40_48 : edgeOk2 [] c40 c48 5 w40.S1 [] = true := by
  decide +kernel

/-- `free` on the pages' buffer: RDI the buffer. -/
theorem w40_rdi : w40.S2.reg .rdi = some (.var 21) ∧ w40.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`free`'s call to `.LBB325_8`**. -/
theorem w40_free : callOk2 [] [] [] c40 c48 5 w40.S2 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- **To `.LBB325_11`**, the unconstrained reads moved into the result or their `Vec` of capacity `0`. -/
theorem w48_56 : edgeOk2 [] c48 c56 5 w48.S0 [] = true ∧ edgeOk2 [] c48 c56 5 w48.S1 [] = true := by
  decide +kernel

/-- `free` on the unconstrained reads' buffer: RDI its word at `40` of the run. -/
theorem w48_rdi : w48.S2.reg .rdi = some (.load 2 40 8) ∧ w48.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`free`'s call to `.LBB325_11`**. -/
theorem w48_free : callOk2 [] [] [] c48 c56 5 w48.S2 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- `drop_glue::<Trace>` on the run's trace, `exec + 56`. -/
theorem w56_rdi : w56.S0.reg .rdi = some (.ptr 2 56) ∧ w56.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`drop_glue::<Trace>`'s call to `.LBB325_12`**. -/
theorem w56_ok : callOk2 [] [] [] c56 c60 5 w56.S0 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- **The return**. -/
theorem w60_exit : exitOk frameSize c60.toCut w60.S0 (.var 16) [] = true := by
  decide +kernel

end

end ProverAsm.Prove.Exec.G0
