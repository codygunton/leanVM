module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Call

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the reads: `KeccakInput`'s cuts

`.LBB520_903` (9628), a read's top limb not zero: `KeccakInput`'s tag `9` at `848(%rsp)`, EBX at
`852`, `ExecError::new(528(%rsp), 88(%rsp), 12(%rsp), 848(%rsp))` (9634), returning to the error
exit 9637.

- `Er`: the entry (9628), the program at `88` and the pc at `12` (`ErrKit.entryWords`'), RBX's own;
- `Ar`: after the call (9637), the error at `528(%rsp)` (`ErrKit.afterErrAt`);
- `dlE`: the path's writes, a callee's return slot, the error, the fault.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (mkCut)

@[expose] public section

/-- The path's writes (region 0 from `R - 8`): a callee's return slot, the error at `528(%rsp)`,
the fault at `848(%rsp)`. -/
def dlE : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 640), (0, 856, 864)]

/-- The program at `88(%rsp)` and the pc at `12(%rsp)`, ghosts 31 and 32. -/
def wsE : List Write := [⟨0, 96, 8, .var 31⟩, ⟨0, 20, 4, .var 32⟩]

/-- The entry's registers: RSP `R`, RBX its own. -/
def regsE : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .var Reg64.rbx.idx)]

/-- **`KeccakInput`'s entry** (9628); `ExecError::new` returns to 9637. -/
abbrev Er : Cut2 := mkCut dlE 9628 regsE wsE 9637

/-- **After `ExecError::new`** (9637), the error at `528(%rsp)`. -/
abbrev Ar : Cut2 := ErrKit.afterErrAt dlE 9637 528

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads
