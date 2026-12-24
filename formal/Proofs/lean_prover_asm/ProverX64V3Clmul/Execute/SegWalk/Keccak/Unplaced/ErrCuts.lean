module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Call

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: the error path's cuts

An output cell past `MAX_CELLS` (`.LBB520_1196`, 7348): `OutOfMemory`'s tag `6` at `1936(%rsp)`,
`ExecError::new(1536(%rsp), program, pc, 1936(%rsp))` (7355), the program the word at
`128(%rsp)`, the pc the `u32` at `136(%rsp)`; after it (7356) RAX and EBX the error's first word
and its `u32` at `8`, and the `Ok` niche's `jne` to `.LBB520_1609` (10166).

- `eE`: the path's entry (7348), the words the program and the pc;
- `eA`: after the call (7356), the error at `1536(%rsp)` (`ErrKit.afterErrAt`);
- `eDl`: the path's writes, a callee's return slot, the error, the fault's tag.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The path's writes (region 0 from `R - 8`): a callee's return slot, the error at `1536(%rsp)`,
the fault's tag at `1936(%rsp)`. -/
def eDl : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1544, 1648), (0, 1944, 1948)]

/-- The entry's words: the program (`128(%rsp)`, ghost 31), the pc (`136`, ghost 32). -/
def eWords : List Write := [⟨0, 136, 8, .var 31⟩, ⟨0, 144, 4, .var 32⟩]

/-- **The error path's entry** (7348); `ExecError::new` returns to 7356. -/
abbrev eE : Cut2 := CellsKit.mkCut eDl 7348 [(.rsp, .ptr 0 8)] eWords 7356

/-- **After `ExecError::new`** (7356), the error at `1536(%rsp)`. -/
abbrev eA : Cut2 := ErrKit.afterErrAt eDl 7356 1536

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
