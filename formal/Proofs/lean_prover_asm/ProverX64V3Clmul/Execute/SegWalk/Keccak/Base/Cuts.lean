module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Call

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the base: the cuts

`base = at(fp, out)?` (directives 6260 to 6265): `fp` (`64(%rsp)`) plus `out` (`1800(%rsp)`)
against `MAX_CELLS`; below it, RCX the base and on to `.LBB520_1096` (6768); past it,
`.LBB520_1094` (6756) stores `OutOfMemory`'s tag `6` at `1536(%rsp)` and calls
`ExecError::new(528(%rsp), program, pc, 1536(%rsp))` (6763), the program the word at `128(%rsp)`,
the pc the `u32` at `136(%rsp)`; after it (6764) RAX and ECX the error's first word and its `u32`
at `8`, and the `Ok` niche's `jne` to `.LBB520_1674` (10506).

- `E`: the entry (6260), the words `fp`, the program, the pc, `out` (ghost 33);
- `A`: after the call (6764), the error at `528(%rsp)` (`ErrKit.afterErrAt`);
- `dl`: the path's writes, a callee's return slot, the error, the fault's tag.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Base

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (mkCut knownWords)

@[expose] public section

/-- The path's writes (region 0 from `R - 8`): a callee's return slot, the error at `528(%rsp)`,
the fault's tag at `1536(%rsp)`. -/
def dl : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 640), (0, 1544, 1548)]

/-- The path's jumps: `jae .LBB520_1094` (6263), `jmp .LBB520_1096` (6265), the niche's
`jne .LBB520_1674` (6767). -/
def jt : List (Nat × Nat) := [(6263, 6756), (6265, 6768), (6767, 10506)]

/-- **The base's entry** (6260): `fp`, the program, the pc, `out` (ghost 33); `ExecError::new`
returns to 6764. -/
abbrev E : Cut2 :=
  mkCut dl 6260 [(.rsp, .ptr 0 8)] (knownWords 1800) 6764

/-- **After `ExecError::new`** (6764), the error at `528(%rsp)`. -/
abbrev A : Cut2 := ErrKit.afterErrAt dl 6764 528

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Base
