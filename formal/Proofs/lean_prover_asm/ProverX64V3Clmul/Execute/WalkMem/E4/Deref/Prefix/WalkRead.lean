module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the read's walks

- `pRead` (3410, `s3410`): `read(a1)` inlined, R15 `a1`: the page past the table (8083); the cell's
  count one more, its state `written`, `counts` their maximum, the old count spilled to
  `720(%rsp)`, `p`'s limbs in RBP, `96(%rsp)`, R15; written: on to the pointer (3451); else the
  unwritten reads' `Vec` full (3442) or not (3445).
- `pGO` (3442): `RawVec<u32>::grow_one` on it, back at 3445.
- `pPush` (3445, `s3445`): `a1` pushed.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

sym_walk pRead := run code jt [3442, 3445, 3451, 8083] 3410 s3410
sym_walk pGO := run code jt [] 3442 sNone
sym_walk pPush := run code jt [3451] 3445 s3445


end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
