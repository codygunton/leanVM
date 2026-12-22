module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the walks' states

`Op::Deref { o1, o2, o3, mode }` (`execute.rs`): `a1 = at(fp, o1)`, `Machine::read(a1)` inlined
(the cell's page and the cell, `Mem::grow` below `used`, the unwritten read pushed), the pointer's
logarithm by the g-power index (hashbrown's probe, inlined) or `GPow::log_miss`, `a2` from it and
`o2` (`ExecError::new` on a wild pointer or past `MAX_CELLS`), then by `mode`: `Cell` (the cell
`a2` and the cell `a3`: `Mem::link`, `Mem::spread`, `Mem::conflict`), `Pc`/`Fp` (`GPow::extend`,
`Index::insert`, the cell put: `Mem::spread`, `Mem::conflict`); the bumps of `a2` and `a3`; the
`Drow` push (`malloc`, `grow_one`). Directives of `ProverX64V3Clmul.Execute.ExecuteMem.code`, the
entry `3387` (`.LBB484_567`). The cuts are the handler's join points, loop heads and exits; every
walk's state is `handlerS` (`WalkMem/Bridge.lean`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- No extra region. -/
def sNone : SState := handlerS [] [] [] []

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
