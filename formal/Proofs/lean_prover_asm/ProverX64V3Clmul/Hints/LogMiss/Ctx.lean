module

public import ProverAsm.Runtime.DispatchRt
public import ProverX64V3Clmul.Hints.Find.Spec
public import ProverX64V3Clmul.Hints.IndexNew

/-!
# `GPow::log_miss`: the call, and what its run keeps

A call of `GPow::log_miss` (`Call`): the runtime, the stack `S` its callees get (`find` and
`insert` at `S + 32`, `extend` at `S`), the runtime's state, the table `t0` in the blocks `h0`,
`bounded_dlog`'s table `tb0`, the entry state. Its entry's facts are `Ctx`: `LogMissSpec`'s
precondition at `S + extendFrame`.

The callees run from the frame's base `F = E - 48` (`E` the entry's RSP), with `S + extendFrame`
bytes of stack below it. `Carry c σ h t tb d` is what the run keeps from the entry to a state `d`,
the table `t` in the blocks `h`, `bounded_dlog`'s table `tb`, the runtime at `σ`:

- `fr`: the run's effect on the runtime: memory changed only on the entry's stack and in bytes
  given to the runtime (`Gg`: the `GPow`, `bounded_dlog`'s table, and the bytes that were the
  runtime's, unmapped, or an old block's at the entry, `FreshB`);
- `pu`: the pushed registers and the return address;
- the table (`GPowAt`), sound, its blocks live, apart from the stack, the `GPow`, `TABLE` and its
  blocks, and the constants, each of their bytes fresh;
- the live blocks the entry's less the old ones, plus the table's and the ones `bounded_dlog`'s
  table gained (`LiveSwap`), and `bounded_dlog`'s table as `DlogTableAt` has it.

`Carry.post` turns it, at the return, into `GPowPost`.
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints

public section

/-! ## Generic facts -/

public section

/-- A byte of a range apart from another is not the other's. -/
theorem not_in_of_apart {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hp : InRange b m p) : ¬ InRange a n p := fun h ↦
  not_both_of_apart hap ha hb h hp

/-- A byte of a non-wrapping range is its start plus an offset below its size. -/
theorem inRange_elim {a q : BitVec 64} {n : Nat} (hq : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨_, (IndexNewProof.eq_add_of_inRange hq).2, (IndexNewProof.eq_add_of_inRange hq).1⟩

end

end

end ProverX64V3Clmul.Hints.LogMissProof
