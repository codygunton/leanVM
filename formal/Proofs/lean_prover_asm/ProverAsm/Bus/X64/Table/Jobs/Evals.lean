module

public import ProverAsm.Bus.X64.Table.Defs
public import ProverAsm.Model.Table.Prove

/-!
# The claims' job: `for_each<map_collect<…prove::{closure#1}…>>`

The claims loop (`table_sumcheck.rs:450`, directives of `.LBB336_548`) publishes, for each table,
one task a column (`tableVtables`' third entry, `tableCollectVtableLabel`). The job's environment
`data` holds `w`; `w`'s word 0 is `o`, the word that holds the output buffer's address `out`; `w`'s
word 8 is `e`, the closure's environment: the columns' slice, their count, `chi`'s buffer, `tau`.
Task `c` (the trampoline, `.Lfunc_begin370`) checks `c` against the count (else
`panic_bounds_check`), calls `mle_eval(col_c, chi[..tau])` into its frame and copies the 24 bytes
to `out + 24·c`: the column's multilinear at the table's point, `Model.Table.claimsOf`'s `evals`
(`Sites/BusTable.evals_site`).

The trampoline's proof uses `mle_eval`'s contract on any thread (lane B's `MleEvalTaskSpec`); the
constants that `mle_eval` reads are in `tableRodata`, which the invariant keeps in place
(`RodataIn`).
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.Products (putBytes)

@[expose] public section

/-- The claims job's trampoline: what `tableVtables`' third vtable's `call` slot holds. -/
def collectLabel : Label :=
  (ProverAsm.Statement.Bus.X64.tableVtables[2]'(by simp [ProverAsm.Statement.Bus.X64.tableVtables])).2

/-- `table_sumcheck::prove`'s constants in place: their bytes, not wrapping around, aligned (`TablesAt`
without the stack, which `JobSpec`'s `J` keeps apart). -/
def RodataIn [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ t ∈ tableRodata, BytesAt d (Kraken.label! t.1).toBitVec t.2 ∧
    NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧ (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0

/-- The constants' bytes. -/
def RodataBytes [Kraken.Labels] (p : BitVec 64) : Prop := InRegions (tableRegions tableRodata) p

/-- The claims job's environment, and where the table's data is: the columns' slice `slice`, the
columns' words at `cs`, `chi`'s buffer, `tau`; the output buffer `out`. -/
structure EvalsView where
  data : BitVec 64
  w : BitVec 64
  o : BitVec 64
  e : BitVec 64
  out : BitVec 64
  slice : BitVec 64
  cs : List (BitVec 64)
  chi : BitVec 64
  tau : Nat

namespace EvalsView

/-- The words the trampoline reads, with their values, for `n` columns. -/
def words (y : EvalsView) (n : Nat) : List (BitVec 64 × Nat) :=
  [(y.data, y.w.toNat), (y.w, y.o.toNat), (off y.w 8, y.e.toNat), (y.o, y.out.toNat),
    (y.e, y.slice.toNat), (off y.e 8, n), (off y.e 16, y.chi.toNat), (off y.e 24, y.tau)]

/-- The output's bytes, `n` scalars. -/
def Out (y : EvalsView) (n : Nat) (p : BitVec 64) : Prop := InRange y.out (24 * n) p

/-- The bytes the tasks read: the words, the slice, the columns' words, `chi[..tau]`. -/
def Inp (y : EvalsView) (cols : List (List K)) (p : BitVec 64) : Prop :=
  (∃ w ∈ y.words cols.length, InRange w.1 8 p) ∨ InRange y.slice (16 * cols.length) p ∨
    (∃ c < cols.length, InRange (y.cs.getD c 0) (8 * (cols.getD c []).length) p) ∨
    InRange y.chi (24 * y.tau) p

/-- The invariant, for the columns `cols` and the point `chi`: the words in place and not wrapping
around; the columns (`ColsAt`), `2^tau` words each; `chi`'s first `tau` scalars; the output mapped
and not wrapping around, apart from what the tasks read and from the constants; the constants in
place. -/
def Inv [Kraken.Labels] (y : EvalsView) (cols : List (List K)) (chi : List E) (d : DataMem) : Prop :=
  (∀ w ∈ y.words cols.length, WordAt d w.1 8 w.2 ∧ w.1.toNat + 8 ≤ 2 ^ 64) ∧
    ColsAt d y.slice y.cs cols ∧ (∀ c ∈ cols, c.length = 2 ^ y.tau) ∧
    y.tau ≤ chi.length ∧ EsAt d y.chi (chi.take y.tau) ∧
    Mapped d y.out (24 * cols.length) ∧ NoWrap y.out (24 * cols.length) ∧
    (∀ p, y.Inp cols p ∨ RodataBytes p → ¬ y.Out cols.length p) ∧ RodataIn d

/-- The job's bytes: what the tasks read, the output, the constants, the running thread's
`WORKER_ID` at `cell`. -/
def J [Kraken.Labels] (y : EvalsView) (cols : List (List K)) (cell : BitVec 64) (p : BitVec 64) : Prop :=
  y.Inp cols p ∨ y.Out cols.length p ∨ RodataBytes p ∨ InRange cell 8 p

/-- A claim: its tasks in order, task `c` writing column `c`'s multilinear at `chi[..tau]` at
`out + 24·c`. -/
def eff (y : EvalsView) (cols : List (List K)) (chi : List E) : Claim → DataMem → DataMem :=
  loopEff fun c d ↦ putBytes d (off y.out (24 * c))
    (mleK (cols.getD c []).toArray (chi.take y.tau)).toBytes

end EvalsView

/-- **The claims job's contract**, on `T` workers: each claim writes its columns' evaluations at the
table's point, the model's `evalsOf` (`Sites/BusTable.evals_site`), and keeps the job's other
bytes. `tau ≤ 63`, as `mle_eval` needs (`TablePre`'s `maxTableTau` gives it). -/
def EvalsJobSpec [Host] (rt : Runtime) (S dtp : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : EvalsView) vt (cols : List (List K)) (chi : List E), y.tau ≤ 63 →
    ∀ T tbs, JobSpec rt S T tbs dtp ⟨y.data, vt, cols.length, Kraken.label! collectLabel⟩ cell
      (y.Inv cols chi) (y.J cols cell) (fun _ _ ↦ True) (y.eff cols chi) Eq (fun _ ↦ [])

end

end ProverAsm.Bus.X64.Table
