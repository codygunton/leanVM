module

public import ProverAsm.Bus.X64.Table.Defs
public import ProverAsm.Model.Table.Prove

/-!
# `table_sumcheck::prove`'s memory: the loops' predicates

The round loop's invariant holds the model's driver (`Model.Table.Driver`) in memory (`DriverAt`):
the `Vec<Table>`, `eqr` and `chi` at their slots of the local area. The scalars `k`, `claim` and
`waiting` move between registers and the frame, so each cut places them itself.

A `Table` (224 bytes) holds the model's `Model.Table.Table` (`TableRecAt`). The offsets are those of
the record that the body writes after each `Form::new` (directives of `.LBB336_2`) and that the
round loop reads:

| offset | field | bytes |
| --- | --- | --- |
| 0 | `next_message`'s tag (bit 0) | 8 |
| 8 | `next_message`'s two `F192`s | 48 |
| 56 | `form` (`Callees.SummandAt`: `lin`, `groups`, `used`, `constant`) | 96 |
| 152 | `state`, a `Vec<F192x8>`; `None` a capacity above `isize::MAX` (the body writes `-1`) | 24 |
| 176 | `cols`, a `&[&[F64]]` (address, length) | 16 |
| 192 | `tau` | 8 |
| 200 | `weight` | 24 |

The local area's slots (from its base `loc`, ghost 25): the `Vec<Table>` at 1344 (six tables), the
`eq_table` result `eqr` at 1280, `chi`'s buffer address at 312.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees

@[expose] public section

/-! ## The pool's size -/

/-- **The pool's size fits in 32 bits.** Every dispatch's slot allocation (`T` slots) needs it. A named
hypothesis of this proof until lane B's `TopologyAt` carries it (EndTheorem6); one lemma then
discharges it. -/
def TBound (T : Nat) : Prop := T < 2 ^ 32

/-! ## A table -/

/-- Where a `Table`'s heap data is: its slice of columns and each column's words, its state's
buffer, capacity and length (in `F192x8`s). -/
structure TableRecBufs where
  slice : BitVec 64
  cols : List (BitVec 64)
  state : BitVec 64
  stateCap : Nat
  stateLen : Nat
  deriving Inhabited

/-- `next_message` at `a`: its tag's bit 0, then its two scalars when it is `Some`. -/
def NextAt (d : DataMem) (a : BitVec 64) : Option (E × E) → Prop
  | none => ∃ w, WordAt d a 8 w ∧ w % 2 = 0
  | some (x, y) => (∃ w, WordAt d a 8 w ∧ w % 2 = 1) ∧ EsAt d (off a 8) [x, y]

/-- `state` at `a`: `None` a capacity word above `isize::MAX`; `Some` a `Vec<F192x8>` in the buffer
`b.state`, of capacity `b.stateCap`, its first `b.stateLen` vectors the model's. -/
def StateAt (d : DataMem) (a : BitVec 64) (b : TableRecBufs) : Option ProverAsm.Model.Table.State → Prop
  | none => ∃ c, WordAt d a 8 c ∧ 2 ^ 63 ≤ c
  | some st => VecAt d a b.state b.stateLen ∧ UsizeAt d a b.stateCap ∧
      NoWrap b.state (192 * b.stateLen) ∧ ∀ j < b.stateLen, X8At d (off b.state (192 * j)) (st j)

/-- **The `Table` at `a`** (`tableBytes`) holding the model's table `t`, its heap data in `b`. -/
def TableRecAt (d : DataMem) (a : BitVec 64) (b : TableRecBufs) (t : ProverAsm.Model.Table.Table) : Prop :=
  NextAt d a t.nextMessage ∧ SummandAt d (off a 56) t.form ∧ StateAt d (off a 152) b t.state ∧
    (UsizeAt d (off a 176) b.slice.toNat ∧ UsizeAt d (off a 184) t.cols.length ∧ b.slice ≠ 0 ∧
      b.slice.toNat % 8 = 0 ∧ ColsAt d b.slice b.cols (t.cols.map Array.toList)) ∧
    UsizeAt d (off a 192) t.tau ∧ BytesAt d (off a 200) t.weight.toBytes

/-! ## The driver -/

/-- Where the driver's heap data is: the tables' buffer and each table's data, `eqr`'s buffer, `chi`'s
buffer. -/
structure DriverBufs where
  tables : BitVec 64
  tabs : List TableRecBufs
  eqr : BitVec 64
  chi : BitVec 64

/-- **The driver in memory**, from the local area's base `loc`: the `Vec<Table>` at 1344 holding
the model's tables, `eqr` at 1280, `chi` in the buffer whose address is at 312. -/
def DriverAt (d : DataMem) (loc : BitVec 64) (b : DriverBufs) (dr : ProverAsm.Model.Table.Driver) : Prop :=
  (VecAt d (off loc 1344) b.tables dr.tables.length ∧ NoWrap b.tables (tableBytes * dr.tables.length) ∧
    b.tabs.length = dr.tables.length ∧
    ∀ i (h : i < dr.tables.length), TableRecAt d (off b.tables (tableBytes * i)) (b.tabs.getD i default)
      dr.tables[i]) ∧
  VecEAt d (off loc 1280) b.eqr dr.eqr.toList ∧
  (UsizeAt d (off loc 312) b.chi.toNat ∧ EsAt d b.chi dr.chi)

end

end ProverAsm.Bus.X64.Table
