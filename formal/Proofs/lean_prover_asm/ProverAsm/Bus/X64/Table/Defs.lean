module

public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Contract.Layout.F64Inv
public import ProverAsm.Contract.Sort.Pcs
public import ProverAsm.Runtime.Sites.BusTable

/-!
# The contracts of `table_sumcheck::prove`'s callees

`table_sumcheck::prove` (`TableSpec`) calls, besides the runtime and the transcript (`add_scalar`,
`duplex`: the runtime's contracts, `ProverAsm.Runtime.Contracts`), these functions of the pinned
tier, whose contracts its proof takes as hypotheses and other proofs discharge. Each layout below is
the pinned assembly's (`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`, read at the
callee's loads and at the caller's stores).

| callee | its call sites (directive) | contract |
| --- | --- | --- |
| `message_small` | 1957, 1974, 4142 | `Callees.MessageSmallSpec` |
| `eq_table` (`zeta[..n - 1]`) | 1194 | `EqTab.EqTableSpec` |
| `F64::inv` (in `zeta.inv()`) | 3117 | `F64Inv.InvTablesSpec` |
| `ipnsort<usize>` (`used.sort_unstable()`, from 21 columns) | 1178 | `Sort.IpnsortUsizeSpec` |
| `RawVec<leaf::Block>::grow_one` (the edges, 40 bytes) | 258 | `GrowOneSpecFor _ 40 8` |
| `RawVec<segments::Event>::grow_one` (the groups and their `right`s, 32 bytes) | 358, 541, 605 | `GrowOneSpecFor _ 32 8` |
| `RawVec<usize>::grow_one` (`used`) | 778 | `GrowOneSpecFor _ 8 8` |
| `do_reserve_and_handle` of `lean_vm_core` (`lin`, 32 bytes; `used`, 8 bytes) | 159, 955 | `ReserveSpecFor coreReserveSym` |
| `do_reserve_and_handle` of `fiat_shamir` (the proof's bytes) | 5356 | `TranscriptTier.ReserveSpec` |
| `drop_glue::<Vec<Table>>` | 5542 | `DropVecsSpec _ tablesHdrs` |

The directives are those of `drafts/TableSumcheck-directives.txt`. The `grow_one` copies are shared
by element layout across the tier: `Block`'s is the 40-byte one, `Event`'s the 32-byte one.

`expand::{closure#0}` (`entries`, called on the serial path below eight rows a half), the three
jobs the body publishes (`expand`'s and `fold_and_message`'s `map_reduce_chunks_mut`, the claims'
`map_collect`, `tableVtables`) and `mle_eval` (`MleEvalPar.MleEvalTaskSpec`, lane B's) take their
contracts from their own modules (`Table/Jobs`), which this structure's users add beside
`Callees`.

`Table`, 224 bytes (the drop glue's offsets): `form.lin` at 56 (a `Vec<(usize, F192)>`, 32 bytes an
element), `form.groups` at 80 (a `Vec<(usize, Lin)>`, 32 bytes an element, its `Lin` at 8),
`form.used` at 104 (a `Vec<usize>`), `state` at 152 (an `Option<Vec<F192x8>>`, 192 bytes an element,
`None` its capacity's niche: a capacity above `isize::MAX`).
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.RawVec ProverX64V3Clmul.Mle.EqTab
open ProverX64V3Clmul.Mle.FillTab (Disp)
open ProverAsm.Bus.X64.Products (DropVecsSpec recordHdrs)

@[expose] public section

/-! ## Labels -/

/-- `expand::{closure#0}`, the state's entries of one row block. -/
def entriesLabel : Label := "_RNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck6expands0_0B5_"

/-- `RawVec<leaf::Block>::grow_one`, the 40-byte copy. -/
def blockGrowOneLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf5BlockE8grow_oneBQ_"

/-- `RawVec<usize>::grow_one`, the `verifier` crate's copy. -/
def usizeGrowOneLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecjE8grow_oneCs2L9M1WNSt1a_8verifier"

/-- `drop_glue::<Vec<table_sumcheck::Table>>`. -/
def dropTablesLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck5TableEEB1c_"

/-! ## The tables' buffers -/

/-- Bytes of a `Table`. -/
abbrev tableBytes : Nat := 224

/-- The headers of table `i`'s buffers, from its record at `a`: `lin`, each group's `right`,
`groups`, `used`, and `state` unless it is `None` (its capacity word above `isize::MAX`). -/
def tableHdrs (d : DataMem) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  [(off a 56, 32)] ++
    recordHdrs (BitVec.ofNat 64 (wordOf d (off a 88) 8)) (wordOf d (off a 96) 8) 32 [(8, 32)] ++
    [(off a 80, 32), (off a 104, 8)] ++
    if wordOf d (off a 152) 8 < 2 ^ 63 then [(off a 152, 192)] else []

/-- `drop_glue::<Vec<Table>>` (RDI): each table's buffers, then the `Vec`'s own. -/
def tablesHdrs (m : MachineData) : List (BitVec 64 × Nat) :=
  let p := BitVec.ofNat 64 (wordOf m.dmem (off (reg m .rdi) 8) 8)
  ((List.range (wordOf m.dmem (off (reg m .rdi) 16) 8)).flatMap fun i ↦
    tableHdrs m.dmem (off p (tableBytes * i))) ++ [(reg m .rdi, tableBytes)]

/-! ## The callees' contracts together -/

/-- The stack each callee uses. -/
structure Frames where
  messageSmall : Nat
  eqTable : Nat
  inv : Nat
  sort : Nat
  growOne : Nat
  reserve : Nat
  drop : Nat

/-- **The contracts of `table_sumcheck::prove`'s out-of-line callees** that are code of the pinned
tier, on the runtime `rt`, the dispatch's shared memory `X` for `eq_table`. -/
structure Callees [Host] (rt : Runtime) (F : Frames) (X : Disp) : Prop where
  messageSmall : MessageSmallSpec rt F.messageSmall
  eqTable : EqTableSpec rt F.eqTable X
  inv : ProverAsm.Contract.Layout.F64Inv.InvTablesSpec F.inv
  sort : ProverAsm.Contract.Sort.IpnsortUsizeSpec rt F.sort
  growBlock : GrowOneSpecFor blockGrowOneLabel 40 8 rt F.growOne
  growEvent : GrowOneSpecFor eventGrowOneSym 32 8 rt F.growOne
  growUsize : GrowOneSpecFor usizeGrowOneLabel 8 8 rt F.growOne
  reserveLin : ReserveSpecFor coreReserveSym 32 8 true rt F.reserve
  reserveUsed : ReserveSpecFor coreReserveSym 8 8 true rt F.reserve
  reserveFs : TranscriptTier.ReserveSpec rt F.reserve
  dropTables : DropVecsSpec dropTablesLabel tablesHdrs rt F.drop

end

end ProverAsm.Bus.X64.Table
