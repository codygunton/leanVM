module

public import ProverAsm.Model.Segments.IndepDef
public import ProverAsm.Runtime.FixupsTable
public import ProverX64V3Clmul.Execute.SegRun.Worker.ContractPart

/-!
# A segment output's fixups (`SegFixupsAt`) from the worker's `SegRan`

NOT CLOSED: this module reduces the fixups' statement that `segments::finish`/`merge` read from an
output (`SegFixupsAt`, in the form `Top.Cuts`' `MergeHead.model` consumes) to open facts, each with its
producer, instead of guessing them:

* `KitFixups K` (the kit's law): the objects' heap `K.Heap` of an output whose segment has well-formed fixups
  (`SegFixOk`) and whose blocks end below `2 ^ 64` holds the fixups' bytes, the overlay's table and the rows'
  chunk vectors (`SegFixupsAt`), and reads only the output's own bytes, its blocks and the kit's read-only
  data. For the worker's kit (`SegWalk.Kit.workerKit`) it is proved in `KitFixups.lean` (WorkerSite-10c) from
  `HeapAt`.
* the blocks end below `2 ^ 64` (`hlow`): the runtime's `LiveMapped` for the live blocks `bl`.

`SegFixOk` of the walk's result (every fixup names a table below `6`, a row below the table's recorded rows, a
count's place within the row's bound, `FieldOk`, the Rust's `nth(i).unwrap()`, and a cell the overlay holds) is
the model's `segOut_fixOk` (`Model.Segments.FixupsOk`).

The consumer (`FixupsInv.low`, `FixOuts.low`) needs no byte these reads touch to be the last address
`2 ^ 64 - 1`: the output's slot (`Ran`'s, from the outputs' live block, `LiveMapped`), its blocks (live,
`LiveMapped`) and `K.ro`'s bytes (the module's constants: a static image fact, named at the consumer).
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open LeanVM.Parameters

open ProverAsm.Model.Execute (Plan WalkState GPowTable)

open ProverAsm.Model.Segments (Prediction Arg Segment SharedGPowTable segMachine segOut Walk)

@[expose] public section

/-- **A segment's fixups are well formed**: each names a table below `6`, a row below the rows recorded in
that table, a count's place within the row's bound (`FieldOk`), and a cell the overlay holds. -/
def SegFixOk (g : Segment) : Prop :=
  ∀ i (h : i < g.fixups.size), g.fixups[i].table < 6 ∧ g.fixups[i].row < g.rows g.fixups[i].table ∧
    FieldOk g.fixups[i].table g.fixups[i].field ∧ (g.overlay g.fixups[i].cell).isSome

/-- **Segment `c`'s output holds its fixups**: the walk's run `r` (as `SegRan`'s) and, if it ends in a segment
`g`, `SegFixupsAt` of the output's slot, reading inside the slot and its blocks `bl`: the form
`MergeHead.model` consumes (`obl i := bl`). -/
def SegRanFix {T : Type} [GPowTable T] [SharedGPowTable T] (plan : Plan) (s : WalkState T)
    (p : Prediction Arg) (bs : List Nat) (c : Nat) (base : BitVec 64) (bl : List Region)
    (d : DataMem) : Prop :=
  ∃ r, Walk (segMachine plan).interp (p.stop (bs.getD (c + 1) 0)) ((segMachine plan).init s p bs c) r ∧
    ∀ g, (segOut (segMachine plan) r).map (·.2) = some g →
      ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d (slot base c) g.2.1 fp ctrl tt cp nch addr fx ∧
        ∀ q, SegFixupsReads (slot base c) fp ctrl g.2.1.fixups.size tt.mask cp nch q →
          InRange (slot base c) outBytes q ∨ InRegions bl q

end

end ProverX64V3Clmul.Execute.SegRun
