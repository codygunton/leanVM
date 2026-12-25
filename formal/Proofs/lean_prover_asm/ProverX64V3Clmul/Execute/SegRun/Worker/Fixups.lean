module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverAsm.Runtime.FixupsTable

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
* `SegFixOk` of the walk's result: every fixup names a table below `6`, a row below the table's recorded
  rows, a count's place within the row's bound (`FieldOk`, the Rust's `nth(i).unwrap()`), and a cell the
  overlay holds. The first, second and fourth follow from `SegMem.row` and `bump` by induction over the walk;
  the third (`field < 3`, `< 30` for a `Krow`) is the handlers' arity, which `Segment` does not record: the
  model must state it (`FieldOk` is what `finish` panics without). Owner: the model line (`SegMachine`,
  ProofSegC's `segOut` facts).
* the blocks end below `2 ^ 64` (`hlow`): the runtime's `LiveMapped` for the live blocks `bl`.

The consumer (`FixupsInv.reads`, `FixOuts.low`) needs every byte these reads touch below `2 ^ 63`: the
output's slot (`WorkerPre.slotsLow`), its blocks (a runtime fact: user addresses) and `K.ro`'s bytes (the
module's constants: a static image fact, named at the consumer).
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

/-- **The kit's fixups law**: an output at `o` whose heap the kit holds (`K.Heap`, the run at `o`, the segment at
`o + 288`, the lanes at `o + 560`) with well-formed fixups holds them (`SegFixupsAt`), and the fixups' reads
lie in the output's bytes and its blocks `bl`. -/
def KitFixups {T : Type} (K : WalkKit T) : Prop :=
  ∀ d o r (g : Segment) ks bl, K.Heap d o (o + 288#64) (o + 560#64) r g ks bl →
    (∀ b ∈ bl, b.1.toNat + b.2 < 2 ^ 64) → SegFixOk g →
    ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d o g fp ctrl tt cp nch addr fx ∧
      ∀ q, SegFixupsReads o fp ctrl g.fixups.size tt.mask cp nch q →
        InRange o outBytes q ∨ InRegions bl q ∨ InRegions K.ro q

/-- **Segment `c`'s output holds its fixups**: the walk's run `r` (as `SegRan`'s) and, if it ends in a segment
`g`, `SegFixupsAt` of the output's slot, reading inside the slot and its blocks `bl`: the form
`MergeHead.model` consumes (`obl i := bl`). -/
def SegRanFix {T : Type} [GPowTable T] [SharedGPowTable T] (K : WalkKit T) (plan : Plan) (s : WalkState T)
    (p : Prediction Arg) (bs : List Nat) (c : Nat) (base : BitVec 64) (bl : List Region)
    (d : DataMem) : Prop :=
  ∃ r, Walk (segMachine plan).interp (p.stop (bs.getD (c + 1) 0)) ((segMachine plan).init s p bs c) r ∧
    ∀ g, (segOut (segMachine plan) r).map (·.2) = some g →
      ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d (slot base c) g.2.1 fp ctrl tt cp nch addr fx ∧
        ∀ q, SegFixupsReads (slot base c) fp ctrl g.2.1.fixups.size tt.mask cp nch q →
          InRange (slot base c) outBytes q ∨ InRegions bl q ∨ InRegions K.ro q

/-- **`SegRan` gives the fixups**, given the kit's law and the walk's fixups well formed. -/
theorem SegRan.fixups {T : Type} [GPowTable T] [SharedGPowTable T] {K : WalkKit T} {plan : Plan}
    {s : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat} {base : BitVec 64}
    {pg : Nat → BitVec 64} {bl : List Region} {d : DataMem} (h : SegRan K plan s p bs c base pg bl d)
    (hK : KitFixups K) (hlow : ∀ b ∈ bl, b.1.toNat + b.2 < 2 ^ 64)
    (hF : ∀ r, Walk (segMachine plan).interp (p.stop (bs.getD (c + 1) 0))
      ((segMachine plan).init s p bs c) r → ∀ g, (segOut (segMachine plan) r).map (·.2) = some g →
      SegFixOk g.2.1) :
    SegRanFix K plan s p bs c base bl d := by
  obtain ⟨r, hw, -, -, hH, -, -⟩ := h
  exact ⟨r, hw, fun g hg ↦ hK d (slot base c) g.1 g.2.1 g.2.2 bl (hH g hg).1 hlow (hF r hw g hg)⟩

end

end ProverX64V3Clmul.Execute.SegRun
