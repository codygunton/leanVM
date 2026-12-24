module

public import ProverAsm.Bus.X64.LayoutTables.Contract

/-!
# The drops of `layout_of`'s temporaries: the contracts

`layout_of` drops what `verifier::layout::tables()` returns twice: once as a `Vec<Table>` (the
prover's code, `drop_glue::<Vec<Table>>`, which drops each `Table` and each of its `Vec<Form>`s with
the prover's own copies), once as a `[Table]` slice before it frees the buffer itself (the verifier's
code, which lane B's `prove_execution` calls too). Each drop hands every block the value owns to
`free` and writes nothing else of the caller's.

A drop's precondition is the value's shape predicate (`TableAt`, `FlushesAt`, `TablesAt`, `FormsAt`)
and `DropIn`: the runtime's precondition; the direction flag clear; the value's bytes `rs` data
memory, none of the runtime's; the blocks `bs` the value owns live; `rs`, the stack and the blocks
pairwise apart. Its postcondition `DropOut`: the runtime goes to some `σ'` and takes the blocks back
(memory changes only in the runtime's memory, the stack, `bs` and what was unmapped); the live blocks
the old ones less `bs`; the direction flag clear; the hole left alone (`HoleKept`).

| function | ingested name | contract |
| --- | --- | --- |
| `drop_glue::<Table>`, the verifier's | `Verifier.LayoutTableTable` | `DropTableSpec dropTableLabel` |
| `drop_glue::<Table>`, the prover's | `Verifier.LayoutTableTable2` | `DropTableSpec dropTableCoreLabel` |
| `drop_glue::<Flushes>` | `Verifier.LayoutFlushesFlushes` | `DropFlushesSpec` |
| `drop_glue::<[Table]>` | `Verifier.LayoutTableTable3` | `DropTablesSpec` |
| `drop_glue::<Vec<Table>>`, the verifier's | `Verifier.LayoutTableVec` | `DropTableVecSpec dropTableVecLabel` |
| `drop_glue::<Vec<Table>>`, the prover's | `Verifier.LayoutTableVec2` | `DropTableVecSpec dropTableVecCoreLabel` |
| `drop_glue::<Vec<Form>>`, the prover's | `Verifier.LayoutFormVec4` | `DropFormVecSpec` |
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.Drops

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Model.Layout.Verifier
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion Disjoint)

/-! ## Labels -/

/-- `drop_glue::<verifier::layout::Table>`, the verifier's copy. -/
def dropTableLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCs2L9M1WNSt1a_8verifier6layout5TableEBF_"

/-- `drop_glue::<verifier::layout::Table>`, the prover's copy. -/
def dropTableCoreLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCs2L9M1WNSt1a_8verifier6layout5TableECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `drop_glue::<verifier::layout::Flushes>`, the verifier's copy. -/
def dropFlushesLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCs2L9M1WNSt1a_8verifier6layout7FlushesEBF_"

/-- `drop_glue::<[verifier::layout::Table]>`, the verifier's copy. -/
def dropTablesLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueSNtNtCs2L9M1WNSt1a_8verifier6layout5TableEBG_"

/-- `drop_glue::<Vec<verifier::layout::Table>>`, the verifier's copy. -/
def dropTableVecLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCs2L9M1WNSt1a_8verifier6layout5TableEEB1c_"

/-- `drop_glue::<Vec<verifier::layout::Table>>`, the prover's copy. -/
def dropTableVecCoreLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCs2L9M1WNSt1a_8verifier6layout5TableEECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `drop_glue::<Vec<verifier::layout::Form>>`, the prover's copy (the `[Form]` drop inlined). -/
def dropFormVecCoreLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCs2L9M1WNSt1a_8verifier6layout4FormEECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-! ## A drop's pre and post -/

section
variable [Kraken.Labels]

/-- **A drop's entry**, with `S` bytes of stack and the runtime at `σ`: the runtime's precondition; the
direction flag clear; the value's bytes `rs` data memory, none of the runtime's; the blocks `bs` live;
`rs`, the stack and `bs` pairwise apart. -/
def DropIn (rt : Runtime) (S : Nat) (σ : RtState) (rs bs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (∀ r ∈ rs, Mapped m.dmem r.1 r.2) ∧ BlocksLive σ m.dmem bs ∧
    NotOwned σ rs ∧ Disjoint (rs ++ stackRegion m S :: bs)

/-- **A drop's return**: the runtime goes to some `σ'` and takes back the blocks `bs`, the only memory
besides its own, the stack and what was unmapped that changes; the live blocks the old ones less `bs`;
the direction flag clear; the hole left alone. -/
def DropOut (rt : Runtime) (S : Nat) (σ : RtState) (bs : List (BitVec 64 × Nat)) (m m' : MachineData) :
    Prop :=
  ∃ σ', RtPost rt S σ σ' (InRegions bs) m m' ∧ σ.live.Perm (bs ++ σ'.live) ∧ m'.df = false ∧ HoleKept m m'

/-- **Every tuple of the flushes has a coordinate**: each `Vec<Form>` a drop hands to
`drop_glue::<[Form]>` is then a slice inside its buffer's block (the buffer of an empty `Vec` is a
dangling pointer, which the slice's precondition cannot place). `tablesRs` meets it. -/
def RowsFull (f : FlushesRs) : Prop := ∀ r ∈ f.push ++ f.pull, r ≠ []

/-- `drop_glue::<Table>(t)`'s precondition: RDI a `Table` holding `t` with memory `s`. -/
def DropTablePre (rt : Runtime) (S : Nat) (σ : RtState) (t : TableRs) (s : TableShape) (m : MachineData) :
    Prop :=
  TableAt m.dmem (reg m .rdi) t s ∧ RowsFull t.flushes ∧ DropIn rt S σ [(reg m .rdi, 104)] s.blocks m

/-- `drop_glue::<Flushes>(f)`'s precondition: RDI a `Flushes` holding `f` with memory `s`. -/
def DropFlushesPre (rt : Runtime) (S : Nat) (σ : RtState) (f : FlushesRs) (s : FlushesShape)
    (m : MachineData) : Prop :=
  FlushesAt m.dmem (reg m .rdi) f s ∧ RowsFull f ∧ DropIn rt S σ [(reg m .rdi, 48)] s.blocks m

/-- `drop_glue::<[Table]>(ptr, len)`'s precondition: RSI the length of `ts`, RDI the slice, each table
`ts[i]` at `104 · i` with memory `ss[i]`. -/
def DropTablesPre (rt : Runtime) (S : Nat) (σ : RtState) (ts : List TableRs) (ss : List TableShape)
    (m : MachineData) : Prop :=
  (reg m .rsi).toNat = ts.length ∧ ss.length = ts.length ∧
    (∀ i (h : i < ts.length) (h' : i < ss.length), TableAt m.dmem (off (reg m .rdi) (104 * i)) ts[i] ss[i]) ∧
    (∀ t ∈ ts, RowsFull t.flushes) ∧ DropIn rt S σ [(reg m .rdi, 104 * ts.length)] (ss.flatMap TableShape.blocks) m

/-- `drop_glue::<Vec<Table>>(v)`'s precondition: RDI a `Vec<Table>` holding `ts` with memory `s`. -/
def DropTableVecPre (rt : Runtime) (S : Nat) (σ : RtState) (ts : List TableRs) (s : TablesShape)
    (m : MachineData) : Prop :=
  TablesAt m.dmem (reg m .rdi) ts s ∧ (∀ t ∈ ts, RowsFull t.flushes) ∧ DropIn rt S σ [(reg m .rdi, 24)] s.blocks m

/-- `drop_glue::<Vec<Form>>(v)`'s precondition: RDI a `Vec<Form>` holding `fs` with memory `s`. (Its
`[Form]` drop is inlined, so an empty `Vec` reads nothing of its buffer.) -/
def DropFormVecPre (rt : Runtime) (S : Nat) (σ : RtState) (fs : List FormRs) (s : FormsShape)
    (m : MachineData) : Prop :=
  FormsAt m.dmem (reg m .rdi) fs s ∧ DropIn rt S σ [(reg m .rdi, 24)] s.blocks m

end

/-! ## The contracts -/

section
variable [Host]

/-- **`drop_glue::<Table>`'s contract**, at the label `l` of one of its copies. -/
def DropTableSpec (l : Label) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ t s, Spec (Kraken.label! l) (DropTablePre rt S σ t s) (DropOut rt S σ s.blocks)

/-- **`drop_glue::<Flushes>`'s contract.** -/
def DropFlushesSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ f s, Spec (Kraken.label! dropFlushesLabel) (DropFlushesPre rt S σ f s) (DropOut rt S σ s.blocks)

/-- **`drop_glue::<[Table]>`'s contract.** -/
def DropTablesSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ts ss, Spec (Kraken.label! dropTablesLabel) (DropTablesPre rt S σ ts ss)
    (DropOut rt S σ (ss.flatMap TableShape.blocks))

/-- **`drop_glue::<Vec<Table>>`'s contract**, at the label `l` of one of its copies. -/
def DropTableVecSpec (l : Label) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ts s, Spec (Kraken.label! l) (DropTableVecPre rt S σ ts s) (DropOut rt S σ s.blocks)

/-- **`drop_glue::<Vec<Form>>`'s contract** (the prover's copy). -/
def DropFormVecSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ fs s, Spec (Kraken.label! dropFormVecCoreLabel) (DropFormVecPre rt S σ fs s) (DropOut rt S σ s.blocks)

end

end ProverAsm.Bus.X64.LayoutOf.Drops

end
