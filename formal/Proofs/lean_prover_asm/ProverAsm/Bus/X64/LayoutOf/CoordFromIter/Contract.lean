module

public import ProverAsm.Bus.X64.LayoutOf.CoordMem
public import ProverAsm.Model.Layout.Verifier.Equiv

/-!
# `tables::flushes`' `coords`, by contract

`<Vec<Vec<Coord>> as SpecFromIterNested<_, Map<slice::Iter<Vec<Form>>, _>>>::from_iter(out, start, end)` of the
pinned assembly (`ProverX64V3Clmul.Bus.LeafCoordFromIter.code`, 563 directives), `coords` of
`crates/prover/lean_vm_core/src/tables.rs`'s `flushes`:

    tuples.iter().map(|tuple| tuple.iter().map(coord).collect()).collect()

with `coord` inlined: each form's terms in key order (`BTreeMap`'s `Iter`, inlined), those with a nonzero
coefficient each made a coordinate, the `assert!` that the coefficient lies in `K` and the `unreachable!` past
degree two checked; one term is that coordinate (the `Vec` of one popped, then dropped by
`drop_glue::<Vec<Coord>>`), any other number their `Sum`. RDI is the result's 24 bytes, RSI and RDX the slice of
`Vec<Form>`s (24 bytes each).

The model is `Model.Layout.coordOf` on each form's terms (`coordsRs`), as `Verifier.tablesFlushesRs` has it.

The result's memory (`CoordMem`): the outer buffer (`24 · n` bytes, none for `n = 0`), each tuple's buffer
(`32 · len` bytes, none for an empty tuple), and each `Sum`'s buffer (its capacity, a power of two from `4`,
none for `Sum([])`), all handed out during the call (`NewBlocks`).

A failed allocation ends at `raw_vec::handle_error`, a stop entry. The capacity checks (`capacity_overflow`, the
`handle_error` of a size past `isize::MAX`), the `unwrap` of the iterator's front and of a parent while entries
remain, and `coord`'s two panics are unreachable from the precondition (`CoordOk`, the bounds).
-/

namespace ProverAsm.Bus.X64.LayoutOf.CoordFromIter

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutOf
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

@[expose] public section

/-- The symbol. -/
def coordFromIterLabel : Label :=
  "_RNvXs_NtNtCsgFX3jaOk65H_5alloc3vec21spec_from_iter_nestedINtB6_3VecIBU_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf5CoordEEINtB4_18SpecFromIterNestedB13_INtNtNtNtCskADBYZwJmSU_4core4iter8adapters3map3MapINtNtNtB2E_5slice4iter4IterIBU_NtNtCs2L9M1WNSt1a_8verifier6layout4FormEENCNCNvNtB1b_6tables7flushes00EE9from_iterB1b_"

/-- **The model**: each form of each tuple made a coordinate from its terms in key order. -/
def coordsRs (fss : List (List FormRs)) : List (List ProverAsm.Model.Layout.Coord) :=
  fss.map (·.map fun f ↦ ProverAsm.Model.Layout.coordOf ⟨f.terms⟩)

/-- A form `coord` turns into a coordinate without panicking: each term with a nonzero coefficient has its
coefficient in `K` (`c1 = c2 = 0`, the `assert!`) and a monomial of degree at most two (the `unreachable!`); at
most `2 ^ 32` terms. -/
def CoordOk (f : FormRs) : Prop :=
  f.terms.length < 2 ^ 32 ∧ ∀ t ∈ f.terms, t.2 ≠ 0 → t.2.c1 = 0 ∧ t.2.c2 = 0 ∧ t.1.length ≤ 2

/-- `from_iter(out, start, end)`'s precondition, with `S` bytes of stack and the runtime at `σ`: RSI the slice of
the `n` tuples `fss` (`n < 2 ^ 32`), RDX its end; tuple `i` a `Vec<Form>` (`FormsAt`) with its memory `rows[i]`,
of fewer than `2 ^ 32` forms, each `CoordOk`; the tuples' blocks live; RDI the result's 24 bytes, data memory; the
result, the slice, the stack and the blocks pairwise apart, the result and the slice none of the runtime's and
apart from its GOT slots; the direction flag clear; RSP 8 past a multiple of 16 (the ABI's:
the code's `vmovaps` to `16(%rsp)` and `48(%rsp)` ask it). -/
def CoordFromIterPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (fss : List (List FormRs))
    (rows : List FormsShape) (m : MachineData) : Prop :=
  let a := reg m .rsi
  let rs := [(reg m .rdi, 24), (a, 24 * fss.length)]
  let bs := rows.flatMap FormsShape.blocks
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ fss.length < 2 ^ 32 ∧
    reg m .rdx = off a (24 * fss.length) ∧
    rows.length = fss.length ∧
    (∀ i (h : i < fss.length) (h' : i < rows.length), FormsAt m.dmem (off a (24 * i)) fss[i] rows[i]) ∧
    (∀ fs ∈ fss, fs.length < 2 ^ 32 ∧ ∀ f ∈ fs, CoordOk f) ∧
    BlocksLive σ m.dmem bs ∧ Mapped m.dmem (reg m .rdi) 24 ∧ Mapped m.dmem a (24 * fss.length) ∧
    NotOwned σ rs ∧ GotApart (reg m .rdi) 24 ∧ GotApart a (24 * fss.length) ∧
    Statement.TranscriptTier.Disjoint (rs ++ stackRegion m S :: bs)

/-- `from_iter`'s postcondition: memory changed only in the result, the runtime's memory, the stack and what was
unmapped; the runtime given nothing; the result the `Vec<Vec<Coord>>` of `coordsRs fss` in the buffer `b`, its
rows' buffers and shapes `rows'`, every block of it handed out during the call and the new live blocks
(`NewBlocks`); the hole left alone; the direction flag clear. -/
def CoordFromIterPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (fss : List (List FormRs))
    (m m' : MachineData) : Prop :=
  ∃ σ' b rows', RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧
    CoordssIn m'.dmem (reg m .rdi) (coordsRs fss) b rows' ∧
    NewBlocks S σ σ' m m' (coordssBlocks b rows') ∧ HoleKept m m' ∧ m'.df = false

/-- **`from_iter`'s contract**: a failed allocation ends at a stop entry. -/
def CoordFromIterSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ fss rows, SpecOrStop (Kraken.label! coordFromIterLabel) (CoordFromIterPre rt S σ fss rows)
    (CoordFromIterPost rt S σ fss)

end

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter
