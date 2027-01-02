module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverX64V3Clmul.Code.Whir.RingSwitchRingFoldVec
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsTerms
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisRingVec

/-!
# The drops of the opening's tables: their contracts (x86-64)

The drop glue of a value frees each block that the value owns. Nothing else changes, and no run of it stops.

- `FieldsAt`, `fieldBlocks`: the `Vec`s among a value's fields, by a list of offsets and element sizes, and their blocks. `RowsAt`: a `Vec` of such values.
- `DropPre`, `DropPost`: a value of `n` bytes that owns the blocks `bs`; they are taken back.
- `RingFoldsSpec`: `Vec<(RingFold, usize, usize)>`. `RingsSpec`: `Vec<Ring>`. `TermsSpec`: `Terms`.
-/

namespace ProverX64V3Clmul.Whir.Drops

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.RawVec (RawVecAt)
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt LiveSwap)

@[expose] public section

/-- **The `Vec` fields of the value at `a`**: for each offset of the layout `lay` the capacity and the buffer `hs`. -/
def FieldsAt (d : DataMem) (a : BitVec 64) (lay : List (Nat × Nat)) (hs : List VecHdr) : Prop :=
  hs.length = lay.length ∧ ∀ x ∈ lay.zip hs, RawVecAt d (off a x.1.1) x.2

/-- Their blocks, each element of the layout's size. -/
def fieldBlocks (lay : List (Nat × Nat)) (hs : List VecHdr) : List (BitVec 64 × Nat) := (lay.zip hs).flatMap fun x ↦ x.2.block x.1.2

/-- **A `Vec` at `a`** in the buffer `h` of values of `sz` bytes, each with the `Vec` fields of its row. -/
def RowsAt (d : DataMem) (a : BitVec 64) (sz : Nat) (lay : List (Nat × Nat)) (h : VecHdr) (rows : List (List VecHdr)) : Prop :=
  VecHdrAt d a h rows.length ∧ ∀ i (hi : i < rows.length), FieldsAt d (off h.ptr (sz * i)) lay rows[i]

/-- Its buffer's block and those of the rows. -/
def rowsBlocks (sz : Nat) (lay : List (Nat × Nat)) (h : VecHdr) (rows : List (List VecHdr)) : List (BitVec 64 × Nat) := h.block sz ++ rows.flatMap (fieldBlocks lay)

/-- **The entry of a drop**, with `S` bytes of stack: the calling rule, the runtime at `σ`; the value of `n` bytes at RDI, and the blocks `bs` that it owns: live, and all apart. -/
def DropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (n : Nat) (bs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ CallRule m ∧ Mapped m.dmem (reg m .rdi) n ∧ (∀ b ∈ bs, b ∈ σ.live) ∧ Regions σ m S ((reg m .rdi, n) :: bs)

/-- **The return of a drop**: the blocks are taken back, and no other came or went; memory changed in them and in what the runtime may change. -/
def DropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (bs : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop :=
  ∃ σ', RtPostRel rt S σ σ' (InRegions bs) (InRegions bs) m m' ∧ LiveSwap σ σ' bs [] ∧ m'.df = false

/-! ## The layouts -/

/-- `BitFold`'s `Vec`s: the byte tables, `259` elements each, and the nibble tables, two halves of 32 bytes each. -/
def bitFoldLay (o : Nat) : List (Nat × Nat) := [(o, 24 * 259), (o + 24, 64)]

/-- `(RingFold, usize, usize)`, 176 bytes: `eq_lo`, `eq_hi`, and the two `BitFold`s. -/
def ringFoldLay : List (Nat × Nat) := [(0, 24), (24, 24)] ++ bitFoldLay 48 ++ bitFoldLay 104

/-- `Ring`, 120 bytes: the `BitFold`, `e_hi`, `point`. -/
def ringLay : List (Nat × Nat) := bitFoldLay 0 ++ [(56, 24), (80, 24)]

/-- `Pattern`, 120 bytes: `factors`, `claims`, the two tables of `low`, `active`. -/
def patternLay : List (Nat × Nat) := [(0, 32), (24, 8), (48, 192), (72, 192), (96, 1)]

/-- `Terms`, 136 bytes: `gamma`, `ranges`, `repeats`; its `patterns` are at `48`, its `rings` at `72`. -/
def termsLay : List (Nat × Nat) := [(0, 24), (24, 16), (96, 1)]

/-- The heap of a `Terms`. -/
structure TermsHeap where
  own : List VecHdr
  ph : VecHdr
  ps : List (List VecHdr)
  rh : VecHdr
  rs : List (List VecHdr)

def TermsHeap.blocks (t : TermsHeap) : List (BitVec 64 × Nat) :=
  fieldBlocks termsLay t.own ++ rowsBlocks 120 patternLay t.ph t.ps ++ rowsBlocks 120 ringLay t.rh t.rs

/-! ## The contracts -/

/-- **The drop of `Vec<(RingFold, usize, usize)>`.** -/
def RingFoldsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h rows, Spec (Kraken.label! Whir.RingSwitchRingFoldVec.entryLabel)
    (fun m ↦ DropPre rt S σ 24 (rowsBlocks 176 ringFoldLay h rows) m ∧ RowsAt m.dmem (reg m .rdi) 176 ringFoldLay h rows) (DropPost rt S σ (rowsBlocks 176 ringFoldLay h rows))

/-- **The drop of `Vec<Ring>`.** -/
def RingsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h rows, Spec (Kraken.label! Whir.BasisRingVec.entryLabel)
    (fun m ↦ DropPre rt S σ 24 (rowsBlocks 120 ringLay h rows) m ∧ RowsAt m.dmem (reg m .rdi) 120 ringLay h rows) (DropPost rt S σ (rowsBlocks 120 ringLay h rows))

/-- **The drop of `Terms`.** -/
def TermsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (t : TermsHeap), Spec (Kraken.label! Whir.BasisTermsTerms.entryLabel)
    (fun m ↦ DropPre rt S σ 136 t.blocks m ∧ FieldsAt m.dmem (reg m .rdi) termsLay t.own ∧ RowsAt m.dmem (off (reg m .rdi) 48) 120 patternLay t.ph t.ps ∧
      RowsAt m.dmem (off (reg m .rdi) 72) 120 ringLay t.rh t.rs) (DropPost rt S σ t.blocks)

end

end ProverX64V3Clmul.Whir.Drops
