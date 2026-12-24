module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushCut

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the push's cuts' facts

Table `t` holds `nR` rows at the drain's end (`xT`, `L` chunks). The cuts after the drain:

| cut | facts |
|---|---|
| `mretCut` | `qMret`: a new chunk is due; a non-null block (ghost 48) pushed's blocks, the table as at the drain's end |
| `pushedCut` | `qPushed`: the chunks' `Vec` `o'` with room (`NewOk`), ghost 49 its length `L` |
| `hdrStore` | `qHdrS`: ghost 53 `o'`'s pointer, region 3 (ghost 28) the new header's slot |
| `hdrCut` | `qHdr`: the table before the push (`PreRow`), region 3 (ghost 29) the last chunk's header |
| `rowCut` | `qRow`: ghost 51 the last chunk's length, region 4 (ghost 35) the row's slot |
| `endCut` | `qEnd`: the table after the push, `RowTableAt` with `nR + 1` rows |

Each holds the push (`Push`) from the drain's end (`BaseOk`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- A row's bytes, `16` to `176`. -/
theorem rowBytes_bounds (u : Nat) : 0 < rowBytes u ∧ rowBytes u ≤ 176 := by
  unfold rowBytes; split <;> omega

namespace DC

variable (r : DC)

/-- The table's rows at the drain's end. -/
abbrev nR : Nat := r.s.seg.rows r.t

/-- The table's chunks at the drain's end. -/
abbrev L : Nat := r.xT.chunks.length

/-- A chunk's block, `2^14` rows. -/
abbrev cb : Nat := chunkRows * rowBytes r.t

/-- A chunk's block is not empty (`malloc`'s request). -/
theorem cb_pos : 0 < r.cb := Nat.mul_pos (by decide) (rowBytes_bounds r.t).1

/-- The table's chunks' blocks at the drain's end. -/
abbrev cBk : List Region := r.xT.chunks.flatMap fun ch ↦ ch.1.block (rowBytes r.t)

variable [Kraken.Labels]

/-- After `malloc`. -/
def qMret (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.nR % chunkRows = 0 ∧ (g 48 ≠ 0 → ∃ b σc, r.BaseOk b ∧
    r.Push b σc (r.ob ++ [(g 48, r.cb)]) d ∧ RowTableAt d.dmem r.tA r.xT)

/-- The chunks' `Vec` `o'` with room for the new chunk at `g 48`, the old chunks' headers in it. -/
structure NewOk (g : Nat → BitVec 64) (d : MachineData) (b : PB) (σc : RtState) (o' : VecHdr) :
    Prop where
  base : r.BaseOk b
  push : r.Push b σc (o'.block 24 ++ (r.cBk ++ [(g 48, r.cb)])) d
  p0 : g 48 ≠ 0
  room : r.L < o'.cap.toNat
  outer : VecHdrAt d.dmem r.tA o' r.L
  old : ∀ i (hi : i < r.L),
    VecHdrAt d.dmem (o'.ptr + BitVec.ofNat 64 (24 * i)) r.xT.chunks[i].1 r.xT.chunks[i].2
  count : WordAt d.dmem (r.tA + 24#64) 8 r.nR
  cap : 24 * o'.cap.toNat < 2 ^ 63

/-- The new chunk's room. -/
def qPushed (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.nR % chunkRows = 0 ∧ ∃ b σc o', r.NewOk g d b σc o' ∧ g 49 = BitVec.ofNat 64 r.L

/-- The new chunk's header's store. -/
def qHdrS (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.nR % chunkRows = 0 ∧ ∃ b σc o', r.NewOk g d b σc o' ∧ g 49 = BitVec.ofNat 64 r.L ∧
    g 53 = o'.ptr ∧ g 28 = o'.ptr + BitVec.ofNat 64 (24 * r.L)

/-- The table before the push, its blocks the push's. -/
def PreOk (d : MachineData) (b : PB) (σc : RtState) (y : RowTable) : Prop :=
  r.BaseOk b ∧ r.Push b σc (y.blocks r.t) d ∧ PreRow d.dmem r.tA y r.nR

/-- The last chunk's header. -/
def qHdr (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ b σc y, r.PreOk d b σc y ∧ g 29 = y.outer.ptr + BitVec.ofNat 64 (24 * (r.nR / chunkRows))

/-- The row's room. -/
def qRow (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ b σc y, r.PreOk d b σc y ∧ g 29 = y.outer.ptr + BitVec.ofNat 64 (24 * (r.nR / chunkRows)) ∧
    g 51 = BitVec.ofNat 64 (r.nR % chunkRows) ∧
    g 35 = (lastHdr y r.nR).ptr + BitVec.ofNat 64 (rowBytes r.t * (r.nR % chunkRows))

/-- The back edge: the table after the push. -/
def qEnd (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ b σc x, r.BaseOk b ∧ r.Push b σc (x.blocks r.t) d ∧ RowTableAt d.dmem r.tA x ∧
    x.count = r.nR + 1

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
