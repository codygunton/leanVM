module

public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Layout.FillJob.Kit

/-!
# The fills' block closures: a trampoline's shape

A block closure's piece (`FillBlockIn`) differs between the trampolines in its table (`kind`), the frame's size,
the buffer's offset, the live slots, the frame's layout (`FrameAt`) and a trace row's bytes: a `Shape`. Every cut of a
piece, entered
with `fsz = 8` (`Block.Base`), has the same first six regions (`baseRs`: the frame region from RSP − 8, four
of the job's, `TABLES`' 56 bytes), the same dirty range (`dirtyAll`: the
frame region), no born region and only the frame region writable (`onlyFrame`), and every leaf's writes lie in the
frame region, miss the live slots and, but
at a row's end, the buffer (`frameOk`).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- A trampoline's block closure's piece: its table, frame size, buffer offset, live slots, frame layout, the bytes of
a row of its trace, the sizes of its cuts' regions 1 to 4, its label regions and the registers it keeps. -/
structure Shape where
  kind : TableKind
  frameSize : Nat
  bufOff : Nat
  keep : List (Nat × Nat)
  FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop
  rowSz : Nat
  sz : Nat × Nat × Nat × Nat
  labs : List (Label × Nat)
  regs : List Reg64
  keep_le : ∀ o ∈ keep, o.1 + o.2 ≤ frameSize
  buf_le : bufOff + 8 * runRows * kind.nCommittedColumns ≤ frameSize

/-- `g_pow`'s `TABLES`. -/
def tLabel : Label := "_RNvNvNtCsd8h9mZOP97a_3isa7program5g_pow6TABLES"

/-- The regions of every cut: the frame region, `fs` bytes, four of the job's, of `sz` bytes, and `TABLES`. -/
def baseRs (fs : Nat) (sz : Nat × Nat × Nat × Nat) : List (Nat × Nat) :=
  [(17, fs), (18, sz.1), (19, sz.2.1), (20, sz.2.2.1), (21, sz.2.2.2), (22, 56)]

/-- The sizes of `SET`'s, `DEREF`'s and `Arith`'s regions 1 to 4: the closure, the word holding `ctx`, `ctx`, the
rows'
`Rows`. -/
abbrev ctxSz : Nat × Nat × Nat × Nat := (16, 8, 96, 32)

/-- Their label region: `TABLES`. -/
abbrev tabLab : List (Label × Nat) := [(tLabel, 5)]

/-- The range a cut may have changed: the frame region. -/
def dirtyAll (fs : Nat) : List (Nat × Nat × Nat) := [(0, 0, fs)]

/-- A cut whose only writable region is the frame region, with no born region. -/
def onlyFrame (c : Cut2) : Bool := c.born == [] && (List.range c.rs.length).all fun r => r == 0 || c.ro.contains r

namespace Shape

variable (sh : Shape)

/-- The frame region's size, from RSP − 8. -/
abbrev fs : Nat := sh.frameSize + 8

/-- The buffer's bytes. -/
abbrev bufSize : Nat := 8 * runRows * sh.kind.nCommittedColumns

/-- The live slots' bytes in region 0. -/
def keepR : List (Nat × Nat) := sh.keep.map fun q => (q.1 + 8, q.2)

/-- A leaf's writes lie in the frame region and miss the live slots, and the buffer when `buf`. -/
def frameOk (buf : Bool) (S : SState) : Bool :=
  writesWithin S [(0, 0, sh.fs)] && sh.keepR.all (fun q => ProverAsm.Bus.X64.LayoutTables.untouched S 0 q.1 q.2) &&
    (!buf || ProverAsm.Bus.X64.LayoutTables.untouched S 0 (sh.bufOff + 8) sh.bufSize)

/-- A cut: the shared regions, only the first writable, the dirty range, the label regions. -/
def IsCut (c : Cut2) : Bool :=
  onlyFrame c && c.rs.take 6 == baseRs sh.fs sh.sz && c.dirty == dirtyAll sh.fs && c.labels == sh.labs

end Shape

end

end ProverAsm.Layout.FillJob.Block
