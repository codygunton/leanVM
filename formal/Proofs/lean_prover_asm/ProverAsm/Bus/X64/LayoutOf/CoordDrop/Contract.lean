module

public import ProverAsm.Bus.X64.LayoutOf.CoordMem

/-!
# `drop_glue::<Vec<Coord>>`, by contract

`core::ptr::drop_glue::<Vec<leaf::Coord>>(&mut v)` of the pinned `x86v3clmul` tier (assembly line
175622, ingested as `ProverX64V3Clmul.Bus.LeafCoordVec3`): RDI the `Vec`'s 24 bytes. For each
coordinate whose tag word is `6` (`Sum`) it calls itself on the `Sum`'s `Vec` (the coordinate plus
`8`), then, when the capacity is not `0`, ends with a tail jump to `free` of the buffer. It writes no
byte of the `Vec` or its coordinates.

So with the coordinates placed as `CoordsIn` says, every block they own (`vecBlocks`) is freed, and
nothing else changes but the runtime's memory and the stack.

Stack: the frame is the seven pushes and the callee's return slot, 64 bytes; a `Sum` nested `h`
deep runs `h` frames below the entry, and `free` runs at a frame's entry RSP, so `Sr + 64 * (h + 1)`
bytes suffice for terms of depth `h` (`CShape.depthL`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.CoordDrop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (BlocksLive)
open ProverAsm.Bus.X64.LayoutTables (Buf)
open ProverAsm.Model.Layout (Coord)

/-- `drop_glue::<Vec<leaf::Coord>>`. -/
def coordsDropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf5CoordEEB1c_"

section
variable [Kraken.Labels]

/-- The drop's entry, the runtime at `σ` with `S` bytes of stack: the direction flag clear; RDI a
`Vec<Coord>` holding `cs` in the buffer `b`, its terms placed as `ss`; the blocks they own live; the
`Vec`'s 24 bytes data memory; the `Vec` and the blocks pairwise apart, off the stack, none the
runtime's nor of its GOT slots. -/
def CoordsDropPre (rt : Runtime) (S : Nat) (σ : RtState) (cs : List Coord) (b : Buf)
    (ss : List CShape) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ CoordsIn m.dmem (reg m .rdi) cs b ss ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ BlocksLive σ m.dmem (vecBlocks b ss) ∧
    Regions σ m S ((reg m .rdi, 24) :: vecBlocks b ss)

/-- The drop's return: the runtime took the blocks back (they leave the live list, and memory
changed only in the runtime's memory, the stack and the blocks), left the hole alone; the direction
flag clear. -/
def CoordsDropPost (rt : Runtime) (S : Nat) (σ : RtState) (b : Buf) (ss : List CShape)
    (m m' : MachineData) : Prop :=
  ∃ σ', RtPost rt S σ σ' (InRegions (vecBlocks b ss)) m m' ∧
    σ'.live = (vecBlocks b ss).foldl List.erase σ.live ∧ HoleKept m m' ∧ m'.df = false

end

/-- **`drop_glue::<Vec<Coord>>`'s contract**, `free` needing `Sr` bytes of stack: terms of depth
`h` need `Sr + 64 * (h + 1)`. -/
def CoordsDropSpec [Host] (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ S σ cs b ss, Sr + 64 * (CShape.depthL ss + 1) ≤ S →
    Spec (Kraken.label! coordsDropLabel) (CoordsDropPre rt S σ cs b ss) (CoordsDropPost rt S σ b ss)

end ProverAsm.Bus.X64.LayoutOf.CoordDrop

end
