module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Model.Execute.CountBound
public import ProverAsm.Model.Segments.CountBound
public import ProverX64V3Clmul.Execute.SegRun.Worker.ContractDef

/-!
# Part of `Contract` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Worker.Contract`:
`SegRan`, `OutPlace`, `OutDropSpec`.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters
open ProverAsm.Model.Execute (Plan WalkState GPowTable)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable segMachine segOut Walk)

@[expose] public section

/-- **Where an out at RDI and its blocks `bl` lie**, for a call with `S` bytes of stack: the out's bytes
are data memory, do not wrap around and are apart from the runtime's GOT slots, none of them the
runtime's, on the call's stack or in a block; no byte of a block is on the call's stack. The drop's
pushes and `free` then change none of the headers it still reads. -/
def OutPlace [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (bl : List Region) : Prop :=
  Mapped m.dmem (reg m .rdi) outBytes ∧ NoWrap (reg m .rdi) outBytes ∧
    GotApart (reg m .rdi) outBytes ∧
    (∀ p, InRange (reg m .rdi) outBytes p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRegions bl p) ∧
    ∀ p, InRegions bl p → ¬ scratchRet m S p

/-- **The contract of `drop_glue::<(Run, Segment, Vec<Lanes>)>`** (an `Out`, `segments.rs:278`):
from an out at RDI holding `g` and owning the live blocks `bl` (`OutAt`, `Heap`), off the call's
stack, the runtime's memory and each other (`OutPlace`), the runtime takes the blocks back, memory changing only in its memory, the stack and the blocks, the hole left
alone (`HoleKept`: its only calls are `free`'s, whose post states it, and its own writes are to
data memory). -/
def OutDropSpec [Host] {T : Type} (K : WalkKit T) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (g : SegOut) bl, ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! ExecuteRunVec2.entryLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (∃ x, OutAt m.dmem (reg m .rdi) x g) ∧
      K.Heap m.dmem (reg m .rdi) (reg m .rdi + 288#64) (reg m .rdi + 560#64) g.1 g.2.1 g.2.2 bl ∧
      BlocksLive σ m.dmem bl ∧ Disjoint bl ∧ OutPlace σ m S bl)
    (fun m m' ↦ ∃ σ', RtPostRel rt S σ σ' (InRegions bl) (InRegions bl) m m' ∧ LiveSwap σ σ' bl [] ∧ m'.df = false ∧
      HoleKept m m')

/-- **Segment `c` ran** (`SegDone`), its walk ending in `r`; its output, if `Some`, owns the
blocks `bl` (`Heap`) and its first word (the run's streams' capacity) is below `2^63`; if `None`,
`bl` is empty; `bl`'s blocks are not empty (these three are what the outputs' drop asks of an
output, `OutsDropPre`'s `cap`, `noneBl`, `pos`). Each cell the segment owns holds some cell,
whatever the walk's end: a segment that gave up leaves the cells it wrote in the pages, so the pages
hold a memory after the round either way. An output that is `Some` holds the walk's rows
(`OutRowsRan`). -/
def SegRan {T : Type} [GPowTable T] [SharedGPowTable T] (K : WalkKit T) (plan : Plan)
    (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) (base : BitVec 64)
    (pg : Nat → BitVec 64) (bl : List Region) (d : DataMem) : Prop :=
  ∃ r, Walk (segMachine plan).interp (p.stop (bs.getD (c + 1) 0)) ((segMachine plan).init s p bs c)
      r ∧
    SlotAt d (slot base c) ((segOut (segMachine plan) r).map (·.2)) ∧
    (∀ x g, segOut (segMachine plan) r = some (x, g) →
      ∀ k, p.Owns (bs.getD c 0) (bs.getD (c + 1) 0) k → CellAt d (cellAddr pg k) (x.1.cells k)) ∧
    (∀ g, (segOut (segMachine plan) r).map (·.2) = some g →
      K.Heap d (slot base c) (slot base c + 288#64) (slot base c + 560#64) g.1 g.2.1 g.2.2 bl ∧
        ∃ v, WordAt d (slot base c) 8 v ∧ v < 2 ^ 63) ∧
    ((segOut (segMachine plan) r).map (·.2) = none → bl = []) ∧ (∀ b ∈ bl, 0 < b.2) ∧
    (∀ k, p.Owns (bs.getD c 0) (bs.getD (c + 1) 0) k → ∃ y, CellAt d (cellAddr pg k) y) ∧
    ∀ g, (segOut (segMachine plan) r).map (·.2) = some g → OutRowsRan plan s p bs c (slot base c) bl d

end

end ProverX64V3Clmul.Execute.SegRun
