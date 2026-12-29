module

public import ProverX64V3Clmul.Execute.SegRun.Worker.ContractDef
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec

/-!
# The outputs' drop: its contract (x86-64)

`drop_glue::<Vec<Option<Out>>>` (`ExecuteRunVec`): the `Vec` at RDI of the segments' outputs
(`Option<(Run, Segment, Vec<Lanes>)>`, 584 bytes each, `None` the word `-1` first): each `Some`
dropped by `drop_glue::<Out>` (`OutDropSpec`), then the buffer freed if its capacity is not `0`.

`OutsDropSpec`: from outputs `os` (`SlotAt`), output `i` owning the live blocks `bl i` (`Heap`), the
runtime takes back the buffer's block and every output's blocks; memory changes only in the
runtime's memory, the stack and those blocks.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (SegOut)

@[expose] public section

/-- The outputs' drop's frame: four pushes, a slot, the return slot of its call. -/
def outsFrame : Nat := 48

/-- The blocks of outputs `0` to `n - 1`. -/
def outsBlocks (bl : Nat → List Region) (n : Nat) : List Region := (List.range n).flatMap bl

/-- The blocks the drop gives back: the buffer's (if its capacity is not `0`) and the outputs'. -/
def outsAll (h : VecHdr) (bl : Nat → List Region) (n : Nat) : List Region :=
  h.block outBytes ++ outsBlocks bl n

/-- **The outputs' drop's precondition**, the runtime at `σ` with `S` bytes of stack below its
frame for its callees:

- the runtime's precondition, the direction flag clear;
- the `Vec` at RDI (`h`, of `os.length` outputs): its 24 bytes data memory, not wrapping, none of
  the runtime's, off the stack, apart from the blocks and the GOT slots;
- output `i` holds `os[i]` (`SlotAt`); a `Some` owns the blocks `bl i` (`Heap`), its first word below
  `2 ^ 63` (a capacity, not the `None` niche); a `None` owns none;
- the buffer's and the outputs' blocks live, pairwise apart, none empty;
- the caller's live blocks off the stack; the shared reads (`K.reads`) and the kit's read-only data
  (`K.ro`) data memory, none of the runtime's, off the stack and apart from the blocks. -/
structure OutsDropPre [Kraken.Labels] {T : Type} (K : WalkKit T) (rt : Runtime) (S : Nat)
    (σ : RtState) (os : List (Option SegOut)) (h : VecHdr) (bl : Nat → List Region)
    (m : MachineData) : Prop where
  rt : RtPre rt (S + outsFrame) σ m
  df : m.df = false
  vec : VecHdrAt m.dmem (reg m .rdi) h os.length
  vecOk : NoWrap (reg m .rdi) 24 ∧ GotApart (reg m .rdi) 24 ∧ ∀ i < 24,
    (m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i)).isSome ∧ ¬σ.own (reg m .rdi + BitVec.ofNat 64 i) ∧
    ¬scratchRet m (S + outsFrame) (reg m .rdi + BitVec.ofNat 64 i) ∧
    ¬InRegions (outsAll h bl os.length) (reg m .rdi + BitVec.ofNat 64 i)
  slots : ∀ i (hi : i < os.length), SlotAt m.dmem (slot h.ptr i) os[i]
  heap : ∀ i (hi : i < os.length) g, os[i] = some g →
    K.Heap m.dmem (slot h.ptr i) (slot h.ptr i + 288#64) (slot h.ptr i + 560#64) g.1 g.2.1 g.2.2
      (bl i)
  cap : ∀ i (hi : i < os.length) g, os[i] = some g →
    ∃ v, WordAt m.dmem (slot h.ptr i) 8 v ∧ v < 2 ^ 63
  noneBl : ∀ i (hi : i < os.length), os[i] = none → bl i = []
  live : BlocksLive σ m.dmem (outsAll h bl os.length)
  disj : Disjoint (outsAll h bl os.length)
  pos : ∀ b ∈ outsAll h bl os.length, 0 < b.2
  liveOff : ∀ b ∈ σ.live, ∀ i < b.2, ¬scratchRet m (S + outsFrame) (b.1 + BitVec.ofNat 64 i)
  reads : ∀ p, K.reads p → (m.dmem.get? p).isSome ∧ ¬σ.own p ∧
    ¬scratchRet m (S + outsFrame) p ∧ ¬InRegions (outsAll h bl os.length) p
  /-- The kit's read-only data (`WalkKit.ro`), which the kit's laws keep, as the shared reads. -/
  roOk : ∀ p, InRegions K.ro p → (m.dmem.get? p).isSome ∧ ¬σ.own p ∧
    ¬scratchRet m (S + outsFrame) p ∧ ¬InRegions (outsAll h bl os.length) p

/-- **The outputs' drop's postcondition**: the runtime goes to `σ'` taking back the buffer's and
the outputs' blocks, memory changing only in its memory, the stack and those blocks; the direction
flag clear. -/
def OutsDropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr)
    (bl : Nat → List Region) (n : Nat) (m m' : MachineData) : Prop :=
  ∃ σ', RtPostRel rt (S + outsFrame) σ σ' (InRegions (outsAll h bl n)) (InRegions (outsAll h bl n)) m m' ∧
    LiveSwap σ σ' (outsAll h bl n) [] ∧ m'.df = false

/-- **The contract of `drop_glue::<Vec<Option<Out>>>`**, at its entry. -/
def OutsDropSpec [Host] {T : Type} (K : WalkKit T) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (os : List (Option SegOut)) h bl, SpecOrStop (Kraken.label! ExecuteRunVec.entryLabel)
    (OutsDropPre K rt S σ os h bl) (OutsDropPost rt S σ h bl os.length)

end

end ProverX64V3Clmul.Execute.SegRun
