module

public import Bridge.ProverAsm.Statement.RawVec

/-!
# `Vec<T>::push_mut` that may grow: its contract

`Vec<T>::push_mut(vec, elem)` (RDI, RSI) pushes the `size` bytes at `elem` onto the `Vec` at
`vec` (24 bytes: the capacity, the pointer, the length). When the `Vec` is full it first calls
`RawVec<T>::grow_one` (`GrowOneSpecFor`), which doubles the capacity (at least `4`) and moves the
block; then it copies the element into slot `len` and stores `len + 1` (`PushGrowSpecFor`). If the
allocation fails, the run reaches `raw_vec::handle_error`, a stop entry (`SpecOrStop`).

`walk::<Segment>`'s KECCAK row pushes a new chunk onto its table's `Vec<Vec<Krow>>` through
`Vec<Vec<Krow>>::push_mut` (`KrowPushMutSpec`); the chunks' `Vec` is never reserved, so its
`grow_one` is live.
-/

namespace ProverX64V3Clmul.Shim.Callees.PushGrow

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-- `Vec<Vec<trace::Krow>>::push_mut`, `lean_vm_core`'s. -/
def krowPushMutSym : Label :=
  "_RNvMsG_NtCsgFX3jaOk65H_5alloc3vecINtB5_3VecIBw_NtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4KrowEE8push_mutBP_"

/-- `push_mut`'s precondition, for elements of `size` bytes, with the runtime at `σ` and `S` bytes
of stack: the direction flag clear; RDI a `Vec` with capacity and pointer `h` and length `len`, its
block live and below `2^63` bytes; RSI the element's bytes `e`; the `Vec`, the element, the stack
and the block pairwise apart; the `Vec` and the element none of the runtime's memory nor of its GOT
slots. -/
def PushPre [Kraken.Labels] (size : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr)
    (len : Nat) (e : List UInt8) (m : MachineData) : Prop :=
  let a := reg m .rdi; let x := reg m .rsi
  m.df = false ∧ RtPre rt S σ m ∧ VecHdrAt m.dmem a h len ∧ size * h.cap.toNat < 2 ^ 63 ∧
    BlocksLive σ m.dmem (h.block size) ∧ e.length = size ∧ BytesAt m.dmem x e ∧
    Disjoint ((a, 24) :: (x, size) :: stackRegion m S :: h.block size) ∧
    NotOwned σ [(a, 24), (x, size)] ∧ GotApart a 24 ∧ GotApart x size

/-- `push_mut`'s postcondition, for elements of `size` bytes aligned to `align`: the runtime goes
to some `σ'`, memory changes only in the `Vec` and its old block, which alone may be
unmapped (`RtPostRel`); the `Vec`
holds a capacity and pointer `h'` and the length `len + 1`, its block live, its first `len`
elements as they were and then `e`. Either the `Vec` had room and nothing moved, or it was full and
`grow_one` doubled its capacity (at least `4`) into a block aligned to `align` that replaces the old
one among the live blocks (`Moved`). The `Vec` is not the runtime's, and it, the stack and the new
block are pairwise apart. The hole is left alone (`HoleKept`). -/
def PushPost [Kraken.Labels] (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr)
    (len : Nat) (e : List UInt8) (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  m'.df = false ∧ ∃ σ' h', RtPostRel rt S σ σ' (fun p ↦ InRange a 24 p ∨
      InRegions (h.block size) p) (InRegions (h.block size)) m m' ∧
    VecHdrAt m'.dmem a h' (len + 1) ∧ size * h'.cap.toNat < 2 ^ 63 ∧
    BlocksLive σ' m'.dmem (h'.block size) ∧
    BytesAt m'.dmem h'.ptr (bytesOf m.dmem h.ptr (size * len) ++ e) ∧
    ((h' = h ∧ σ'.live = σ.live) ∨
      (len = h.cap.toNat ∧ h'.cap.toNat = max (2 * h.cap.toNat) 4 ∧ h'.ptr.toNat % align = 0 ∧
        σ'.live = h'.block size ++ (h.block size).foldl List.erase σ.live ∧
        Moved S σ σ' m m' (h.block size) (h'.block size))) ∧
    NotOwned σ' [(a, 24)] ∧ Disjoint ((a, 24) :: stackRegion m S :: h'.block size) ∧
    HoleKept m m'

/-- **The contract of `push_mut`'s copy `sym`** that may grow, for elements of `size` bytes
aligned to `align`, for every runtime state, `Vec` and element. -/
def PushGrowSpecFor [Host] (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h len e, SpecOrStop (Kraken.label! sym) (PushPre size rt S σ h len e)
    (PushPost size align rt S σ h len e)

/-- **`Vec<Vec<Krow>>::push_mut`'s contract**: a `Vec<Krow>` (24 bytes, aligned to `8`) pushed. -/
abbrev KrowPushMutSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  PushGrowSpecFor krowPushMutSym 24 8 rt S

end

end ProverX64V3Clmul.Shim.Callees.PushGrow
