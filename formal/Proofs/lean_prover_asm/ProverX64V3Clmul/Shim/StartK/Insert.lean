module

public import ProverX64V3Clmul.Shim.Start.Callees

/-!
# The hint map's `insert`'s contract, with its objects mapped

`HintsInsertSpec` here is the one of `Shim/Start/Callees.lean`, which keeps its text, with three more premises: the map's 48 bytes, `out`'s 24 and the value's 24 are
data memory. The contract there says this in its docstring and not in `InsertPre`. The one here also says that the hole is left alone at the return (`HoleKept`).
`HintsInsertSpec.start_of_mapped` gives the pre- and postcondition there for the calls whose objects are data memory.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Runtime.HashTable
open ProverAsm.Statement.TranscriptTier (InRegions Disjoint stackRegion BlocksLive NotOwned)
open ProverX64V3Clmul.Shim.Start (Hasher VecWords hintE)

@[expose] public section

/-- **`insert(out, map, key, value)`'s precondition** (RDI, RSI, EDX, RCX), the hint map's copy, for
a hasher `H`: the runtime's; the map at RSI (its table, then `RandomState`'s keys `k0`, `k1` at
`32`) holding `mp`, the key absent, room to grow into; its block live; the pool; the map's 48
bytes, `out` (24 bytes) and the value's header (24 bytes at RCX) data memory; the map's 48 bytes, `out`, the value, the
stack, the table and the pool pairwise apart, none the runtime's. -/
def InsertPre [Kraken.Labels] (H : Hasher) (rt : Runtime) (S : Nat) (σ : RtState) (k0 k1 : BitVec 64)
    (ctrl : BitVec 64) (t : RawTable UInt32 VecWords) (mp : UInt32 → Option VecWords)
    (v : VecWords) (m : MachineData) : Prop :=
  let a := reg m .rsi; let key := (reg m .rdx).toNat % 2 ^ 32
  m.df = false ∧ RtPre rt S σ m ∧ Mapped m.dmem a 48 ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    Mapped m.dmem (reg m .rcx) 24 ∧ RawTableAtBy 32 hintE m.dmem a ctrl t ∧ t.Rep (H k0 k1) mp ∧
    fieldOf m.dmem a 4 = k0.toNat ∧ fieldOf m.dmem a 5 = k1.toNat ∧
    mp (UInt32.ofNat key) = none ∧ 1 ≤ t.growth ∧
    BlocksLive σ m.dmem (block 32 ctrl t.mask) ∧ PoolsAt m.dmem insertPools ∧
    fieldOf m.dmem (reg m .rcx) 0 = v.1 ∧ fieldOf m.dmem (reg m .rcx) 1 = v.2.1 ∧
    fieldOf m.dmem (reg m .rcx) 2 = v.2.2 ∧
    Disjoint ((a, 48) :: (reg m .rdi, 24) :: (reg m .rcx, 24) :: stackRegion m S ::
      regions 32 ctrl t.mask ++ poolRegions insertPools) ∧
    NotOwned σ ((a, 48) :: (reg m .rdi, 24) :: (reg m .rcx, 24) :: poolRegions insertPools) ∧
    GotApart a 48 ∧ GotApart (reg m .rdi) 24

/-- **`insert`'s postcondition**: the runtime gives nothing and keeps its blocks; memory changed in
the map's header, its table's block and `out`; the map holds `mp` with the key mapped to the value,
in the same block (no growth), one less to grow into; `out` `None` (word `0` all ones); the hole
left alone (`HoleKept`, decision 11). -/
def InsertPost [Kraken.Labels] (H : Hasher) (rt : Runtime) (S : Nat) (σ : RtState) (k0 k1 : BitVec 64)
    (ctrl : BitVec 64) (t : RawTable UInt32 VecWords) (mp : UInt32 → Option VecWords)
    (v : VecWords) (m m' : MachineData) : Prop :=
  let a := reg m .rsi; let key := UInt32.ofNat ((reg m .rdx).toNat % 2 ^ 32)
  m'.df = false ∧ ∃ (σ' : RtState) (t' : RawTable UInt32 VecWords),
    RtPost rt S σ σ' (fun p ↦ InRange a 32 p ∨ InRange (reg m .rdi) 24 p ∨
      InRegions (block 32 ctrl t.mask) p) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
    RawTableAtBy 32 hintE m'.dmem a ctrl t' ∧
    t'.Rep (H k0 k1) (fun k ↦ if k = key then some v else mp k) ∧ t'.mask = t.mask ∧
    t'.growth + 1 ≥ t.growth ∧ fieldOf m'.dmem (reg m .rdi) 0 = 2 ^ 64 - 1 ∧ HoleKept m m'

/-- **The hint map's `insert`'s contract**, for a hasher `H`. -/
def HintsInsertSpec [Host] (H : Hasher) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ k0 k1 ctrl t mp v, Spec (Kraken.label! ProverX64V3Clmul.Isa.IsaRHintInsert.entryLabel)
    (InsertPre H rt S σ k0 k1 ctrl t mp v) (InsertPost H rt S σ k0 k1 ctrl t mp v)

end

public section

/-- The pre- and postcondition of `Shim/Start/Callees.lean`, for objects in data memory. -/
theorem HintsInsertSpec.start_of_mapped [Host] {H : Hasher} {rt : Runtime} {S : Nat} (h : HintsInsertSpec H rt S)
    (σ : RtState) (k0 k1 ctrl : BitVec 64) (t : RawTable UInt32 VecWords) (mp : UInt32 → Option VecWords) (v : VecWords) :
    Spec (Kraken.label! ProverX64V3Clmul.Isa.IsaRHintInsert.entryLabel)
      (fun m ↦ Start.InsertPre H rt S σ k0 k1 ctrl t mp v m ∧ Mapped m.dmem (reg m .rsi) 48 ∧ Mapped m.dmem (reg m .rdi) 24 ∧
        Mapped m.dmem (reg m .rcx) 24)
      (Start.InsertPost H rt S σ k0 k1 ctrl t mp v) := fun m ⟨⟨hdf, hrt, hx⟩, ha, ho, hv⟩ ↦
  (h σ k0 k1 ctrl t mp v m ⟨hdf, hrt, ha, ho, hv, hx⟩).mono
    fun _ ⟨hpc, hsp, hdf', σ', t', h1, h2, h3, h4, h5, h6, h7, h8, _⟩ ↦
      ⟨hpc, hsp, hdf', σ', t', h1, h2, h3, h4, h5, h6, h7, h8⟩

end

#guard_axioms HintsInsertSpec.start_of_mapped

end ProverX64V3Clmul.Shim.StartK
