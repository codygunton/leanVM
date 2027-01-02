module

public import ProverX64V3Clmul.Shim.Start.Callees

/-!
# `reserve_rehash`'s contract, on the empty table

`HintsRehashSpec` here is the one of `Shim/Start/Callees.lean`, which keeps its text, for the call that `start` makes: the empty table (`t.mask = 0`) and room for at
least one entry. It also says that the hole is left alone at the return (`HoleKept`). It does not give the contract there, which is for every table:
`HintsRehashSpec.start_of_empty` gives its pre- and postcondition for these calls only.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.Shim.Start (Hasher VecWords hintE)

@[expose] public section

/-- **`reserve_rehash(table, add, k0, k1, Fallible)`'s contract** (RDI, RSI, RDX, RCX, R8 `0`), the
hint map's copy, for a hasher `H`, on the call `start` makes: the empty table (`t.mask = 0`, the
static group) and `add ≥ 1`. From `TablePre` with the keys in RDX and RCX, RAX `-1` and the table
grown to hold the same map with room for `add` more (`TablePost`); or another RAX
(`TryReserveError`), the runtime giving nothing and the table unchanged. Either way the hole is left
alone (`HoleKept`). -/
def HintsRehashSpec [Host] (H : Hasher) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k0 k1 σ ctrl (t : RawTable UInt32 VecWords) mp,
    Spec (Kraken.label! ProverX64V3Clmul.Isa.IsaRHintClosure0.entryLabel)
      (TablePre 32 hintE (H k0 k1) rehashPools
        (fun m ↦ t.mask = 0 ∧ 1 ≤ (reg m .rsi).toNat ∧ reg m .rdx = k0 ∧ reg m .rcx = k1 ∧
          reg m .r8 = 0#64) rt S σ ctrl t mp)
      (fun m m' ↦ ((reg m' .rax = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
          TablePost 32 hintE (H k0 k1) (reg m .rsi).toNat rt S σ ctrl t mp m m') ∨
        (reg m' .rax ≠ BitVec.ofNat 64 (2 ^ 64 - 1) ∧ m'.df = false ∧ ∃ σ',
          RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ ((reg m .rsi).toNat < 2 ^ 32 → Host.refuses))) ∧
        HoleKept m m')

end

public section

/-- The pre- and postcondition of `Shim/Start/Callees.lean`, for the empty table and room for at least one entry. -/
theorem HintsRehashSpec.start_of_empty [Host] {H : Hasher} {rt : Runtime} {S : Nat} (h : HintsRehashSpec H rt S)
    {k0 k1 ctrl : BitVec 64} {σ : RtState} {t : RawTable UInt32 VecWords} {mp : UInt32 → Option VecWords}
    (ht : t.mask = 0) :
    Spec (Kraken.label! ProverX64V3Clmul.Isa.IsaRHintClosure0.entryLabel)
      (fun m ↦ TablePre 32 hintE (H k0 k1) rehashPools
        (fun m ↦ reg m .rdx = k0 ∧ reg m .rcx = k1 ∧ reg m .r8 = 0#64) rt S σ ctrl t mp m ∧ 1 ≤ (reg m .rsi).toNat)
      (fun m m' ↦ (reg m' .rax = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
          TablePost 32 hintE (H k0 k1) (reg m .rsi).toNat rt S σ ctrl t mp m m') ∨
        (reg m' .rax ≠ BitVec.ofNat 64 (2 ^ 64 - 1) ∧ m'.df = false ∧ ∃ σ',
          RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ ((reg m .rsi).toNat < 2 ^ 32 → Host.refuses))) :=
  fun m ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ha⟩, hadd⟩ ↦
    (h k0 k1 σ ctrl t mp m ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ht, hadd, ha⟩).mono
      fun _ ⟨hpc, hsp, hx, _⟩ ↦ ⟨hpc, hsp, hx⟩

end

#guard_axioms HintsRehashSpec.start_of_empty

end ProverX64V3Clmul.Shim.StartK
