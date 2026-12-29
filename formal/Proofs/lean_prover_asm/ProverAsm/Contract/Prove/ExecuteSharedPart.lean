module

public import ProverAsm.Model.End.Layout
public import ProverAsm.Runtime.SharedRt
public import ProverAsm.Heavy

/-!
# Part of `ExecuteShared` (x86-64)

Declarations of `ProverAsm.Contract.Prove.ExecuteShared`:
`ExecVocab`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement

@[expose] public section

/-- **The words for the shared memory**: its state, what a call writes of it, and the blocks of it that a call may free.
`H` is the memory that the state holds at the call. `topology`: it has `TOPOLOGY`. `congr`: the two
sets read only that memory. -/
structure ExecVocab [Kraken.Labels] where
  Sh : Shared
  writes : RtState → DataMem → (BitVec 64 → Prop) → BitVec 64 → Prop
  frees : RtState → DataMem → (BitVec 64 → Prop) → HeapBlock → Prop
  topology : ∀ {σ d H}, Sh.At σ d H → ∀ p, InRange (addrOf topologyLabel) 24 p → H p
  writes_held : ∀ {σ d H p}, Sh.At σ d H → writes σ d H p → HeldMem σ H p
  frees_held : ∀ {σ d H b}, Sh.At σ d H → frees σ d H b → 0 < b.2 → b ∈ σ.live ∧ Meets H b
  congr : ∀ {σ d d' H}, Sh.At σ d H → LiveApart σ d → (∀ p, H p → d'.get? p = d.get? p) →
    (∀ p, writes σ d' H p → writes σ d H p) ∧ ∀ b, frees σ d' H b → frees σ d H b

end

end ProverAsm.Contract.Prove.EntryImage
