module

public import ProverAsm.Contract.Prove.TableSharedPart
public import ProverAsm.Contract.Prove.ImageHere
public import ProverAsm.Heavy

/-!
# Part of `TopoKnown` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.TopoKnown`:
`TopoIs`, `TopoCold`, `not_topoCold`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Hints (tableLabel tableBytes TableMem)

@[expose] public section

section
variable [Kraken.Labels]

/-- `TOPOLOGY`'s bytes in `d` are those in `w`. -/
def TopoIs (w d : DataMem) : Prop := ∀ p, InRange (addrOf topologyLabel) 24 p → d.get? p = w.get? p

/-- `TOPOLOGY` is not detected: its `Once` word is `3`. -/
def TopoCold (d : DataMem) : Prop := WordAt d (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3

end

end

public section

variable [Kraken.Labels] {V V' : ExecVocab} {rt : Runtime} {K P X H H' : BitVec 64 → Prop} {σ' : RtState} {σ : RtState}
    {d d' w : DataMem} {T : Nat}

theorem not_topoCold (h : TopologyAt T d) : ¬ TopoCold d := fun hc ↦ by
  obtain ⟨_, _, -, -, h0, -⟩ := h
  exact absurd (hc.2.symm.trans h0.2) (by decide)

end

end ProverX64V3Clmul.Execute.ExecOnce

