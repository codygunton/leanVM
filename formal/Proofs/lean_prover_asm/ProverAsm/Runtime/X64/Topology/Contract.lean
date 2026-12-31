module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Effect

/-!
# The contracts of the callees of `TOPOLOGY`'s setup

One definition per function, in the form of `Topology/Effect.lean`. Each is a `TopoOrStop`: a bounds check that fails
is a stop, so it is not refuted. None is an assumption: each names pinned code, and is a hypothesis of its callers'
proofs until the join, `Topology/All.lean`, which has the proof of each.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-! ## `Topology/Str` -/

/-- `<[u8]>::to_vec`. -/
def toVecLabel : Label :=
  "_RINvXs_NvMNtCsgFX3jaOk65H_5alloc5sliceSp9to_vec_inhNtB5_10ConvertVec6to_vecNtNtBa_5alloc6GlobalECs8ZKwes1zzDd_3std"

/-- **`<[u8]>::to_vec(out, p, n)`** (RDI, RSI, RDX): a `Vec` of capacity and length `n` in the 24 bytes at `out`,
with a copy of the `n` bytes at `p` if `out` does not overlap them. -/
def ToVecSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, TopoOrStop (Kraken.label! toVecLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 24 ∧
      CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ ∃ σ' p, Eff rt S σ σ' (InRange (reg m .rdi) 24) [] (bufBlk p (reg m .rdx).toNat) m m' ∧
      VecAt m'.dmem (reg m .rdi) p (reg m .rdx).toNat (reg m .rdx).toNat ∧
      (Apart (reg m .rdi) 24 (reg m .rsi) (reg m .rdx).toNat →
        BytesAt m'.dmem p (NativeRustcX64.bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat)))

end

end ProverAsm.Runtime.Topo
