module

public import ProverX64V3Clmul.KeccakGkr.Prove.Contract
public import ProverAsm.Contract.Prove.ImageListsAll

/-!
# The linked file's read-only objects at `Witness::prove` and its callees (x86-64)

`prove_layer` and `open` read constants, jump tables and vtables of the linked file. `ImageOff`: these objects are in memory, and a call with given regions writes none of their bytes. `ProvePre` names the constants that `prove`'s own
code reads; the two callees read more.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (PsHeap InRegions psSize)
open ProverAsm.Contract.Prove.EntryImage (FileAt proveImageAll)

@[expose] public section

/-- **The file's read-only objects** are in the memory `m`: their bytes are data memory, and none is the runtime's, on the stack (`N` bytes below RSP), in the call's regions `rs`, in the transcript at `ps` or its blocks, or one that
a dispatch writes (`X.W`). -/
def ImageOff [Kraken.Labels] (σ : RtState) (X : ProverX64V3Clmul.Mle.FillTab.Disp) (lines : Nat → BitVec 64 × Nat) (N : Nat) (ps : BitVec 64)
    (rs : List (BitVec 64 × Nat)) (h : PsHeap) (m : MachineData) : Prop :=
  FileAt proveImageAll m.dmem ∧ ∀ q, InRegions proveImageAll.fixed q → (m.dmem.get? q).isSome ∧
    ¬ σ.own q ∧ ¬ scratchRet m N q ∧ ¬ InRegions rs q ∧ ¬ InRange ps psSize q ∧ ¬ InRegions h.blocks q ∧ ¬ X.W lines m.dmem q

end

end ProverX64V3Clmul.KeccakGkr.Prove
