module

public import ProverAsm.Contract.Whir.RecCut
public import ProverAsm.Runtime.CallPost

/-!
# The return of the recursive prover

`RecReturned`: the state at the return of `recursive_prover_with_prepared_basis`, for its caller.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 Kraken.X64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut

/-- **The function returned to its caller with `al` in AL and the transcript `ps`.**

- `saved`: the registers that it keeps, and what stays data memory; `mem`: what may have changed.
- `run`: the runtime and the pool, which lost no block but the call's own; the transcript in the caller's `ProverState`, its buffers the live blocks `own`, each of them new since the entry or in a block that
  the call took, and no thread's scratch.

A block that the function does not free is not excluded. -/
structure RecReturned [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (ps : ProverAsm.Model.Transcript.ProverState) (al : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  al : (reg st.data .rax).toNat % 256 = al
  saved : SavedOff (fun p ↦ RtMem σ T sc.lines m0.dmem p ∨ InRegions (a.owned ++ a.psBufs.blocks) p) m0 st.data
  df : st.data.df = false
  inTask : WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  mem : SameOutside m0.dmem st.data.dmem fun p ↦ DispatchMem S σ pool wp T sc m0 p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRegions ((a.ps, proverStateBytes) :: (a.owned ++ a.psBufs.blocks)) p
  run : ∃ σ' lines' own, DispatchRt rt σ σ' pool wp cell T sc (a.owned ++ a.psBufs.blocks) lines' m0 st.data ∧ TranscriptAt own a.ps ps st.data ∧ own.Nodup ∧
    ∀ b ∈ own, b ∈ σ'.live ∧ (∀ q, InRange b.1 b.2 q → RtMem σ T sc.lines m0.dmem q ∨ InRegions (a.owned ++ a.psBufs.blocks) q) ∧ b ∉ ({ sc with lines := lines' } : Scratches).blocks T

end ProverAsm.Contract.Whir

end
