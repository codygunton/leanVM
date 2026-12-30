module

public import ProverAsm.Layout.FillJob.Tramp.DerefJob
public import ProverAsm.Layout.FillJob.Block.Deref.Spec
public import ProverAsm.Layout.FillJob.Dispatch
import ProverAsm.Heavy

/-!
# `DEREF`'s fill's job: its claims and its dispatch

`DEREF`'s trampoline (`Closure0Closure23`) placed, and `verifier::field::clmul`, which its block closure calls:

- `deref_claim`: every claim of the job runs confined (`ClaimRunIn`): the trampoline (`FillTramp.Deref.deref_run`)
  with its
  block closure (`Block.Deref.derefBlockIn`);
- `deref_dispatch`: the job's dispatch from the pool's one contract (`DrainSpecMachine`).

Both rest on `TABLES` being built at the dispatch, a clause of `FillInv` (`TablesBuilt`).
-/

namespace ProverAsm.Contract.Layout.FillTramp.Deref

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Layout.FillTramp

public section

variable [Host] {k kc : Nat} {rt : Runtime} {S Sm T : Nat} {y : FillEnv} {vt : BitVec 64} {a : FillArgs}
  {tb : List (BitVec 64 × Nat)} {cell : BitVec 64}

/-- **`DEREF`'s fill's claims run confined**, with `memcpy`'s `Sm` bytes, the block closure's 56 and the frame's of
stack. -/
theorem deref_claim {Stp : MachineState → Prop} (hst : FillStop a.trace a.prog Stp)
    (hp : Placed ProverX64V3Clmul.Witness.Closure0Closure23.code k)
    (hc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc) (hmc : rt.budget ≤ Sm)
    (hS : O.fsz + 56 + Sm + 16 ≤ S) :
    ClaimRunIn rt S T (fillJob .deref y.data vt a.height) cell (FillInv .deref y a tb) (FillBytes .deref y a tb)
      (fillEff .deref a) (fillW .deref a) (fun _ ↦ FillRd .deref y a tb) Stp :=
  deref_run hp (ProverAsm.Layout.FillJob.Block.Deref.derefBlockIn hc le_rfl) hmc hS T y vt a tb cell hst

/-- **`DEREF`'s fill's dispatch from the pool's one contract.** -/
theorem deref_dispatch {Stp : MachineState → Prop} (hst : FillStop a.trace a.prog Stp)
    (hp : Placed ProverX64V3Clmul.Witness.Closure0Closure23.code k)
    (hc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc) (hmc : rt.budget ≤ Sm)
    (hS : O.fsz + 56 + Sm + 16 ≤ S) {off : Nat} {wp : BitVec 64} (hd : DrainSpecMachine rt S cell off) {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off (fillJob .deref y.data vt a.height) cell σ lines wp o m slot priv out J₀ I Stp)
    (hinv : FillInv .deref y a tb m.dmem)
    (hcell : ∀ i < 8, ¬ FillBytes .deref y a tb (cell + BitVec.ofNat 64 i) ∧ ¬ CallGot (cell + BitVec.ofNat 64 i))
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (fillJob .deref y.data vt a.height) cell σ lines 0 m slot priv Stp
      stk mem) (FillBytes .deref y a tb) (fun _ ↦ FillRd .deref y a tb) (fillW .deref a)) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (fillJob .deref y.data vt a.height) 0 (fillEff .deref a)
          (LateFree σ wp T tbs) rt σ tbs off
        lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o :=
  fill_dispatch (deref_claim hst hp hc hmc hS) hd hA hinv hcell hJ

#guard_axioms deref_claim
#guard_axioms deref_dispatch

end

end ProverAsm.Contract.Layout.FillTramp.Deref
