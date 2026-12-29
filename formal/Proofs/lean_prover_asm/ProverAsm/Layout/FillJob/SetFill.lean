module

public import ProverAsm.Layout.FillJob.Tramp.SetJob
public import ProverAsm.Layout.FillJob.Block.Set.Spec
public import ProverAsm.Layout.FillJob.Dispatch
import ProverAsm.Heavy

/-!
# `SET`'s fill's job: its claims and its dispatch

`SET`'s trampoline (`Closure0Closure22`) placed, and `verifier::field::clmul`, which its block closure calls:

- `set_claim`: every claim of the job runs confined (`ClaimRunIn`): the trampoline (`FillTramp.Set.set_run`) with its
  block closure (`Block.Set.setBlockIn`);
- `set_dispatch`: the job's dispatch from the pool's one contract (`DrainSpecMachine`).

Both rest on `TABLES` being built at the dispatch, a clause of `FillInv32` (`TablesBuilt`).
-/

namespace ProverAsm.Contract.Layout.FillTramp.Set

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Layout.FillTramp

public section

variable [Host] {k kc : Nat} {rt : Runtime} {S Sm T : Nat} {y : FillEnv} {vt : BitVec 64} {a : FillArgs}
  {tb : List (BitVec 64 × Nat)} {cell : BitVec 64}

/-- **`SET`'s fill's claims run confined**, with `memcpy`'s `Sm` bytes, the block closure's 56 and the frame's of
stack. -/
theorem set_claim {Stp : MachineState → Prop} (hst : FillStop a.trace a.prog Stp)
    (hp : Placed ProverX64V3Clmul.Witness.Closure0Closure22.code k)
    (hc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc) (hmc : rt.budget ≤ Sm)
    (hS : O.fsz + 56 + Sm + 16 ≤ S) :
    ClaimRunIn rt S T (fillJob .set y.data vt a.height) cell (FillInv32 .set y a tb) (FillBytes .set y a tb)
      (fillEff .set a) (fillW .set a) (fun _ ↦ FillRd .set y a tb) Stp :=
  set_run hp (ProverAsm.Layout.FillJob.Block.Set.setBlockIn hc le_rfl) hmc hS T y vt a tb cell hst

/-- **`SET`'s fill's dispatch from the pool's one contract.** -/
theorem set_dispatch {Stp : MachineState → Prop} (hst : FillStop a.trace a.prog Stp)
    (hp : Placed ProverX64V3Clmul.Witness.Closure0Closure22.code k)
    (hc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc) (hmc : rt.budget ≤ Sm)
    (hS : O.fsz + 56 + Sm + 16 ≤ S) {off : Nat} {wp : BitVec 64} (hd : DrainSpecMachine rt S cell off) {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off (fillJob .set y.data vt a.height) cell σ lines wp o m slot priv out J₀ I Stp)
    (hinv : FillInv32 .set y a tb m.dmem)
    (hcell : ∀ i < 8, ¬ FillBytes .set y a tb (cell + BitVec.ofNat 64 i) ∧ ¬ CallGot (cell + BitVec.ofNat 64 i))
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (fillJob .set y.data vt a.height) cell σ lines 0 m slot priv Stp
      stk mem) (FillBytes .set y a tb) (fun _ ↦ FillRd .set y a tb) (fillW .set a)) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (fillJob .set y.data vt a.height) 0 (fillEff .set a) (LateFree σ wp T tbs) rt σ tbs off
        lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o :=
  fill_dispatch (set_claim hst hp hc hmc hS) hd hA hinv hcell hJ

#guard_axioms set_claim
#guard_axioms set_dispatch

end

end ProverAsm.Contract.Layout.FillTramp.Set
