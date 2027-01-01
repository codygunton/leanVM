module

public import ProverAsm.Layout.FillJob.Tramp.JumpJob
public import ProverAsm.Layout.FillJob.Jump.Spec
public import ProverAsm.Layout.FillJob.Dispatch
import ProverAsm.Heavy

/-!
# `JUMP`'s fill's job: its claims and its dispatch

`JUMP`'s trampoline (`Closure2Closure2`) placed, and what its block closure calls, `verifier::field::clmul`,
`F64::inv` and `frobenius`:

- `jump_claim`: every claim of the job runs confined (`ClaimRunIn`): the trampoline (`FillTramp.Jump.jump_run`) with
  its
  block closure (`Jump.jumpBlockIn`);
- `jump_dispatch`: the job's dispatch from the pool's one contract (`DrainSpecMachine`).

Both rest on `TABLES` being built at the dispatch, a clause of `FillInv` (`TablesBuilt`).
-/

namespace ProverAsm.Contract.Layout.FillTramp.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Layout.FillTramp

public section

variable [Host] {k kc ki kf : Nat} {rt : Runtime} {S Sm T : Nat} {y : FillEnv} {vt : BitVec 64} {a : FillArgs}
  {tb : List (BitVec 64 × Nat)} {cell : BitVec 64}

/-- **`JUMP`'s fill's claims run confined**, with `memcpy`'s `Sm` bytes, the block closure's `invStack` and 8, and
the frame's of stack. -/
theorem jump_claim {Stp : MachineState → Prop} (hst : FillStop a.trace a.prog Stp)
    (hp : Placed ProverX64V3Clmul.Witness.Closure2Closure2.code k)
    (hc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc) (hi : Placed ProverX64V3Clmul.Field.F64Inv.code ki)
    (hf : Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kf) (hmc : rt.budget ≤ Sm)
    (hS : O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + Sm + 16 ≤ S) :
    ClaimRunIn rt S T (fillJob .jump y.data vt a.height) cell (FillInv .jump y a tb) (FillBytes .jump y a tb)
      (fillEff .jump a) (fillW .jump a) (fun _ ↦ FillRd .jump y a tb) Stp :=
  jump_run hp (ProverAsm.Layout.FillJob.Jump.jumpBlockIn hc hi hf le_rfl) hmc hS T y vt a tb cell hst

/-- **`JUMP`'s fill's dispatch from the pool's one contract.** -/
theorem jump_dispatch {Stp : MachineState → Prop} (hst : FillStop a.trace a.prog Stp)
    (hp : Placed ProverX64V3Clmul.Witness.Closure2Closure2.code k)
    (hc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc) (hi : Placed ProverX64V3Clmul.Field.F64Inv.code ki)
    (hf : Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kf) (hmc : rt.budget ≤ Sm)
    (hS : O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + Sm + 16 ≤ S) {off : Nat} {wp : BitVec 64}
        (hd : DrainSpecMachine rt S cell off) {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off (fillJob .jump y.data vt a.height) cell σ lines wp o m slot priv out J₀ I Stp)
    (hinv : FillInv .jump y a tb m.dmem)
    (hcell : ∀ i < 8, ¬ FillBytes .jump y a tb (cell + BitVec.ofNat 64 i) ∧ ¬ CallGot (cell + BitVec.ofNat 64 i))
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (fillJob .jump y.data vt a.height) cell σ lines 0 m slot priv Stp
      stk mem) (FillBytes .jump y a tb) (fun _ ↦ FillRd .jump y a tb) (fillW .jump a)) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (fillJob .jump y.data vt a.height) 0 (fillEff .jump a)
          (LateFree σ wp T tbs) rt σ tbs off
        lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o :=
  fill_dispatch (jump_claim hst hp hc hi hf hmc hS) hd hA hinv hcell hJ

#guard_axioms jump_claim
#guard_axioms jump_dispatch

end

end ProverAsm.Contract.Layout.FillTramp.Jump
