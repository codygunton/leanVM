module

public import ProverAsm.Layout.FillJob.Keccak.Job
public import ProverAsm.Layout.FillJob.Dispatch
import ProverAsm.Heavy

/-!
# `KECCAK`'s fill's job: its dispatch, given its block closure's contract

`keccak_dispatch_of`: with `KECCAK`'s trampoline (`Closure0Closure2`) placed and its block closure's contract
(`KeccakBlockIn`), the job's dispatch from the pool's one contract (`DrainSpecMachine`), over the claims `keccak_run`
gives.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sb T : Nat} {y : FillEnv} {vt : BitVec 64} {a : FillArgs}
  {tb : List (BitVec 64 × Nat)} {cell : BitVec 64}

/-- **`KECCAK`'s fill's dispatch from the pool's one contract**, given its block closure's contract. -/
theorem keccak_dispatch_of {Stp : MachineState → Prop} (hst : FillStop a.trace a.prog Stp) (hp : Placed code k)
    (hspec : KeccakBlockIn rt Sb) (hmc : rt.budget ≤ Sb)
    (hS : Sb + 51600 ≤ S) {off : Nat} {wp : BitVec 64} (hd : DrainSpecMachine rt S cell off) {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off (fillJob .keccak y.data vt a.height) cell σ lines wp o m slot priv out J₀ I Stp)
    (hinv : FillInv32 .keccak y a tb m.dmem)
    (hcell : ∀ i < 8, ¬ FillBytes .keccak y a tb (cell + BitVec.ofNat 64 i) ∧ ¬ CallGot (cell + BitVec.ofNat 64 i))
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (fillJob .keccak y.data vt a.height) cell σ lines 0 m slot priv Stp
      stk mem) (FillBytes .keccak y a tb) (fun _ ↦ FillRd .keccak y a tb) (fillW .keccak a)) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (fillJob .keccak y.data vt a.height) 0 (fillEff .keccak a) (LateFree σ wp T tbs) rt σ
        tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o :=
  fill_dispatch (keccak_run hp hspec hmc hS T y vt a tb cell hst) hd hA hinv hcell hJ

#guard_axioms keccak_dispatch_of

end

end ProverAsm.Contract.Layout.FillJobKeccak
