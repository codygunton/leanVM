module

public import ProverAsm.Whir.Rec.Zero.EntryAlloc
import ProverAsm.Heavy

/-!
# The recursive prover from its entry to the projection's job (x86-64)

`enter_project` joins the five parts of the entry: a run from directive 0 is at `AtProject` (250), or a refused `malloc` ended it.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {k : Nat} {R : MachineState → Prop}

theorem enter_project (hp : Placed recCode k) (hmal : MallocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hB : RecShape a) (hT : BasisTaken a m0.dmem) (stop : ∀ st', StageStop (recStage k) ⟨m0, Host.addrOf k⟩ st' → R st')
    (cont : ∀ st' σ', AtProject rt S σ T pool wp tb cell sc a m0 σ' sc.lines a.psBufs a.sponge T st'.data → st'.pc = Host.addrOf (k + 250) → Reaches ⟨m0, Host.addrOf k⟩ st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf k⟩ := by
  have hS : recFrame + 8 ≤ S := by omega
  refine enter_checks hp hS hE hI htb hB hT fun s1 h1 p1 r1 ↦ ?_
  refine enter_sizes hp hS hE hI htb hB h1 p1 r1 fun s2 h2 p2 r2 ↦ ?_
  refine enter_share hp hS hE hI htb hB h1 h2 p2 r2 fun s3 h3 p3 r3 ↦ ?_
  refine enter_tasks hp hS hE hI htb hB h3 p3 r3 fun s4 h4 p4 r4 ↦ ?_
  exact enter_alloc hp hmal hSr hE hI htb hB h1 h4 p4 r4 stop cont

#guard_axioms enter_project

end

end ProverAsm.Whir.Rec.Zero
