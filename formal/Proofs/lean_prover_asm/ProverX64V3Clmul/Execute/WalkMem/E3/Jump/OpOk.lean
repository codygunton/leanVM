module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Err
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): `OpOk 4`

The handler (`.LBB484_595`, 3590) runs in two segments:

| segment | from | to |
|---|---|---|
| the entry (`jump_entry`, `err_c`, `err_d`, `err_f`) | `3590` | the reads `3806` (`ReadSt`), the error exit, a stop |
| the reads and the jump (`ReadsOk`) | `3806` | `OpPost`: the back edge, the loop's head, the error exit, a stop |

`opOk_jump_of_reads`: the entry, proved here, and the reads' obligation make handler `4`'s;
`Jump.Assemble` proves the reads' obligation (`readsOk`) and states `opOk_jump`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (Op maxCells)

@[expose] public section

variable [Host]

/-- **The reads' obligation**: from 3806 in `ReadSt` (`jump_entry`'s leaf), the machine reaches
`OpPost` of the op. -/
def ReadsOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s L oc od of m (st : MachineState),
    c.K = K → c.rt = rt → c.S = S → OpPre c s L (.jump oc od of) m →
    st.pc = Host.addrOf (k + 3806) → ReadSt c s L m oc od of st.data →
    Eventually (step1 Host.exe) (OpPost c k s L (.jump oc od of) m) st

/-- **`Jump`'s handler meets `OpOk 4`**, from the reads' obligation. -/
theorem opOk_jump_of_reads {K : MemWalkKit} {rt : Runtime} {S : Nat} (hB : ReadsOk K rt S)
    (hS : ExecErrorNewAllocSpec rt S) (hbaby : BabyBlocksPos) : OpOk K rt S 4 := by
  intro k hp c s L op m hK hrt hSS ht hpre
  obtain ⟨oc, od, of, rfl⟩ : ∃ oc od of, op = .jump oc od of := by
    cases op <;> simp [opTag] at ht
    exact ⟨_, _, _, rfl⟩
  subst hK hrt hSS
  exact jump_entry hp hpre (fun st hpc hE hge ↦ err_c hp hS hbaby hE hpc hge)
    (fun st hpc hE hc hge ↦ err_d hp hS hbaby hE hpc hc hge)
    (fun st hpc hE hc hd hge ↦ err_f hp hS hbaby hE hpc hc hd hge)
    (fun st hpc hR ↦ hB k hp c s L oc od of m st rfl rfl rfl hpre hpc hR)

end

#guard_axioms opOk_jump_of_reads

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
