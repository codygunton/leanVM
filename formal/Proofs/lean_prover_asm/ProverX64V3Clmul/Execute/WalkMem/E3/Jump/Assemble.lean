module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Reads
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Row.Post
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Taken
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.OpOk
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the reads, the row, the branch and the jump

`readsOk`: the reads' obligation (`ReadsOk`) from the callees' contracts and the jump's
(`TakenOk`, from 4053): `read_c`, `read_d`, `read_f`, the row's push (`row_push`) and the branch
(`branch`). `takenOk`: the jump's obligation (`Taken.log_d`): its two logarithms (`GPow::log_below`
of `d` and `f`, inlined: the g-power index's probe, else `GPow::log_miss`), their `NotAGPower` errors
and the jump to the loop's head (126). `opOk_jump`: handler `4`'s obligation from the callees'
contracts.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)

@[expose] public section

variable [Host]

/-- **The jump's obligation**: from 4053 at `AtJump` (the three words in `K`, `c`'s low limb
nonzero, the row pushed), `OpPost` of the op. -/
def TakenOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L oc od of m0 (st : MachineState),
    c.K = K → c.rt = rt → c.S = S → OpPre c s0 L (.jump oc od of) m0 →
    st.pc = Host.addrOf (k + 4053) → AtJump c s0 L m0 oc od of st.data →
    Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0) st

/-- **The jump's obligation**, from `ExecError::new`'s and `GPow::log_miss`'s contracts. -/
theorem takenOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hS : ExecErrorNewAllocSpec rt S)
    (hlm : MemLogMissSpec rt S) (hbaby : BabyBlocksPos) : TakenOk K rt S := by
  intro k hpl c s0 L oc od of m0 st hK hrt hSS hpre hpc hA
  subst hrt hSS
  obtain ⟨s', hon, hst, hmem, hr, hks, hes, -⟩ := hA.on
  exact log_d hpl hS hlm hbaby ⟨hpre, hA.op, hA.kc, hA.kd, hA.kf, hA.c0⟩
    ⟨hpre.on, hon, hst, hA.keeps, hA.steps, hA.f128⟩ hpc ⟨hr, hks, hes⟩ hmem hA.rbp

/-- **The reads' obligation**, from the callees' contracts and the jump's. -/
theorem readsOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hT : TakenOk K rt S)
    (hg : MemGrowSpec rt S) (hgo : ReadsGrowOneSpec rt S) (hS : ExecErrorNewAllocSpec rt S)
    (hbaby : BabyBlocksPos) (hmal : MallocSpec rt S)
    (hdg : GrowOneAbortFor drowVecGrowOneSym 24 8 rt S) : ReadsOk K rt S := by
  intro k hpl c s0 L oc od of m0 st hK hrt hSS hpre hpc hR
  subst hrt hSS
  have h0 := hpre.on
  rw [state_eta hpc]
  refine read_c hpl hg hgo hS hbaby hpre hR fun st1 s1 hpc1 hD ↦ ?_
  rw [state_eta hpc1]
  refine read_d hpl hg hgo hS hbaby h0 hD fun st2 s2 hpc2 hF ↦ ?_
  rw [state_eta hpc2]
  refine read_f hpl hg hgo hS hbaby h0 hF fun st3 s3 hpc3 hA ↦ ?_
  rw [state_eta hpc3]
  refine (row_push hpl hmal hdg hpre hA).bind fun st4 h4 ↦ ?_
  rcases h4 with hP | hstop
  · exact branch hpl hpre hA hP fun st5 hpc5 hJ ↦ hT k hpl c s0 L oc od of m0 st5 hK rfl rfl hpre hpc5 hJ
  · exact .done _ (.inr (.inl hstop))

/-- **`Jump`'s handler meets `OpOk 4`**, from the callees' contracts. -/
theorem opOk_jump {K : MemWalkKit} {rt : Runtime} {S : Nat} (hlm : MemLogMissSpec rt S)
    (hg : MemGrowSpec rt S) (hgo : ReadsGrowOneSpec rt S) (hS : ExecErrorNewAllocSpec rt S)
    (hbaby : BabyBlocksPos) (hmal : MallocSpec rt S)
    (hdg : GrowOneAbortFor drowVecGrowOneSym 24 8 rt S) : OpOk K rt S 4 :=
  opOk_jump_of_reads (readsOk (takenOk hS hlm hbaby) hg hgo hS hbaby hmal hdg) hS hbaby

end

#guard_axioms readsOk
#guard_axioms takenOk
#guard_axioms opOk_jump

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
