module

public import ProverX64V3Clmul.BitFold.Stop
public import ProverX64V3Clmul.KeccakGkr.OpenFolds2.Run
public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Claims
import ProverAsm.Heavy

/-!
# `step_sums::<2>`'s folds: the dispatch

`folds_claims`, `folds_dispatch`: `claims_of` and `dispatch_of` for the claim `OpenStepSumsClosure02`. A claim stops only where a call of `foldCalls`
returned no memory.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds2

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure02
open ProverX64V3Clmul.KeccakGkr.Prove (FoldAt)
open ProverX64V3Clmul.KeccakGkr.OpenFolds

public section

variable [Host] {k kn : Nat} {y : Lay 2} {rt : Runtime} {S S' T : Nat} {R : BitVec 64 → Prop} {stp : MachineState → Prop} {job : Job} {J : BitVec 64 → Prop} {e : DataMem}
  {tbs : Nat → BitVec 64} {cell : BitVec 64}

/-- A claim's refused allocation ends in the allocator's failure. -/
theorem foldCalls_exits {kT kn : Nat} : AllocExits (foldCalls kT kn) := fun s hs st h hr ↦ by
  unfold foldCalls at hs
  rcases List.mem_cons.1 hs with rfl | hs
  · exact FailStop.alloc h
  · rcases List.mem_cons.1 hs with rfl | hs
    · exact FailStop.alloc h
    · exact BitFold.nullCalls_exits s hs st h hr

/-- **Each claim's confined walk**, with its groups' `BitFold`s. -/
theorem folds_claims (hp : Placed code k) (hpn : Placed Field.BitFoldNew.code kn) (hst : ∀ s, ClaimNull (foldCalls k kn) s → stp s)
    (hj : JobIn k y rt S S' R job J e) :
    ClaimRunSlots rt S T tbs False job cell J Slots.none (fun _ ↦ R) (outW y) (foldsQ y) (fun c ↦ y.segsN c.start (c.stop - c.start)) stp e :=
  claims_of (fun _ hx h ↦ claim_go hx hp hpn fun s hs ↦ h ▸ hst s hs) hj

variable {off : Nat} {wp : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop}
  {out : Int64} {J₀ I : MachineState → Prop}

/-- **The folds' dispatch**: a claim stops, or the site is at `out` in a state of `I`, the wait over, and group `t`'s place in the output holds the `BitFold` of the group's
row; the blocks are those that the claims kept (`SlotReal`). -/
theorem folds_dispatch (hd : DrainSpecMachine rt S cell off) (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stp) (hp : Placed code k)
    (hpn : Placed Field.BitFoldNew.code kn) (hst : ∀ s, ClaimNull (foldCalls k kn) s → stp s) (hj : JobIn k y rt S S' R job J m.dmem)
    (hJ : ∀ stk mem, JobPlace y (dispOf rt S T tbs off job cell σ lines 0 m slot priv stp stk mem) J) (hhu : HoleUnmapped m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ γ, SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stp (fun _ ↦ 0) m.dmem) False False Slots.none (outW y) (foldsQ y) γ st.data.dmem) ∧
      ∀ t < y.gs.length, ∃ T N, FoldAt st.data.dmem (y.outA t) (y.row t) T N) o :=
  dispatch_of hd hA (N := nullN fun H ↦ @foldCalls H k kn) (orCause_ok (nullN_ok fun H ↦ @foldCalls_exits H k kn) hA.stops)
    (fun st h ↦ h.stop (nullN_here (calls := fun H ↦ @foldCalls H k kn) fun short hs ↦
      .cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) .nil)))) (hst st)) (fun short ↦ by
      have h := @folds_claims (Host.because short)
      exact h hp hpn (fun _ ↦ .inl) (hj.because short)) hj hJ hhu

#guard_axioms folds_dispatch

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds2
