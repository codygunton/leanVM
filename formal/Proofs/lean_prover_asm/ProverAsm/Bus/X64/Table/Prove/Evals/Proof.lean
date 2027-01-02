module

public import ProverAsm.Bus.X64.Table.Prove.Evals.Site
import ProverAsm.Bus.X64.Table.Prove.Evals.Head
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Runtime.X64.NullFrom
import ProverAsm.Heavy

/-!
# The values of a table's columns (5090 to 5302)

`values`: from the head of the loop over the claims to the place where the values of the table's columns are computed, by the pool's claims or by the thread itself. Else an allocation was refused: that of the
buffer, one of a direct call of `mle_eval`, or one of a claim.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Evals

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

/-- A refused allocation after a part of the run. -/
theorem refused_after [Host] {k : Nat} {s0 s1 st : MachineState} (h : TableRefused k s1 st) (hr : Reaches s0 s1) : TableRefused k s0 st := h.up hr (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h)

/-- **Two stretches, one after the other.** -/
theorem stretch_trans [Host] {k i j : Nat} {P Q : MachineData → Prop} {R : MachineState → Prop} (h1 : Stretch k i P (At k j Q)) (h2 : Stretch k j Q R) : Stretch k i P R := fun m hm ↦
  (eventually_reaches (h1 m hm)).bind fun st ⟨hst, hr⟩ ↦ hst.elim (fun ⟨hpc, hq⟩ ↦ by
    have e : (⟨st.data, Host.addrOf (k + j)⟩ : MachineState) = st := by cases st; exact congrArg _ hpc.symm
    have h := h2 st.data hq
    rw [e] at h
    exact h.mono fun _ h ↦ h.imp_right fun h ↦ refused_after h hr) fun h ↦ .done _ (.inr h)

/-- **The values of a table's columns.** `Sd` bytes of stack for a claim, `Sr` for the C library, `Sm` for `mle_eval`. -/
public theorem values [Host] {c : TCall} {k i Sr Sm Sd ke km kp kl kf kd : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res : BitVec 64} {cb : List ClaimBufs} {sp : Sponge}
    {bytes : List UInt8} {pv : VecHdr} (he : Entry c) (hpc : Placed tableCode k) (hmal : MallocSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) (hmle : MleTaskSpec c.rt Sm) (hSm : Sm + 3840 + 112 ≤ c.S)
    (hp : Placed ProverX64V3Clmul.Bus.Closure0Closure0Closure02.code ke) (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp) (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl) (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hSd : evalsStack c ≤ Sd) (hS : Sd + drainFrame + 3840 + 120 ≤ c.S)
    (hhu : HoleUnmapped c.m0.dmem) :
    Stretch k 5090 (ClaimCut c i σ' lines P d res cb sp bytes pv)
      fun st ↦ At k 5302 (fun m ↦ ∃ σ'' lines' evp, EvalsCut c i σ'' lines' P d res cb (evp, ncols c i) sp bytes pv m) st ∨ ClaimNull (evalsCalls km kp) st := by
  refine stretch_trans (head he hpc hmal hSr) ?_
  rintro m ⟨σ2, evp, h, g, hax⟩
  have hgp : runtimeSyms.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8 := (he.home (by omega)).rt.2.2.2.2.1.2.2
  have hS0 : 3952 ≤ c.S := by omega
  refine (eventually_reaches (task_set he hpc hS0 m ⟨h, g, hax⟩)).bind fun st ⟨hst, hr⟩ ↦ ?_
  rcases hst with (⟨hpc1, h1⟩ | ⟨hpc1, h1⟩) | hst
  · have e : (⟨st.data, Host.addrOf (k + 5147)⟩ : MachineState) = st := by cases st; exact congrArg _ hpc1.symm
    have hsite := evals_site he hpc hp hpe hpp hpl hpf hpd hd hSd hgp hhu hS st.data h1
    rw [e] at hsite
    refine (eventually_reaches hsite).bind fun st2 ⟨hst2, hr2⟩ ↦ ?_
    rcases hst2 with (⟨hpc2, σ3, l3, h2⟩ | hst2) | hst2
    · have e2 : (⟨st2.data, Host.addrOf (k + 5258)⟩ : MachineState) = st2 := by cases st2; exact congrArg _ hpc2.symm
      have hc := task_clear he hpc hS0 st2.data h2
      rw [e2] at hc
      exact hc.mono fun _ hx ↦ (hx.imp fun ⟨a, b⟩ ↦ .inl ⟨a, σ3, l3, evp, b⟩) fun hx ↦ refused_after hx (hr.trans hr2)
    · exact .done _ (.inl (.inr hst2))
    · exact .done _ (.inr (refused_after hst2 hr))
  · have e : (⟨st.data, Host.addrOf (k + 5264)⟩ : MachineState) = st := by cases st; exact congrArg _ hpc1.symm
    have hs := serial he hpc hmle hSm st.data h1
    rw [e] at hs
    exact hs.mono fun _ hx ↦ (hx.imp fun ⟨a, σ3, b⟩ ↦ .inl ⟨a, σ3, lines, evp, b⟩) fun hx ↦ refused_after hx hr
  · exact .done _ (.inr hst)

#guard_axioms values

end ProverAsm.Bus.X64.Table.Prove.Evals
