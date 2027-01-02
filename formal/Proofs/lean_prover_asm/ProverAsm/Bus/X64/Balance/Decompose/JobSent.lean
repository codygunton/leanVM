module

public import ProverAsm.Bus.X64.Balance.Decompose.JobMle
public import ProverAsm.Bus.X64.Balance.Send
import ProverAsm.Transcript.X64Tier.ObserveSite.JobSpec
import ProverAsm.Transcript.X64Tier.Callees
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A job's value is observed and sent (directives 5274 to 5284)

`Body.jobSent`: from the return of `mle_eval_par`, its value at the frame's `1248`, to the return of `send`, or a refused allocation.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Bus.AddScalarSite (jobSite JobPre)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile

public section

variable [Host] {k S0 Sw : Nat} {offS : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {R : List (BitVec 64 × Nat)}

/-- **A job's value is sent**: the scalar `x` at the frame's `1248`. -/
theorem Body.jobSent (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (hp : Placed balanceCode k) (hb : Body c σ' lines (psBlocks c pv ++ R) 0 st.data) (hs : Sent c pv sp bytes σ' st.data)
    (hl : (c.a.ps.proof ++ bytes).length < 2 ^ 61) {x : E} (hx : BytesAt st.data.dmem (bf c.m0 1248) x.toBytes) (hpc : st.pc = Host.addrOf (k + 5274)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5284) ∧ ∃ pv' σ'', Body c σ'' lines (psBlocks c pv' ++ R) 0 st'.data ∧ Sent c pv' (Transcript.observed sp x) (bytes ++ x.toBytes) σ'' st'.data ∧
      Stay c [(272, 296)] R st.data st'.data ∧ ∀ r, calleeSaved r = true → r ≠ .rsp → reg st'.data r = reg st.data r) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hrsp : rspOf st.data = rspOf c.m0 - 2456#64 := hb.call.rsp
  have sl : ∀ i, frameAt st.data i = bf c.m0 i := fun i ↦ by show rspOf st.data + _ = _; rw [hrsp]; rfl
  have hpre : JobPre c.rt (c.S - 2456) σ' sp (c.a.ps.proof ++ bytes) c.a.ps.openings { c.a.ps.heap with proof := pv } x (balancePs c.m0) st.data := ⟨hb.site hE hs (by omega) jobSite rfl rfl, by rw [sl]; exact hx⟩
  obtain ⟨kd, hkd⟩ := transcript_placed hB (b := 2) (F := ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) rfl
  obtain ⟨ko, hko⟩ := transcript_placed hB (b := 3) (F := ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code) rfl
  have hob := ProverAsm.Transcript.X64Tier.ObserveSite.Job.observe_step hp (ProverAsm.Transcript.X64Tier.Callees.observe_spec_placed hko hkd) (by show 344 + 16 ≤ c.S - 2456; omega) hpre
  rw [show (⟨st.data, Host.addrOf (k + 5274)⟩ : MachineState) = st by rw [← hpc]] at hob
  refine (eventually_reaches hob).bind fun st1 ⟨⟨hpc1, hd1⟩, hr1⟩ ↦ ?_
  refine (eventually_reaches (ProverAsm.Transcript.X64Tier.ObserveSite.Job.send_call hp (by omega) hpre hpc1 hd1)).bind fun st2 ⟨⟨hpc2, hret, hc, hsp, hkeep, _⟩, hr2⟩ ↦ ?_
  refine (hb.sendCall (k := k) (s0 := s0) hB hS hE hs hl jobSite (by decide) hpc2 hc hsp (hr.trans (hr1.trans hr2))).mono fun st3 hx3 ↦ hx3.imp_left fun ⟨hpc3, pv', σ'', hb3, hs3, stay, hreg3⟩ ↦ ?_
  refine ⟨hpc3.trans hret, pv', σ'', hb3, hs3, stay, fun r h1 h2 ↦ (hreg3 r h1).trans (hkeep r ?_)⟩
  cases r <;> first | exact absurd h1 (by decide) | simp [jobSite]

end

#guard_axioms Body.jobSent

end ProverAsm.Bus.X64.Balance.CutState
